#define PY_SSIZE_T_CLEAN
#include <Python.h>

#include "foreign.h"
#include "effect_policy.h"
#include "foreign_provider.h"
#include "eval_query.h"
#include "grounded.h"
#include "host_services.h"
#include "petta_semantics.h"
#include "error_presentation.h"
#include "library.h"
#include "host_notice.h"

#include "parser.h"
#include <ctype.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

/* A foreign object as the runtime holds it.  Every arena that holds an atom
 * of the record holds the record once for that atom (atom_foreign); when the
 * last hold goes the record is freed, and its object waits for
 * cetta_foreign_drain_releases, since a hold may go during an arena reset,
 * where running Python code is not safe. */
typedef struct PythonRoots PythonRoots;
typedef struct CettaForeignValue {
    /* First, so that atom_foreign finds it. */
    CettaForeignHold hold;
    atomic_uint_fast64_t holds;
    CettaForeignBackendKind backend;
    bool callable;
    bool unwrap;
    bool object_mode;
    bool keywords;
    bool exception;
    PyObject *obj;
    PythonRoots *owner;
    struct CettaForeignValue *owner_prev, *owner_next;
    struct CettaForeignValue *released_next;
    /* The runtime whose list holds the record; NULL once it is freed. */
    struct CettaForeignRuntime *runtime;
    struct CettaForeignValue *prev;
    struct CettaForeignValue *next;
} CettaForeignValue;

static CettaForeignValue *foreign_python_record(const Atom *);

typedef struct PythonBinding {
    struct PythonBinding *next;
    char *name;
    Space *space;
    void *space_hold;
    CettaForeignValue *callable;
} PythonBinding;

struct CettaForeignRuntime {
    CettaForeignValue *values;
    bool objects_enabled;
    Registry *object_registry;
    PythonBinding *bindings;
    PythonRoots *owner; /* Borrowed: Python handles own this GC-visible root. */
};

/* The runtimes' record lists, and the objects of released records. */
static pthread_mutex_t g_foreign_records_mutex = PTHREAD_MUTEX_INITIALIZER;
static CettaForeignValue *g_foreign_released = NULL;
static CettaForeignValue *g_foreign_released_tail = NULL;

#include "python_ownership.inc"

static void foreign_record_retain(void *record) {
    CettaForeignValue *value = record;
    atomic_fetch_add_explicit(&value->holds, 1u, memory_order_relaxed);
}

static void foreign_record_unlink_locked(CettaForeignValue *value) {
    if (value->prev)
        value->prev->next = value->next;
    else if (value->runtime)
        value->runtime->values = value->next;
    if (value->next)
        value->next->prev = value->prev;
    value->prev = NULL;
    value->next = NULL;
}

static void foreign_record_release(void *record) {
    CettaForeignValue *value = record;
    if (atomic_fetch_sub_explicit(&value->holds, 1u,
                                  memory_order_acq_rel) != 1u)
        return;
    (void)pthread_mutex_lock(&g_foreign_records_mutex);
    if (value->runtime)
        foreign_record_unlink_locked(value);
    value->runtime = NULL;
    value->released_next = NULL;
    if (g_foreign_released_tail) g_foreign_released_tail->released_next = value;
    else g_foreign_released = value;
    g_foreign_released_tail = value;
    (void)pthread_mutex_unlock(&g_foreign_records_mutex);
}

/* Release the queued objects; the caller holds the GIL.  An object's
 * finalizer may release more records, so the queue is taken until empty. */
static void foreign_drain_released_with_gil(void) {
    for (;;) {
        (void)pthread_mutex_lock(&g_foreign_records_mutex);
        CettaForeignValue *objects = g_foreign_released;
        g_foreign_released = g_foreign_released_tail = NULL;
        (void)pthread_mutex_unlock(&g_foreign_records_mutex);
        if (!objects) return;
        while (objects) {
            CettaForeignValue *value = objects;
            objects = value->released_next;
            pthread_mutex_lock(&g_foreign_records_mutex);
            python_roots_unlink_locked(value);
            PyObject *object = value->obj;
            value->obj = NULL;
            pthread_mutex_unlock(&g_foreign_records_mutex);
            free(value);
            Py_XDECREF(object);
        }
    }
}

void cetta_foreign_drain_releases(void) {
    (void)pthread_mutex_lock(&g_foreign_records_mutex);
    bool pending = g_foreign_released != NULL;
    (void)pthread_mutex_unlock(&g_foreign_records_mutex);
    if (!pending)
        return;
    __attribute__((cleanup(cetta_host_foreign_leave))) CettaHostForeignScope host = {0};
    cetta_host_foreign_enter(&host);
    if (!Py_IsInitialized())
        return;
    PyGILState_STATE state = PyGILState_Ensure();
    foreign_drain_released_with_gil();
    PyGILState_Release(state);
}

static bool g_python_bootstrap_ready = false;
static bool g_python_inittab_ready = false;
static bool g_python_interpreter_prepared = false;
static bool g_python_owned = false;
static pthread_mutex_t g_python_lifecycle_mutex = PTHREAD_MUTEX_INITIALIZER;
static PyObject *g_bridge_module = NULL;
static PyObject *g_bridge_cetta_atom_class = NULL;
static PyObject *g_bridge_operation_atom_class = NULL;
static PyObject *g_bridge_value_atom_class = NULL;
static PyObject *g_python_context_factory = NULL;
static PyObject *g_bridge_load_module = NULL;
static PyObject *g_bridge_resolve = NULL;
static uint64_t g_bridge_module_counter = 0;
static _Thread_local Space *g_python_callback_space = NULL;

static void python_space_hold_release(void **hold) {
    if (space_lifetime_unpin)
        space_lifetime_unpin(*hold);
}

PyMODINIT_FUNC PyInit_cetta_bridge(void);

static const char *PYTHON_BOOTSTRAP =
"import sys, types, builtins, importlib, importlib.util, os\n"
"\n"
"def _split_top_level(text):\n"
"    s = str(text).strip()\n"
"    out = []\n"
"    cur = []\n"
"    depth = 0\n"
"    in_str = False\n"
"    esc = False\n"
"    for ch in s:\n"
"        if in_str:\n"
"            cur.append(ch)\n"
"            if esc:\n"
"                esc = False\n"
"            elif ch == '\\\\':\n"
"                esc = True\n"
"            elif ch == '\"':\n"
"                in_str = False\n"
"            continue\n"
"        if ch == '\"':\n"
"            in_str = True\n"
"            cur.append(ch)\n"
"            continue\n"
"        if ch == '(':\n"
"            depth += 1\n"
"            cur.append(ch)\n"
"            continue\n"
"        if ch == ')':\n"
"            depth -= 1\n"
"            cur.append(ch)\n"
"            continue\n"
"        if depth == 0 and ch.isspace():\n"
"            piece = ''.join(cur).strip()\n"
"            if piece:\n"
"                out.append(piece)\n"
"            cur = []\n"
"            continue\n"
"        cur.append(ch)\n"
"    piece = ''.join(cur).strip()\n"
"    if piece:\n"
"        out.append(piece)\n"
"    return out\n"
"\n"
"class CettaAtom:\n"
"    def __init__(self, text):\n"
"        self.text = str(text).strip()\n"
"    def __str__(self):\n"
"        return self.text\n"
"    __repr__ = __str__\n"
"    def get_name(self):\n"
"        if self.text.startswith('$'):\n"
"            return self.text[1:]\n"
"        return self.text\n"
"    def get_children(self):\n"
"        s = self.text.strip()\n"
"        if len(s) < 2 or s[0] != '(' or s[-1] != ')':\n"
"            return []\n"
"        inner = s[1:-1].strip()\n"
"        if not inner:\n"
"            return []\n"
"        return [CettaAtom(piece) for piece in _split_top_level(inner)]\n"
"\n"
"class OperationAtom:\n"
"    def __init__(self, name, callable_obj, typ=None, unwrap=True):\n"
"        self.name = name\n"
"        self.callable = callable_obj\n"
"        self.typ = typ\n"
"        self.unwrap = unwrap\n"
"\n"
"class ValueAtom:\n"
"    def __init__(self, value, typ=None):\n"
"        self.value = value\n"
"        self.typ = typ\n"
"\n"
"class GroundedObject:\n"
"    def __init__(self, content):\n"
"        self.content = content\n"
"\n"
"class GroundedAtom:\n"
"    def __init__(self, obj):\n"
"        self.obj = obj\n"
"    def get_object(self):\n"
"        return self.obj\n"
"\n"
"class MatchableObject:\n"
"    pass\n"
"\n"
"class NoReduceError(Exception):\n"
"    pass\n"
"\n"
"class AtomType:\n"
"    ATOM = 'Atom'\n"
"    UNDEFINED = '%Undefined%'\n"
"\n"
"class Tokenizer:\n"
"    pass\n"
"\n"
"class SExprParser:\n"
"    pass\n"
"\n"
"class _AtomsHolder:\n"
"    pass\n"
"\n"
"Atoms = _AtomsHolder()\n"
"Atoms.UNIT = CettaAtom('()')\n"
"\n"
"def _decode_string_body(body):\n"
"    return bytes(body, 'utf-8').decode('unicode_escape')\n"
"\n"
"def get_string_value(atom):\n"
"    s = str(atom)\n"
"    if len(s) >= 2 and s[0] == '\"' and s[-1] == '\"':\n"
"        return _decode_string_body(s[1:-1])\n"
"    return s\n"
"\n"
"def S(name):\n"
"    return CettaAtom(str(name))\n"
"\n"
"def V(name):\n"
"    return CettaAtom('$' + str(name))\n"
"\n"
"def E(*args):\n"
"    return CettaAtom('(' + ' '.join(str(a) for a in args) + ')')\n"
"\n"
"def G(x):\n"
"    return x\n"
"\n"
"class MeTTa:\n"
"    def __init__(self, _context=0):\n"
"        self._context = _context\n"
"    def parse_single(self, text):\n"
"        return CettaAtom(text)\n"
"    def parse_all(self, text):\n"
"        return [CettaAtom(piece) for piece in _split_top_level(text)]\n"
"    def run(self, text):\n"
"        return _cetta_bridge.run(text, self._context)\n"
"\n"
"class RegisterType:\n"
"    ATOM = 1\n"
"    TOKEN = 2\n"
"\n"
"def _mark_register_function(kind, args, kwargs):\n"
"    if len(args) == 1 and len(kwargs) == 0 and callable(args[0]):\n"
"        func = args[0]\n"
"        func.metta_type = kind\n"
"        func.metta_pass_metta = False\n"
"        return func\n"
"    pass_metta = kwargs.get('pass_metta', False)\n"
"    def decorator(func):\n"
"        func.metta_type = kind\n"
"        func.metta_pass_metta = pass_metta\n"
"        return func\n"
"    return decorator\n"
"\n"
"def register_atoms(*args, **kwargs):\n"
"    return _mark_register_function(RegisterType.ATOM, args, kwargs)\n"
"\n"
"def register_tokens(*args, **kwargs):\n"
"    return _mark_register_function(RegisterType.TOKEN, args, kwargs)\n"
"\n"
"def grounded(arg):\n"
"    def register(metta, func):\n"
"        atom = OperationAtom(func.__name__, func, unwrap=True)\n"
"        if metta is not None:\n"
"            return metta.register_atom(func.__name__, atom)\n"
"        return _mark_register_function(\n"
"            RegisterType.ATOM, [lambda: {func.__name__: atom}], {})\n"
"    if callable(arg):\n"
"        return register(None, arg)\n"
"    return lambda func: register(arg, func)\n"
"\n"
"def _cetta_load_module(unique_name, path, source=None):\n"
"    base_name, suffix = unique_name, 0\n"
"    while unique_name in sys.modules:\n"
"        suffix += 1\n"
"        unique_name = f'{base_name}_{suffix}'\n"
"    path = os.path.realpath(path)\n"
"    is_package = path.endswith('__init__.py')\n"
"    if is_package:\n"
"        package_dir = os.path.dirname(path)\n"
"        public_name = os.path.basename(package_dir)\n"
"        import_root = os.path.dirname(package_dir)\n"
"        spec = importlib.util.spec_from_file_location(unique_name, path, submodule_search_locations=[package_dir])\n"
"    else:\n"
"        public_name = os.path.splitext(os.path.basename(path))[0]\n"
"        import_root = os.path.dirname(path)\n"
"        spec = importlib.util.spec_from_file_location(unique_name, path)\n"
"    if import_root and import_root not in sys.path:\n"
"        sys.path.append(import_root)\n"
"    module = importlib.util.module_from_spec(spec)\n"
"    sys.modules[unique_name] = module\n"
"    if source is None:\n"
"        spec.loader.exec_module(module)\n"
"    else:\n"
"        exec(compile(source, path, 'exec'), module.__dict__)\n"
"    sys.modules.setdefault(public_name, module)\n"
"    return module\n"
"\n"
"def _cetta_eval_literal(text):\n"
"    ns = {'__builtins__': builtins.__dict__, 'hyperon': hyperon}\n"
"    return eval(text, ns, ns)\n"
"\n"
"def _cetta_error_report(exc):\n"
"    import re, traceback\n"
"    lines = [\"Python '%s':\" % type(exc).__name__]\n"
"    lines += ['  ' + line for line in (str(exc).splitlines() or [''])]\n"
"    frames = traceback.format_tb(exc.__traceback__) if exc.__traceback__ else []\n"
"    if frames:\n"
"        lines.append('Python stack:')\n"
"        for frame in frames:\n"
"            lines += frame.rstrip('\\n').splitlines()\n"
"    text = '\\n'.join(lines)\n"
"    text = re.sub(r'\\b\\d{6,}:[A-Za-z0-9_-]{30,}', '<redacted>', text)\n"
"    text = re.sub(r'(?i)\\b(bearer)\\s+[A-Za-z0-9._~+/=-]{8,}', r'\\1 <redacted>', text)\n"
"    text = re.sub(r'\\bsk-[A-Za-z0-9_-]{16,}', '<redacted>', text)\n"
"    text = re.sub(r'(?i)\\b((?:api[_-]?)?key|token|secret|password|passwd)"
"([\\'\"]?\\s*[:=]\\s*[\\'\"]?)[^\\s\\'\"&,;)]{6,}', r'\\1\\2<redacted>', text)\n"
"    return text\n"
"\n"
"def _cetta_resolve(path, base=None):\n"
"    if base is not None:\n"
"        obj = base\n"
"        for piece in str(path).split('.'):\n"
"            obj = getattr(obj, piece)\n"
"        return obj\n"
"    text = str(path)\n"
"    if text == '':\n"
"        raise ValueError('empty python path')\n"
"    pieces = text.split('.')\n"
"    root = pieces[0]\n"
"    if hasattr(builtins, root):\n"
"        obj = getattr(builtins, root)\n"
"    else:\n"
"        obj = importlib.import_module(root)\n"
"    for piece in pieces[1:]:\n"
"        obj = getattr(obj, piece)\n"
"    return obj\n"
"\n"
"hyperon = types.ModuleType('hyperon')\n"
"hyperon_ext = types.ModuleType('hyperon.ext')\n"
"hyperon_atoms = types.ModuleType('hyperon.atoms')\n"
"hyperon_base = types.ModuleType('hyperon.base')\n"
"hyperonpy = types.ModuleType('hyperonpy')\n"
"hyperonpy.log_error = lambda msg: None\n"
"\n"
"for mod in (hyperon, hyperon_atoms):\n"
"    mod.CettaAtom = CettaAtom\n"
"    mod.OperationAtom = OperationAtom\n"
"    mod.ValueAtom = ValueAtom\n"
"    mod.GroundedObject = GroundedObject\n"
"    mod.GroundedAtom = GroundedAtom\n"
"    mod.MatchableObject = MatchableObject\n"
"    mod.NoReduceError = NoReduceError\n"
"    mod.AtomType = AtomType\n"
"    mod.Tokenizer = Tokenizer\n"
"    mod.SExprParser = SExprParser\n"
"    mod.Atoms = Atoms\n"
"    mod.get_string_value = get_string_value\n"
"    mod.S = S\n"
"    mod.V = V\n"
"    mod.E = E\n"
"    mod.G = G\n"
"    mod.SymbolAtom = CettaAtom\n"
"    mod.VariableAtom = CettaAtom\n"
"    mod.ExpressionAtom = CettaAtom\n"
"    mod.MettaAtom = CettaAtom\n"
"\n"
"hyperon.Metta = MeTTa\n"
"hyperon.MeTTa = MeTTa\n"
"hyperon.register_atoms = register_atoms\n"
"hyperon.register_tokens = register_tokens\n"
"hyperon.ext = hyperon_ext\n"
"hyperon.atoms = hyperon_atoms\n"
"hyperon.base = hyperon_base\n"
"\n"
"hyperon_ext.register_atoms = register_atoms\n"
"hyperon_ext.register_tokens = register_tokens\n"
"hyperon_ext.grounded = grounded\n"
"hyperon_ext.RegisterType = RegisterType\n"
"hyperon_ext.mark_register_function = _mark_register_function\n"
"hyperon_ext.OperationAtom = OperationAtom\n"
"hyperon_base.Tokenizer = Tokenizer\n"
"hyperon_base.SExprParser = SExprParser\n"
"\n"
"if _cetta_bridge._owns_interpreter:\n"
"    sys.modules['hyperon'] = hyperon\n"
"    sys.modules['hyperon.ext'] = hyperon_ext\n"
"    sys.modules['hyperon.atoms'] = hyperon_atoms\n"
"    sys.modules['hyperon.base'] = hyperon_base\n"
"    sys.modules['hyperonpy'] = hyperonpy\n"
"\n"
"_cetta_bridge.CettaAtom = CettaAtom\n"
"_cetta_bridge.OperationAtom = OperationAtom\n"
"_cetta_bridge.ValueAtom = ValueAtom\n"
"_cetta_bridge.MeTTa = MeTTa\n"
"_cetta_bridge._cetta_load_module = _cetta_load_module\n"
"_cetta_bridge._cetta_resolve = _cetta_resolve\n"
"_cetta_bridge._cetta_error_report = _cetta_error_report\n";

const char *cetta_module_format_name(CettaModuleFormatKind kind) {
    switch (kind) {
    case CETTA_MODULE_FORMAT_METTA:
        return "metta";
    case CETTA_MODULE_FORMAT_FOREIGN:
        return "foreign";
    case CETTA_MODULE_FORMAT_MORK_ACT:
        return "mork-act";
    case CETTA_MODULE_FORMAT_MM2:
        return "mm2";
    }
    return "unknown";
}

const char *cetta_foreign_backend_name(CettaForeignBackendKind kind) {
    switch (kind) {
    case CETTA_FOREIGN_BACKEND_NONE:
        return "none";
    case CETTA_FOREIGN_BACKEND_PYTHON:
        return "python";
    }
    return "unknown";
}

static bool foreign_language_is_petta(void) {
    return eval_current_language_id &&
           eval_current_language_id() == CETTA_LANGUAGE_PETTA;
}

/* A failure of the bridge itself, no Python exception: HE and Prime read
 * the message as a symbol, PeTTa raises system_error(Message). */
static Atom *foreign_error_atom(Arena *a, const char *message) {
    if (foreign_language_is_petta()) {
        return atom_error(a,
                          atom_expr2(a, atom_symbol(a, "system_error"),
                                     atom_string(a, message)),
                          atom_var_with_id(a, "_", fresh_var_id()));
    }
    return atom_symbol(a, message);
}

typedef struct {
    bool active;
    PyGILState_STATE state;
    CettaHostForeignScope host;
} PythonExecutionGuard;

/* CPython's GIL is a provider execution capability, not a language
 * permission.  Initialize the provider once, release the initializing
 * thread's implicit ownership, and let every calling OS thread attach for
 * exactly the dynamic extent in which it touches Python objects. */
static bool python_prepare_interpreter(Arena *error_arena,
                                       Atom **error_out) {
    if (pthread_mutex_lock(&g_python_lifecycle_mutex) != 0) {
        if (error_out) {
            *error_out = foreign_error_atom(
                error_arena, "failed to lock python runtime lifecycle");
        }
        return false;
    }

    bool ok = true;
    if (!g_python_inittab_ready && !Py_IsInitialized()) {
        if (PyImport_AppendInittab(
                "cetta_bridge", PyInit_cetta_bridge) == -1) {
            if (error_out) {
                *error_out = foreign_error_atom(
                    error_arena, "failed to register cetta_bridge");
            }
            ok = false;
        } else {
            g_python_inittab_ready = true;
        }
    }

    if (ok && !Py_IsInitialized()) {
        PyConfig config;
        PyConfig_InitPythonConfig(&config);
        PyStatus status = Py_InitializeFromConfig(&config);
        PyConfig_Clear(&config);
        if (PyStatus_Exception(status)) {
            (void)pthread_mutex_unlock(&g_python_lifecycle_mutex);
            if (error_out) *error_out = foreign_error_atom(error_arena, "Python initialization failed");
            return false;
        }
        g_python_owned = true;
        if (!Py_IsInitialized()) {
            if (error_out) {
                *error_out = foreign_error_atom(
                    error_arena, "failed to initialize python runtime");
            }
            ok = false;
        } else {
            /* Py_Initialize leaves this thread holding the GIL.  Detach it
             * before any worker can call PyGILState_Ensure; otherwise the
             * parent can wait for a worker while permanently owning the
             * provider lock. */
            (void)PyEval_SaveThread();
            g_python_interpreter_prepared = true;
        }
    } else if (ok) {
        g_python_interpreter_prepared = true;
    }

    (void)pthread_mutex_unlock(&g_python_lifecycle_mutex);
    return ok;
}

static bool python_execution_guard_enter(
    PythonExecutionGuard *guard, Arena *error_arena,
    Atom **error_out) {
    if (!guard)
        return false;
    guard->active = false;
    if (cetta_speculative_active()) {
        if (error_out) *error_out=cetta_effect_denied(error_arena);
        return false;
    }
    cetta_host_foreign_enter(&guard->host);
    if (!python_prepare_interpreter(error_arena, error_out)) {
        cetta_host_foreign_leave(&guard->host);
        return false;
    }
    guard->state = PyGILState_Ensure();
    guard->active = true;
    foreign_drain_released_with_gil();
    return true;
}

static void python_execution_guard_leave(PythonExecutionGuard *guard) {
    if (!guard || !guard->active)
        return;
    guard->active = false;
    PyGILState_Release(guard->state);
    cetta_host_foreign_leave(&guard->host);
}

static CettaForeignValue *foreign_new_python_value(CettaForeignRuntime *rt,
                                                   PyObject *obj,
                                                   bool callable,
                                                   bool unwrap);
static Atom *python_foreign_atom(CettaForeignRuntime *, Arena *, PyObject *, bool, bool);

/* The Python exception now set, fetched and cleared, as the failure of
 * `prefix`.  HE and Prime read it as the symbol "prefix: message".  PeTTa
 * reads it as SWI-PeTTa's janus raises it, error(python_error(Type, Value),
 * _): Type the exception class's name, Value the exception object, held by
 * `rt`; with no exception set, or no runtime to hold the object, it is
 * system_error(Message). */
static Atom *python_error_atom(CettaForeignRuntime *rt, Arena *a,
                               const char *prefix) {
    PyObject *ptype = NULL;
    PyObject *pvalue = NULL;
    PyObject *ptrace = NULL;
    PyErr_Fetch(&ptype, &pvalue, &ptrace);
    PyErr_NormalizeException(&ptype, &pvalue, &ptrace);
    Atom *error = NULL;
    if (foreign_language_is_petta() && rt && ptype && pvalue &&
        PyType_Check(ptype)) {
        if (ptrace) PyException_SetTraceback(pvalue, ptrace);
        Atom *object = python_foreign_atom(rt, a, pvalue, false, false);
        if (object) {
            foreign_python_record(object)->exception = true;
            Atom *formal = atom_expr3(
                a, atom_symbol(a, "python_error"),
                atom_symbol(a, ((PyTypeObject *)ptype)->tp_name), object);
            error = atom_error(a, formal,
                               atom_var_with_id(a, "_", fresh_var_id()));
        }
    } else {
        const char *detail = "";
        PyObject *detail_obj = NULL;
        if (pvalue) {
            detail_obj = PyObject_Str(pvalue);
            if (detail_obj) detail = PyUnicode_AsUTF8(detail_obj);
        }
        char buf[1024];
        snprintf(buf, sizeof(buf), "%s%s%s",
                 prefix ? prefix : "python bridge error",
                 detail && *detail ? ": " : "",
                 detail && *detail ? detail : "");
        Py_XDECREF(detail_obj);
        error = foreign_error_atom(a, buf);
    }
    Py_XDECREF(ptype);
    Py_XDECREF(pvalue);
    Py_XDECREF(ptrace);
    return error;
}

static bool path_has_suffix_ci(const char *path, const char *suffix) {
    size_t plen = strlen(path);
    size_t slen = strlen(suffix);
    if (plen < slen) return false;
    return strcmp(path + plen - slen, suffix) == 0;
}

static bool directory_has_python_entry(const char *path, char *resolved, size_t resolved_sz) {
    char init_path[PATH_MAX];
    int n = snprintf(init_path, sizeof(init_path), "%s/__init__.py", path);
    if (!(n > 0 && (size_t)n < sizeof(init_path))) return false;
    if (access(init_path, R_OK) != 0) return false;
    return realpath(init_path, resolved) != NULL && strlen(resolved) < resolved_sz;
}

bool cetta_foreign_resolve_candidate(const char *candidate,
                                     char *out, size_t out_sz,
                                     CettaModuleFormat *format_out,
                                     char *reason, size_t reason_sz) {
    struct stat st;
    char path[PATH_MAX];
    if (reason && reason_sz > 0) reason[0] = '\0';
    if (!candidate) return false;

    snprintf(path, sizeof(path), "%s", candidate);
    if (!path_has_suffix_ci(path, ".py") && access(path, R_OK) != 0) {
        int n = snprintf(path, sizeof(path), "%s.py", candidate);
        if (!(n > 0 && (size_t)n < sizeof(path))) return false;
    }

    if (path_has_suffix_ci(path, ".py")) {
        if (access(path, R_OK) != 0) return false;
        if (!realpath(path, out)) return false;
        if (format_out) {
            format_out->kind = CETTA_MODULE_FORMAT_FOREIGN;
            format_out->foreign_backend = CETTA_FOREIGN_BACKEND_PYTHON;
        }
        return strlen(out) < out_sz;
    }

    if (stat(candidate, &st) == 0 && S_ISDIR(st.st_mode)) {
        if (directory_has_python_entry(candidate, out, out_sz)) {
            if (format_out) {
                format_out->kind = CETTA_MODULE_FORMAT_FOREIGN;
                format_out->foreign_backend = CETTA_FOREIGN_BACKEND_PYTHON;
            }
            return true;
        }
        if (reason && reason_sz > 0) {
            snprintf(reason, reason_sz,
                     "unsupported foreign module directory (missing __init__.py)");
        }
    }
    return false;
}

/* SWI-PeTTa prints a Python object reference as (<py_Type>(Address)). */
static void foreign_record_print_petta(const void *record, FILE *out) {
    const CettaForeignValue *value = record;
    if (!value->obj) { fputs("(PythonObject released)", out); return; }
    fprintf(out, "(<py_%s>(%p))", Py_TYPE(value->obj)->tp_name,
            (void *)value->obj);
}

static CettaForeignValue *foreign_new_python_value(CettaForeignRuntime *rt,
                                                   PyObject *obj,
                                                   bool callable,
                                                   bool unwrap) {
    if (!rt || (rt->owner && rt->owner->clearing)) {
        PyErr_SetString(PyExc_RuntimeError, "Python object owner is closing");
        return NULL;
    }
    CettaForeignValue *value = cetta_malloc(sizeof(CettaForeignValue));
    if (!value) { PyErr_NoMemory(); return NULL; }
    *value = (CettaForeignValue){
        .hold = {foreign_record_retain, foreign_record_release,
                 foreign_record_print_petta},
        .backend = CETTA_FOREIGN_BACKEND_PYTHON,
        .callable = callable,
        .unwrap = unwrap,
        .obj = obj,
        .runtime = rt,
    };
    atomic_init(&value->holds, 0u);
    Py_INCREF(obj);
    (void)pthread_mutex_lock(&g_foreign_records_mutex);
    if (rt->owner) {
        value->owner = rt->owner;
        value->owner_next = rt->owner->values;
        if (value->owner_next) value->owner_next->owner_prev = value;
        rt->owner->values = value;
    }
    value->next = rt->values;
    if (rt->values)
        rt->values->prev = value;
    rt->values = value;
    (void)pthread_mutex_unlock(&g_foreign_records_mutex);
    return value;
}

static Atom *python_foreign_atom(CettaForeignRuntime *rt, Arena *arena,
        PyObject *object, bool callable, bool unwrap) {
    CettaForeignValue *value = foreign_new_python_value(rt, object, callable, unwrap);
    return value ? atom_foreign(arena, value) : NULL;
}

static void cetta_foreign_runtime_init(CettaForeignRuntime *rt) {
    if (!rt) return;
    rt->values = NULL;
    rt->objects_enabled = false;
    rt->object_registry = NULL;
    rt->bindings = NULL;
    rt->owner = NULL;
}

CettaForeignRuntime *cetta_foreign_runtime_new(void) {
    CettaForeignRuntime *rt = malloc(sizeof(CettaForeignRuntime));
    if (!rt) return NULL;
    cetta_foreign_runtime_init(rt);
    return rt;
}

/* The runtime's objects are released now.  A record no arena holds is freed
 * with them; one an arena still holds loses its object and runtime, and is
 * freed by its last release. */
void cetta_foreign_runtime_free(CettaForeignRuntime *rt) {
    if (!rt) return;
    __attribute__((cleanup(python_execution_guard_leave)))
    PythonExecutionGuard python = {0};
    if (Py_IsInitialized()) {
        python.state = PyGILState_Ensure();
        python.active = true;
        foreign_drain_released_with_gil();
    }
    while (rt->bindings) {
        PythonBinding *binding = rt->bindings;
        rt->bindings = binding->next;
        foreign_record_release(binding->callable);
        python_space_hold_release(&binding->space_hold);
        free(binding->name);
        free(binding);
    }
    /* An object's finalizer may convert more objects into this runtime, so
     * the list is taken until it stays empty. */
    for (;;) {
        (void)pthread_mutex_lock(&g_foreign_records_mutex);
        CettaForeignValue *cur = rt->values;
        rt->values = NULL;
        for (CettaForeignValue *record = cur; record; record = record->next)
            record->runtime = NULL;
        (void)pthread_mutex_unlock(&g_foreign_records_mutex);
        if (!cur)
            break;
        while (cur) {
            CettaForeignValue *next = cur->next;
            PyObject *obj = cur->obj;
            if (cur->object_mode && atomic_load_explicit(&cur->holds, memory_order_acquire)) {
                cur->prev = NULL;
                cur->next = NULL;
                cur = next;
                continue;
            }
            cur->obj = NULL;
            pthread_mutex_lock(&g_foreign_records_mutex);
            python_roots_unlink_locked(cur);
            pthread_mutex_unlock(&g_foreign_records_mutex);
            cur->prev = NULL;
            cur->next = NULL;
            if (atomic_load_explicit(&cur->holds, memory_order_acquire) == 0u)
                free(cur);
            if (python.active)
                Py_XDECREF(obj);
            cur = next;
        }
    }
    if (rt->owner) rt->owner->runtime = NULL;
    if (python.active) foreign_drain_released_with_gil();
    free(rt);
}

void cetta_foreign_global_shutdown(void) {
    if (pthread_mutex_lock(&g_python_lifecycle_mutex) != 0)
        return;
    if (!Py_IsInitialized() || !g_python_owned) {
        (void)pthread_mutex_unlock(&g_python_lifecycle_mutex);
        return;
    }

    /* Main shutdown runs after all evaluator workers and foreign values have
     * joined/freed.  Attach this thread for the final decrefs; finalization
     * destroys that attachment, so there is deliberately no matching
     * PyGILState_Release after Py_FinalizeEx. */
    (void)PyGILState_Ensure();

    g_python_callback_space = NULL;
    Py_CLEAR(g_bridge_resolve);
    Py_CLEAR(g_bridge_load_module);
    Py_CLEAR(g_bridge_value_atom_class);
    Py_CLEAR(g_bridge_operation_atom_class);
    Py_CLEAR(g_bridge_cetta_atom_class);
    Py_CLEAR(g_bridge_module);
    Py_CLEAR(g_python_context_factory);
    g_python_bootstrap_ready = false;
    (void)Py_FinalizeEx();
    g_python_interpreter_prepared = false;
    g_python_owned = false;
    (void)pthread_mutex_unlock(&g_python_lifecycle_mutex);
}

typedef struct {
    PyObject *solutions;
    Arena *arena;
} PythonDocumentSolutions;

static bool bridge_observe_document_solution(void *context, const ResultSet *results) {
    PythonDocumentSolutions *document = context;
    PyObject *solution = PyList_New(0);
    if (!solution)
        return false;
    for (CettaCount i = 0u; i < results->len; i++) {
        char *text = atom_to_string(document->arena, results->items[i]);
        PyObject *atom = text ? PyObject_CallFunction(g_bridge_cetta_atom_class, "s", text) : NULL;
        if (!atom || PyList_Append(solution, atom) != 0) {
            Py_XDECREF(atom);
            Py_DECREF(solution);
            return false;
        }
        Py_DECREF(atom);
    }
    bool ok = PyList_Append(document->solutions, solution) == 0;
    Py_DECREF(solution);
    return ok;
}

static PyObject *bridge_run(PyObject *self, PyObject *args) {
    (void)self;
    const char *text = NULL;
    unsigned long long context_instance = 0u;
    if (!PyArg_ParseTuple(args, "s|K", &text, &context_instance)) return NULL;
    CettaLibraryContext *context = eval_current_library_context();
    if (!g_python_callback_space &&
        (!context_instance || !context ||
         context->session.language_id != CETTA_LANGUAGE_HE)) {
        PyErr_SetString(PyExc_RuntimeError, "MeTTa.run is unavailable outside a foreign call/import context");
        return NULL;
    }
    if (!g_bridge_cetta_atom_class) {
        PyErr_SetString(PyExc_RuntimeError, "CeTTa Python bridge is not initialized");
        return NULL;
    }

    __attribute__((cleanup(cetta_library_he_run_end)))
    CettaHEModuleRunScope run_scope = {0};
    cetta_library_he_run_begin(eval_current_library_context(), &run_scope);

    PyObject *outer = PyList_New(0);
    if (!outer) return NULL;

    if (context && context->session.language_id == CETTA_LANGUAGE_HE) {
        Space *space = g_python_callback_space;
        Registry *registry = eval_current_registry();
        if (context_instance && !cetta_library_module_context(
                context, context_instance, &space, &registry)) {
            Py_DECREF(outer);
            PyErr_SetString(PyExc_RuntimeError, "retained MeTTa runner context is closed");
            return NULL;
        }
        space = cetta_library_logical_module_space(context, space);
        Arena arena;
        arena_init(&arena);
        PythonDocumentSolutions solutions = {outer, &arena};
        Atom *error = NULL;
        bool ok = cetta_library_he_run_text(
            context, space, registry, text, &arena, eval_current_persistent_arena(),
            bridge_observe_document_solution, &solutions, &error);
        if (!ok && !PyErr_Occurred()) {
            char *detail = error ? atom_to_string(&arena, error) : NULL;
            PyErr_SetString(PyExc_RuntimeError, detail ? detail : "MeTTa document failed");
        }
        arena_free(&arena);
        if (!ok) {
            Py_DECREF(outer);
            return NULL;
        }
        return outer;
    }

    Arena parse_arena;
    arena_init(&parse_arena);
    size_t pos = 0;
    for (;;) {
        if (parser_rest_is_delimiters(text, &pos))
            break;
        Atom *top = parse_sexpr(&parse_arena, text, &pos);
        if (!top) {
            PyErr_SetString(PyExc_RuntimeError, "MeTTa source could not be parsed");
            arena_free(&parse_arena);
            Py_DECREF(outer);
            return NULL;
        }
        if (atom_is_symbol_id(top, g_builtin_syms.bang)) {
            continue;
        }

        Arena eval_arena;
        arena_init(&eval_arena);
        EvalOutcome outcome;
        eval_outcome_init(&outcome);
        eval_top_with_registry_outcome(
            g_python_callback_space, &eval_arena,
            eval_current_persistent_arena(), eval_current_registry(), top,
            &outcome, NULL, NULL);
        bool ok = false;
        if (outcome.completion != CETTA_EVAL_COMPLETE) {
            eval_mark_interrupted(outcome.completion);
            PyErr_Format(PyExc_RuntimeError, "MeTTa evaluation incomplete: %s",
                         eval_completion_reason(outcome.completion));
        } else if (outcome.petta_raise_known && outcome.petta_raised_error) {
            Atom *raised = outcome.results.len
                ? outcome.results.items[outcome.results.len - 1u] : NULL;
            char *detail = raised ? atom_to_string(&eval_arena, raised) : NULL;
            PyErr_SetString(PyExc_RuntimeError,
                            detail ? detail : "MeTTa evaluation raised an error");
        } else {
            PythonDocumentSolutions solutions = {outer, &eval_arena};
            ok = bridge_observe_document_solution(&solutions, &outcome.results);
            if (!ok && !PyErr_Occurred())
                PyErr_SetString(PyExc_RuntimeError, "MeTTa result could not be published");
        }
        eval_outcome_free(&outcome);
        eval_release_temporary_spaces();
        arena_free(&eval_arena);
        if (!ok) {
            arena_free(&parse_arena);
            Py_DECREF(outer);
            return NULL;
        }
    }

    arena_free(&parse_arena);
    return outer;
}

static PyObject *bridge_notice(PyObject *self, PyObject *unused) {
    (void)self; (void)unused;
    cetta_host_notice_publish();
    Py_RETURN_NONE;
}

static PyMethodDef CETTA_BRIDGE_METHODS[] = {
    {"notice", bridge_notice, METH_NOARGS, "Notify native readiness without evaluating MeTTa."},
    {"run", bridge_run, METH_VARARGS, "Run MeTTa code in the current CeTTa callback context."},
    {NULL, NULL, 0, NULL}
};

static struct PyModuleDef CETTA_BRIDGE_MODULE = {
    PyModuleDef_HEAD_INIT,
    "cetta_bridge",
    NULL,
    -1,
    CETTA_BRIDGE_METHODS
};

PyMODINIT_FUNC PyInit_cetta_bridge(void) {
    return PyModule_Create(&CETTA_BRIDGE_MODULE);
}

static bool ensure_python_bridge(Arena *error_arena, Atom **error_out) {
    if (!Py_IsInitialized() || !PyGILState_Check()) {
        if (error_out) {
            *error_out = foreign_error_atom(
                error_arena, "python provider execution guard is absent");
        }
        return false;
    }

    if (g_python_bootstrap_ready) return true;

    if (!g_bridge_module) {
        g_bridge_module = g_python_owned ? PyImport_ImportModule("cetta_bridge") : PyInit_cetta_bridge();
        if (!g_bridge_module) return false;
        PyObject *modules = PyImport_GetModuleDict();
        if (!PyDict_GetItemString(modules, "cetta_bridge") &&
            PyDict_SetItemString(modules, "cetta_bridge", g_bridge_module) < 0)
            return false;
    }
    if (PyDict_SetItemString(PyModule_GetDict(g_bridge_module), "_cetta_bridge", g_bridge_module) < 0)
        return false;
    if (PyObject_SetAttrString(g_bridge_module, "_owns_interpreter",
                              g_python_owned ? Py_True : Py_False) < 0) return false;
    PyObject *boot = PyRun_String(PYTHON_BOOTSTRAP, Py_file_input,
        PyModule_GetDict(g_bridge_module), PyModule_GetDict(g_bridge_module));
    if (!boot) {
        if (error_out) *error_out = python_error_atom(NULL, error_arena, "python bootstrap failed");
        return false;
    }

    Py_DECREF(boot);
    if (!g_bridge_module) {
        if (error_out) *error_out = python_error_atom(NULL, error_arena, "failed to import cetta_bridge");
        return false;
    }
    g_bridge_cetta_atom_class = PyObject_GetAttrString(g_bridge_module, "CettaAtom");
    g_bridge_operation_atom_class = PyObject_GetAttrString(g_bridge_module, "OperationAtom");
    g_bridge_value_atom_class = PyObject_GetAttrString(g_bridge_module, "ValueAtom");
    g_bridge_load_module = PyObject_GetAttrString(g_bridge_module, "_cetta_load_module");
    g_bridge_resolve = PyObject_GetAttrString(g_bridge_module, "_cetta_resolve");
    if (!g_bridge_cetta_atom_class || !g_bridge_operation_atom_class ||
        !g_bridge_load_module || !g_bridge_resolve) {
        if (error_out) *error_out = python_error_atom(NULL, error_arena, "python bootstrap missing bridge helpers");
        return false;
    }

    g_python_bootstrap_ready = true;
    return true;
}

static bool literal_token_name(const char *pattern) {
    if (!pattern || !*pattern) return false;
    for (const unsigned char *p = (const unsigned char *)pattern; *p; p++) {
        switch (*p) {
        case '[': case ']': case '(': case ')': case '{': case '}':
        case '+': case '?': case '*': case '|': case '^': case '$':
        case '\\':
            return false;
        default:
            break;
        }
    }
    return true;
}

/* The one text a token key matches, or NULL for a key that matches more than
 * one text. A key is a regular expression: an escaped character stands for
 * itself, so `np\.pi` is the word `np.pi`; an escaped letter or digit is a
 * character class or an anchor. */
static const char *literal_token_word(Arena *arena, const char *pattern) {
    if (!pattern || !*pattern) return NULL;
    char *word = arena_alloc(arena, strlen(pattern) + 1u);
    if (!word) return NULL;
    size_t length = 0u;
    for (const unsigned char *p = (const unsigned char *)pattern; *p; p++) {
        switch (*p) {
        case '[': case ']': case '(': case ')': case '{': case '}':
        case '+': case '?': case '*': case '|': case '^': case '$':
            return NULL;
        case '\\':
            if (!p[1] || isalnum(p[1]))
                return NULL;
            p++;
            break;
        default:
            break;
        }
        word[length++] = (char)*p;
    }
    word[length] = '\0';
    return length ? word : NULL;
}

static PyObject *call_python_load_module(const char *path, Arena *error_arena, Atom **error_out) {
    char unique_name[128];
    snprintf(unique_name, sizeof(unique_name), "cetta_ext_%llu",
             (unsigned long long)++g_bridge_module_counter);
    PyObject *module = PyObject_CallFunction(g_bridge_load_module, "ss", unique_name, path);
    if (!module) {
        if (error_out) *error_out = python_error_atom(NULL, error_arena, "python module load failed");
        return NULL;
    }
    return module;
}

static PyObject *python_make_metta_bridge(Arena *error_arena, Atom **error_out) {
    PyObject *cls = PyObject_GetAttrString(g_bridge_module, "MeTTa");
    if (!cls) {
        if (error_out) *error_out = python_error_atom(NULL, error_arena, "failed to fetch bridge MeTTa class");
        return NULL;
    }
    CettaLibraryContext *context = eval_current_library_context();
    /* Export hooks receive the session runner, independently of the lexical
       module receiving their tokens. Its retained identity, not an invoking
       foreign caller, determines the context of MeTTa.run. */
    uint64_t identity = context && context->session.language_id == CETTA_LANGUAGE_HE
        ? space_instance_id(context->top_module_space) : 0u;
    PyObject *instance = PyObject_CallFunction(cls, "K", (unsigned long long)identity);
    Py_DECREF(cls);
    if (!instance && error_out) {
        *error_out = python_error_atom(NULL, error_arena, "failed to construct bridge MeTTa");
    }
    return instance;
}

static PyObject *python_wrap_atom(Atom *atom, Arena *a) {
    char *text = atom_to_string(a, atom);
    return PyObject_CallFunction(g_bridge_cetta_atom_class, "s", text);
}

static Atom *parse_text_atom(Arena *a, const char *text) {
    size_t pos = 0;
    Atom *atom = parse_sexpr(a, text, &pos);
    if (!atom) {
        return atom_error(a, atom_symbol(a, "foreign-parse"),
                          atom_string(a, "foreign atom text parse failed"));
    }
    return atom;
}

static bool python_emit_single(CettaForeignRuntime *rt, Arena *a, PyObject *obj,
                               ResultSet *rs, Atom **error_out);

static bool python_emit_many(CettaForeignRuntime *rt, Arena *a, PyObject *obj,
                             ResultSet *rs, Atom **error_out) {
    if (PyList_Check(obj) || PyTuple_Check(obj)) {
        Py_ssize_t n = PySequence_Size(obj);
        for (Py_ssize_t i = 0; i < n; i++) {
            PyObject *item = PySequence_GetItem(obj, i);
            if (!item) {
                if (error_out) *error_out = python_error_atom(rt, a, "failed to read python result item");
                return false;
            }
            bool ok = python_emit_single(rt, a, item, rs, error_out);
            Py_DECREF(item);
            if (!ok) return false;
        }
        return true;
    }
    return python_emit_single(rt, a, obj, rs, error_out);
}

static char *python_long_text_owned(PyObject *obj) {
    if (!obj || !PyLong_Check(obj))
        return NULL;
    PyObject *text_obj = PyObject_Str(obj);
    if (!text_obj)
        return NULL;
    const char *text = PyUnicode_AsUTF8(text_obj);
    char *out = text ? strdup(text) : NULL;
    Py_DECREF(text_obj);
    return out;
}

static Atom *python_fraction_to_atom(Arena *a, PyObject *obj) {
    PyObject *num_obj = PyObject_GetAttrString(obj, "numerator");
    if (!num_obj) {
        PyErr_Clear();
        return NULL;
    }
    PyObject *den_obj = PyObject_GetAttrString(obj, "denominator");
    if (!den_obj) {
        Py_DECREF(num_obj);
        PyErr_Clear();
        return NULL;
    }
    if (!PyLong_Check(num_obj) || !PyLong_Check(den_obj)) {
        Py_DECREF(num_obj);
        Py_DECREF(den_obj);
        return NULL;
    }

    char *num = python_long_text_owned(num_obj);
    char *den = python_long_text_owned(den_obj);
    Py_DECREF(num_obj);
    Py_DECREF(den_obj);
    if (!num || !den) {
        free(num);
        free(den);
        return NULL;
    }
    size_t nlen = strlen(num);
    size_t dlen = strlen(den);
    char *text = cetta_malloc(nlen + dlen + 2);
    if (!text) { free(num); free(den); PyErr_NoMemory(); return NULL; }
    memcpy(text, num, nlen);
    text[nlen] = '/';
    memcpy(text + nlen + 1, den, dlen + 1);
    Atom *out = atom_rational(a, text);
    free(text);
    free(num);
    free(den);
    return out;
}

static bool python_emit_single(CettaForeignRuntime *rt, Arena *a, PyObject *obj,
                               ResultSet *rs, Atom **error_out) {
    if (obj == Py_None) {
        result_set_add(rs, atom_unit(a));
        return true;
    }

    if (g_bridge_value_atom_class && PyObject_IsInstance(obj, g_bridge_value_atom_class) == 1) {
        PyObject *value = PyObject_GetAttrString(obj, "value");
        if (!value) {
            if (error_out) *error_out = python_error_atom(rt, a, "failed to read ValueAtom.value");
            return false;
        }
        bool ok = python_emit_single(rt, a, value, rs, error_out);
        Py_DECREF(value);
        return ok;
    }

    if (g_bridge_operation_atom_class &&
        PyObject_IsInstance(obj, g_bridge_operation_atom_class) == 1) {
        PyObject *callable_obj = PyObject_GetAttrString(obj, "callable");
        if (!callable_obj) {
            if (error_out) *error_out = python_error_atom(rt, a, "failed to read OperationAtom.callable");
            return false;
        }
        PyObject *unwrap_obj = PyObject_GetAttrString(obj, "unwrap");
        bool unwrap = !unwrap_obj || PyObject_IsTrue(unwrap_obj);
        Py_XDECREF(unwrap_obj);
        result_set_add(rs, python_foreign_atom(rt, a, callable_obj, true, unwrap));
        Py_DECREF(callable_obj);
        return true;
    }

    if (g_bridge_cetta_atom_class && PyObject_IsInstance(obj, g_bridge_cetta_atom_class) == 1) {
        PyObject *text_obj = PyObject_GetAttrString(obj, "text");
        if (!text_obj) {
            if (error_out) *error_out = python_error_atom(rt, a, "failed to read CettaAtom.text");
            return false;
        }
        const char *text = PyUnicode_AsUTF8(text_obj);
        if (!text) {
            Py_DECREF(text_obj);
            if (error_out) *error_out = python_error_atom(rt, a, "failed to decode CettaAtom.text");
            return false;
        }
        result_set_add(rs, parse_text_atom(a, text));
        Py_DECREF(text_obj);
        return true;
    }

    if (PyBool_Check(obj)) {
        result_set_add(rs, atom_bool(a, obj == Py_True));
        return true;
    }
    if (PyLong_Check(obj)) {
        long long value = PyLong_AsLongLong(obj);
        if (PyErr_Occurred()) {
            if (!PyErr_ExceptionMatches(PyExc_OverflowError))
                return false;
            PyErr_Clear();
            PyObject *text_obj = PyObject_Str(obj);
            if (!text_obj)
                return false;
            const char *text = PyUnicode_AsUTF8(text_obj);
            Atom *big = text ? atom_bigint(a, text) : NULL;
            Py_DECREF(text_obj);
            if (!big)
                return false;
            result_set_add(rs, big);
            return true;
        }
        result_set_add(rs, atom_int(a, (int64_t)value));
        return true;
    }
    if (PyFloat_Check(obj)) {
        result_set_add(rs, atom_float(a, PyFloat_AsDouble(obj)));
        return true;
    }
    Atom *fraction = python_fraction_to_atom(a, obj);
    if (fraction) {
        result_set_add(rs, fraction);
        return true;
    }
    if (PyUnicode_Check(obj)) {
        Py_ssize_t length = 0;
        const char *text = PyUnicode_AsUTF8AndSize(obj, &length);
        if (!text || length < 0 || (uint64_t)length > UINT32_MAX)
            return false;
        /*
         * Python text is MeTTa text in every language. SWI Janus maps a
         * Python str to a Prolog atom by default, as the PIP interface
         * standard asks of Prologs that may lack strings; in PeTTa an atom
         * is a symbol, so that default turns data into a name: "true" would
         * equal True, text that spells an expression would read back as
         * code, and "" and NUL could not be spelled. A string keeps every
         * byte, prints quoted and comes back as it went in.
         */
        result_set_add(rs, atom_string_n(a, text, (size_t)length));
        return true;
    }

    if (PyCallable_Check(obj)) {
        result_set_add(rs, python_foreign_atom(rt, a, obj, true, true));
        return true;
    }

    result_set_add(rs, python_foreign_atom(rt, a, obj, false, true));
    return true;
}

static PyObject *python_fraction_from_atom(Atom *atom) {
    const char *text = atom_rational_cstr(atom);
    const char *slash = text ? strchr(text, '/') : NULL;
    if (!slash)
        return NULL;
    size_t nlen = (size_t)(slash - text);
    char *num_text = malloc(nlen + 1);
    if (!num_text)
        return PyErr_NoMemory();
    memcpy(num_text, text, nlen);
    num_text[nlen] = '\0';

    PyObject *num = PyLong_FromString(num_text, NULL, 10);
    PyObject *den = PyLong_FromString((char *)(slash + 1), NULL, 10);
    free(num_text);
    if (!num || !den) {
        Py_XDECREF(num);
        Py_XDECREF(den);
        return NULL;
    }
    PyObject *fractions = PyImport_ImportModule("fractions");
    if (!fractions) {
        Py_DECREF(num);
        Py_DECREF(den);
        return NULL;
    }
    PyObject *fraction_cls = PyObject_GetAttrString(fractions, "Fraction");
    Py_DECREF(fractions);
    if (!fraction_cls) {
        Py_DECREF(num);
        Py_DECREF(den);
        return NULL;
    }
    PyObject *out = PyObject_CallFunctionObjArgs(fraction_cls, num, den, NULL);
    Py_DECREF(fraction_cls);
    Py_DECREF(num);
    Py_DECREF(den);
    return out;
}

static PyObject *python_from_atom(Arena *, Atom *, bool);
static PyObject *python_from_atom_policy(Arena *a, Atom *atom, bool unwrap, bool object_mode) {
    if (!unwrap) {
        return python_wrap_atom(atom, a);
    }

    if (atom->kind == ATOM_GROUNDED) {
        switch (atom->ground.gkind) {
        case GV_INT:
            return PyLong_FromLongLong(atom->ground.ival);
        case GV_FLOAT:
            return PyFloat_FromDouble(atom->ground.fval);
        case GV_BOOL:
            return PyBool_FromLong(atom->ground.bval ? 1 : 0);
        case GV_STRING:
            return PyUnicode_DecodeUTF8(atom->ground.sval, atom->ground.slen, "strict");
        case GV_BIGINT:
            return PyLong_FromString((char *)atom_bigint_cstr(atom), NULL, 10);
        case GV_RATIONAL:
            return python_fraction_from_atom(atom);
        case GV_BINDINGS:
            if (object_mode) break;
            return python_wrap_atom(atom, a);
        case GV_FOREIGN: {
            CettaForeignValue *value = foreign_python_record(atom);
            if (value && value->backend == CETTA_FOREIGN_BACKEND_PYTHON) {
                if (!value->obj) {
                    PyErr_SetString(PyExc_RuntimeError, "Python object has been released");
                    return NULL;
                }
                Py_INCREF(value->obj);
                return value->obj;
            }
            break;
        }
        default:
            break;
        }
    }

    if (atom->kind == ATOM_SYMBOL) {
        bool truth = false;
        if (foreign_language_is_petta() && petta_semantics_truth_value(atom, &truth))
            return PyBool_FromLong(truth);
        const char *name = atom_name_cstr(atom);
        return name ? PyUnicode_FromStringAndSize(name, atom_symbol_length(atom)) : NULL;
    }
    if (atom->kind == ATOM_EXPR &&
        (object_mode || (eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_PETTA))) {
        typedef struct {
            Atom *expression;
            PyObject *list;
            CettaExprIndex next;
        } PythonListFrame;
        PyObject *root = PyList_New(
            (Py_ssize_t)atom->expr.len);
        if (!root)
            return NULL;
        PythonListFrame *frames = NULL;
        size_t frame_len = 0u;
        size_t frame_cap = 0u;
#define PYTHON_LIST_PUSH(expression_value, list_value) do { \
    if (frame_len == frame_cap) { \
        size_t next_cap = frame_cap ? frame_cap * 2u : 32u; \
        if (next_cap <= frame_cap || \
            next_cap > SIZE_MAX / sizeof(*frames)) { \
            PyErr_NoMemory(); \
            Py_DECREF(root); \
            free(frames); \
            return NULL; \
        } \
        PythonListFrame *grown = realloc(frames, next_cap * sizeof(*frames)); \
        if (!grown) { \
            PyErr_NoMemory(); Py_DECREF(root); free(frames); return NULL; \
        } \
        frames = grown; \
        frame_cap = next_cap; \
    } \
    frames[frame_len++] = (PythonListFrame){ \
        .expression = (expression_value), \
        .list = (list_value), \
        .next = 0u, \
    }; \
} while (0)
        PYTHON_LIST_PUSH(atom, root);
        while (frame_len > 0u) {
            PythonListFrame *frame =
                &frames[frame_len - 1u];
            if (frame->next >=
                frame->expression->expr.len) {
                frame_len--;
                continue;
            }
            CettaExprIndex index = frame->next++;
            Atom *child =
                frame->expression->expr.elems[index];
            if (child && child->kind == ATOM_EXPR) {
                PyObject *nested = PyList_New(
                    (Py_ssize_t)child->expr.len);
                if (!nested) {
                    Py_DECREF(root);
                    free(frames);
                    return NULL;
                }
                PyList_SET_ITEM(
                    frame->list, (Py_ssize_t)index, nested);
                PYTHON_LIST_PUSH(child, nested);
                continue;
            }
            PyObject *item =
                python_from_atom_policy(a, child, unwrap, object_mode);
            if (!item) {
                Py_DECREF(root);
                free(frames);
                return NULL;
            }
            PyList_SET_ITEM(
                frame->list, (Py_ssize_t)index, item);
        }
        free(frames);
#undef PYTHON_LIST_PUSH
        return root;
    }
    if (object_mode) {
        PyErr_SetString(PyExc_TypeError, "expected a scalar, tuple or retained Python object");
        return NULL;
    }
    return python_wrap_atom(atom, a);
}

static PyObject *python_from_atom(Arena *a, Atom *atom, bool unwrap) {
    return python_from_atom_policy(a, atom, unwrap, false);
}

Atom *cetta_foreign_object_wrap(CettaForeignRuntime *rt, Arena *a, void *object) {
    CettaForeignValue *value = foreign_new_python_value(rt, object,
        PyCallable_Check((PyObject *)object), true);
    if (!value) return NULL;
    value->object_mode = true;
    return atom_foreign(a, value);
}
void *cetta_foreign_object_borrow(const Atom *atom) {
    CettaForeignValue *value = foreign_python_record(atom);
    return value && value->object_mode ? value->obj : NULL;
}
void *cetta_foreign_python_value(const Atom *atom) {
    CettaForeignValue *value = foreign_python_record(atom);
    return value ? value->obj : NULL;
}
static bool python_emit_object(CettaForeignRuntime *rt, Arena *a, PyObject *obj,
                               ResultSet *rs, Atom **error) {
    (void)error;
    Atom *value = NULL;
    if (PyBool_Check(obj)) value = foreign_language_is_petta()
        ? petta_semantics_boolean_value(a, obj == Py_True) : atom_bool(a, obj == Py_True);
    else if (PyLong_CheckExact(obj)) {
        int overflow = 0;
        long long integer = PyLong_AsLongLongAndOverflow(obj, &overflow);
        if (PyErr_Occurred()) return false;
        if (overflow) {
            char *text = python_long_text_owned(obj);
            if (!text) return false;
            value = atom_bigint(a, text);
            free(text);
        } else value = atom_int(a, integer);
    } else if (PyFloat_CheckExact(obj)) value = atom_float(a, PyFloat_AS_DOUBLE(obj));
    else if (PyUnicode_CheckExact(obj)) {
        Py_ssize_t length = 0;
        const char *text = PyUnicode_AsUTF8AndSize(obj, &length);
        if (!text) return false;
        if ((uint64_t)length > UINT32_MAX) {
            PyErr_SetString(PyExc_OverflowError, "string exceeds CeTTa's atom size");
            return false;
        }
        value = atom_string_n(a, text, (size_t)length);
    } else value = cetta_foreign_object_wrap(rt, a, obj);
    if (!value) { if (!PyErr_Occurred()) PyErr_NoMemory(); return false; }
    result_set_add(rs, value);
    return true;
}

static Atom *python_object_error(CettaForeignRuntime *rt, Arena *a, const char *message) {
    PyObject *type = NULL, *value = NULL, *traceback = NULL;
    PyErr_Fetch(&type, &value, &traceback);
    PyErr_NormalizeException(&type, &value, &traceback);
    if (!value) { value = PyObject_CallFunction(PyExc_RuntimeError, "s", message); }
    if (!value) { Py_XDECREF(type); Py_XDECREF(traceback); PyErr_Clear(); return foreign_error_atom(a, message); }
    if (traceback) PyException_SetTraceback(value, traceback);
    Atom *object = cetta_foreign_object_wrap(rt, a, value);
    if (!object) {
        Py_XDECREF(type); Py_DECREF(value); Py_XDECREF(traceback);
        return NULL;
    }
    foreign_python_record(object)->exception = true;
    Atom *error = atom_error(a, atom_expr3(a, atom_symbol(a, "python_error"),
        atom_symbol(a, Py_TYPE(value)->tp_name), object), atom_var_with_id(a, "_", fresh_var_id()));
    Py_XDECREF(type); Py_DECREF(value); Py_XDECREF(traceback);
    return error;
}

static void *python_exception_payload(const Atom *formal) {
    if (!formal || formal->kind != ATOM_EXPR || formal->expr.len != 3u ||
        !atom_is_symbol(formal->expr.elems[0], "python_error")) return NULL;
    CettaForeignValue *value = foreign_python_record(formal->expr.elems[2]);
    return value && value->exception ? value->obj : NULL;
}

void *cetta_foreign_python_he_exception(const Atom *atom) {
    if (!atom || atom->kind != ATOM_EXPR || atom->expr.len != 3u ||
        !atom_is_symbol(atom->expr.elems[0], "Error")) return NULL;
    return python_exception_payload(atom->expr.elems[2]);
}

void *cetta_foreign_python_exception(const Atom *atom) {
    if (!atom || atom->kind != ATOM_EXPR || atom->expr.len != 3u ||
        !atom_is_symbol(atom->expr.elems[0], "Error")) return NULL;
    void *exception = python_exception_payload(atom->expr.elems[1]);
    return exception ? exception : cetta_foreign_python_he_exception(atom);
}

Atom *cetta_foreign_he_error_value(Arena *arena, Atom *call, Atom *error) {
    if (cetta_foreign_python_he_exception(error)) return error;
    if (!call || !cetta_foreign_python_exception(error)) return NULL;
    return atom_error(arena, call, error->expr.elems[1]);
}

typedef struct {
    PyObject *sequence;
    Py_ssize_t length;
    Py_ssize_t next;
    Atom **elements;
    Atom **target;
    bool owns_sequence;
} PythonPettaSequenceFrame;

static bool python_emit_petta_value(
    CettaForeignRuntime *rt, Arena *a, PyObject *obj,
    ResultSet *rs, Atom **error_out) {
    if (!PyList_Check(obj) && !PyTuple_Check(obj))
        return python_emit_single(rt, a, obj, rs, error_out);

    PythonPettaSequenceFrame *frames = NULL;
    size_t frame_len = 0u;
    size_t frame_cap = 0u;
    Atom *root = NULL;
#define PYTHON_SEQUENCE_PUSH(sequence_value, target_value, owned_value) do { \
    Py_ssize_t sequence_len = PySequence_Size(sequence_value); \
    if (sequence_len < 0 || \
        (uint64_t)sequence_len > (uint64_t)UINT32_MAX) { \
        if (error_out && !*error_out) \
            *error_out = python_error_atom(rt, \
                a, "python sequence conversion failed"); \
        if (owned_value) \
            Py_DECREF(sequence_value); \
        goto sequence_failure; \
    } \
    if (frame_len == frame_cap) { \
        size_t next_cap = frame_cap ? frame_cap * 2u : 32u; \
        if (next_cap <= frame_cap || \
            next_cap > SIZE_MAX / sizeof(*frames)) { \
            if (error_out && !*error_out) \
                *error_out = foreign_error_atom( \
                    a, "python sequence nesting is too large"); \
            if (owned_value) \
                Py_DECREF(sequence_value); \
            goto sequence_failure; \
        } \
        PythonPettaSequenceFrame *grown = realloc(frames, next_cap * sizeof(*frames)); \
        if (!grown) { \
            PyErr_NoMemory(); \
            if (owned_value) Py_DECREF(sequence_value); \
            goto sequence_failure; \
        } \
        frames = grown; \
        frame_cap = next_cap; \
    } \
    Atom **sequence_elements = sequence_len > 0 \
        ? arena_alloc( \
              a, sizeof(*sequence_elements) * \
                     (size_t)sequence_len) \
        : NULL; \
    if (sequence_len > 0 && !sequence_elements) { \
        if (error_out && !*error_out) \
            *error_out = foreign_error_atom( \
                a, "python sequence atom allocation failed"); \
        if (owned_value) \
            Py_DECREF(sequence_value); \
        goto sequence_failure; \
    } \
    frames[frame_len++] = (PythonPettaSequenceFrame){ \
        .sequence = (sequence_value), \
        .length = sequence_len, \
        .next = 0, \
        .elements = sequence_elements, \
        .target = (target_value), \
        .owns_sequence = (owned_value), \
    }; \
} while (0)

    PYTHON_SEQUENCE_PUSH(obj, &root, false);
    while (frame_len > 0u) {
        PythonPettaSequenceFrame *frame =
            &frames[frame_len - 1u];
        if (frame->next >= frame->length) {
            Atom *value = atom_expr(
                a, frame->elements,
                (CettaExprLen)frame->length);
            if (!value) {
                if (error_out && !*error_out)
                    *error_out = foreign_error_atom(
                        a, "python sequence atom allocation failed");
                goto sequence_failure;
            }
            *frame->target = value;
            if (frame->owns_sequence)
                Py_DECREF(frame->sequence);
            frame_len--;
            continue;
        }

        Py_ssize_t index = frame->next++;
        PyObject *item =
            PySequence_GetItem(frame->sequence, index);
        if (!item) {
            if (error_out && !*error_out)
                *error_out = python_error_atom(
                    rt, a, "python sequence item conversion failed");
            goto sequence_failure;
        }
        Atom **target = &frame->elements[index];
        if (PyList_Check(item) || PyTuple_Check(item)) {
            PYTHON_SEQUENCE_PUSH(item, target, true);
            continue;
        }

        ResultSet scalar;
        result_set_init(&scalar);
        bool ok =
            python_emit_single(rt, a, item, &scalar, error_out);
        Py_DECREF(item);
        if (!ok || scalar.len != 1u) {
            result_set_free(&scalar);
            if (error_out && !*error_out)
                *error_out = foreign_error_atom(
                    a, "python sequence item is not a value");
            goto sequence_failure;
        }
        *target = scalar.items[0];
        result_set_free(&scalar);
    }
    free(frames);
#undef PYTHON_SEQUENCE_PUSH
    result_set_add(rs, root);
    return true;

sequence_failure:
    while (frame_len > 0u) {
        PythonPettaSequenceFrame *frame =
            &frames[--frame_len];
        if (frame->owns_sequence)
            Py_DECREF(frame->sequence);
    }
    free(frames);
#undef PYTHON_SEQUENCE_PUSH
    return false;
}

static bool parse_optional_unwrap(Atom **args, uint32_t nargs,
                                  uint32_t start_index, bool *unwrap_out) {
    bool unwrap = true;
    for (uint32_t i = start_index; i < nargs; i++) {
        Atom *arg = args[i];
        if (arg->kind == ATOM_GROUNDED && arg->ground.gkind == GV_BOOL) {
            unwrap = arg->ground.bval;
        }
    }
    *unwrap_out = unwrap;
    return true;
}

static const char *string_like_atom(Atom *atom) {
    if (!atom) return NULL;
    if (atom->kind == ATOM_SYMBOL) return atom_name_cstr(atom);
    if (atom->kind == ATOM_GROUNDED && atom->ground.gkind == GV_STRING) {
        return atom->ground.sval;
    }
    return NULL;
}

static bool python_path_segment_start_char(char c) {
    return isalpha((unsigned char)c) || c == '_';
}

static bool python_path_segment_char(char c) {
    return isalnum((unsigned char)c) || c == '-' || c == '_' || c == '!' || c == '?';
}

static bool python_path_is_canonical_namespace(const char *path) {
    if (!path || !*path || !strchr(path, ':') || path[0] == ':') {
        return false;
    }
    bool at_segment_start = true;
    for (const char *p = path; *p; p++) {
        if (*p == ':') {
            if (at_segment_start || p[1] == '\0' || p[1] == ':') {
                return false;
            }
            at_segment_start = true;
            continue;
        }
        if (at_segment_start) {
            if (!python_path_segment_start_char(*p)) {
                return false;
            }
            at_segment_start = false;
            continue;
        }
        if (!python_path_segment_char(*p)) {
            return false;
        }
    }
    return !at_segment_start;
}

static PyObject *python_resolve_path(CettaForeignRuntime *rt,
                                     Atom *path_atom, PyObject *base,
                                     Arena *a, Atom **error_out) {
    const char *path = string_like_atom(path_atom);
    if (!path) {
        if (error_out) *error_out = foreign_error_atom(a, "python path must be a symbol or string");
        return NULL;
    }
    const char *resolved_path = path;
    if (path_atom->kind == ATOM_SYMBOL && python_path_is_canonical_namespace(path)) {
        size_t len = strlen(path);
        char *buf = arena_alloc(a, len + 1);
        if (!buf) {
            if (error_out) *error_out = foreign_error_atom(a, "python path allocation failed");
            return NULL;
        }
        for (size_t i = 0; i < len; i++) {
            buf[i] = (path[i] == ':') ? '.' : path[i];
        }
        buf[len] = '\0';
        resolved_path = buf;
    }
    PyObject *result = base
        ? PyObject_CallFunction(g_bridge_resolve, "sO", resolved_path, base)
        : PyObject_CallFunction(g_bridge_resolve, "s", resolved_path);
    if (!result && error_out) {
        *error_out = python_error_atom(rt, a, "python path resolution failed");
    }
    return result;
}

static PyObject *python_invoke(Arena *a, PyObject *callable, bool unwrap,
        bool object_mode, Atom **args, uint32_t nargs) {
    if (!callable) {
        PyErr_SetString(PyExc_RuntimeError, "Python callable has been released");
        return NULL;
    }
    PyObject *small[16] = {0}, **vector = small, *names = NULL, *result = NULL;
    CettaForeignValue *kw = nargs ? foreign_python_record(args[nargs - 1u]) : NULL;
    PyObject *dict = kw && kw->keywords ? kw->obj : NULL;
    /* Argument conversion can run Python finalizers. Snapshot keyword entries
     * before sizing the vector so mutations cannot change its cardinality. */
    dict = dict ? PyDict_Copy(dict) : NULL;
    if (kw && kw->keywords && !dict) return NULL;
    size_t positional = nargs - (dict ? 1u : 0u), converted = 0;
    size_t count = positional + (dict ? (size_t)PyDict_Size(dict) : 0u);
    if (count > sizeof(small) / sizeof(*small)) {
        vector = calloc(count, sizeof(*vector));
        if (!vector) { Py_XDECREF(dict); return PyErr_NoMemory(); }
    }
    for (; converted < positional; converted++) {
        CettaForeignValue *arg = foreign_python_record(args[converted]);
        if (arg && arg->keywords) {
            PyErr_SetString(PyExc_TypeError, "py:kwargs must be the final argument");
            goto done;
        }
        vector[converted] = python_from_atom_policy(a, args[converted], unwrap, object_mode);
        if (!vector[converted]) goto done;
    }
    if (dict) {
        names = PyTuple_New((Py_ssize_t)(count - positional));
        if (!names) goto done;
        Py_ssize_t pos = 0, index = 0;
        PyObject *key, *value;
        while (PyDict_Next(dict, &pos, &key, &value)) {
            if (!PyUnicode_Check(key)) {
                PyErr_SetString(PyExc_TypeError, "keyword names must be strings");
                goto done;
            }
            PyTuple_SET_ITEM(names, index++, Py_NewRef(key));
            vector[converted++] = Py_NewRef(value);
        }
    }
    result = PyObject_Vectorcall(callable, vector, positional, names);
done:
    for (size_t i = 0; i < converted; i++) Py_DECREF(vector[i]);
    if (vector != small) free(vector);
    Py_XDECREF(names);
    Py_XDECREF(dict);
    return result;
}

static bool python_call_object(CettaForeignRuntime *rt, Space *space, Arena *a,
                               PyObject *callable, bool unwrap, bool object_mode,
                               Atom **args, uint32_t nargs,
                               ResultSet *rs, Atom **error_out) {

    __attribute__((cleanup(python_space_hold_release))) void *space_hold =
        space_lifetime_pin ? space_lifetime_pin(space) : NULL;
    Space *saved_space = g_python_callback_space;
    g_python_callback_space = space;
    PyObject *result = python_invoke(a, callable, unwrap, object_mode, args, nargs);
    g_python_callback_space = saved_space;
    if (!result) {
        if (error_out) *error_out = object_mode
            ? python_object_error(rt, a, "Python callable failed")
            : python_error_atom(rt, a, "python callable failed");
        return false;
    }
    bool petta_result =
        eval_current_language_id &&
        eval_current_language_id() == CETTA_LANGUAGE_PETTA;
    bool ok = object_mode ? python_emit_object(rt, a, result, rs, error_out) : petta_result
        ? python_emit_petta_value(
              rt, a, result, rs, error_out)
        : python_emit_many(
              rt, a, result, rs, error_out);
    if (object_mode && !ok && error_out)
        *error_out = python_object_error(rt, a, "Python result conversion failed");
    Py_DECREF(result);
    return ok;
}

static long python_callable_arity(PyObject *callable_obj) {
    long arity = -1;
    PyObject *code = PyObject_GetAttrString(callable_obj, "__code__");
    if (!code) {
        PyErr_Clear();
        return -1;
    }
    PyObject *argc_obj = PyObject_GetAttrString(code, "co_argcount");
    if (argc_obj) {
        arity = PyLong_AsLong(argc_obj);
        Py_DECREF(argc_obj);
    } else {
        PyErr_Clear();
    }
    Py_DECREF(code);
    return arity;
}

static Atom *module_export_lhs(Arena *a, const char *name, long arity, Atom ***vars_out) {
    uint32_t nargs = arity > 0 ? (uint32_t)arity : 0;
    Atom **elems = arena_alloc(a, sizeof(Atom *) * (nargs + 1));
    Atom **vars = nargs > 0 ? arena_alloc(a, sizeof(Atom *) * nargs) : NULL;
    if (!elems || (nargs && !vars)) return NULL;
    elems[0] = atom_symbol(a, name);
    for (uint32_t i = 0; i < nargs; i++) {
        char buf[32];
        snprintf(buf, sizeof(buf), "arg%u", i);
        vars[i] = atom_var(a, buf);
        elems[i + 1] = vars[i];
    }
    if (vars_out) *vars_out = vars;
    return atom_expr(a, elems, nargs + 1);
}

static bool module_add_export_constant_direct(Space *target_space,
                                              const char *name,
                                              Atom *value_atom) {
    if (!target_space || !target_space->native.universe || !name || !value_atom)
        return false;

    TermUniverse *universe = target_space->native.universe;
    AtomId lhs_head_id =
        tu_intern_symbol(universe, symbol_intern_cstr(g_symbols, name));
    if (lhs_head_id == CETTA_ATOM_ID_NONE)
        return false;

    AtomId lhs_id = tu_expr_from_ids(universe, &lhs_head_id, 1);
    if (lhs_id == CETTA_ATOM_ID_NONE)
        return false;

    AtomId rhs_id = term_universe_store_atom_id(universe, NULL, value_atom);
    if (rhs_id == CETTA_ATOM_ID_NONE || !tu_hdr(universe, rhs_id))
        return false;

    AtomId eq_head_id = tu_intern_symbol(universe, g_builtin_syms.equals);
    AtomId eq_children[3] = {eq_head_id, lhs_id, rhs_id};
    AtomId eq_id = tu_expr_from_ids(universe, eq_children, 3);
    if (eq_id == CETTA_ATOM_ID_NONE)
        return false;

    space_add_atom_id(target_space, eq_id);
    return true;
}

static bool module_add_export_constant(CettaForeignRuntime *rt, Space *target_space,
                                       Arena *persistent_arena,
                                       const char *name, PyObject *value_obj,
                                       Atom **error_out) {
    ResultSet rs;
    result_set_init(&rs);
    bool ok = python_emit_single(rt, persistent_arena, value_obj, &rs, error_out) &&
              rs.len == 1;
    if (ok) {
        if (!module_add_export_constant_direct(target_space, name, rs.items[0])) {
            Atom *lhs = module_export_lhs(persistent_arena, name, 0, NULL);
            Atom *eq = atom_expr3(persistent_arena,
                                  atom_symbol(persistent_arena, "="),
                                  lhs,
                                  rs.items[0]);
            (void)space_admit_atom(target_space, persistent_arena, eq);
        }
    }
    result_set_free(&rs);
    return ok;
}

static bool module_add_export_callable(CettaForeignRuntime *rt, Space *target_space,
                                       Arena *persistent_arena,
                                       const char *name, PyObject *callable_obj,
                                       bool unwrap, long arity) {
    if (arity < 0) arity = 0;
    Atom **vars = NULL;
    Atom *lhs = module_export_lhs(persistent_arena, name, arity, &vars);
    Atom **rhs_elems = arena_alloc(persistent_arena, sizeof(Atom *) * ((uint32_t)arity + 1));
    if (!lhs || !rhs_elems) return false;
    rhs_elems[0] = python_foreign_atom(rt, persistent_arena, callable_obj, true, unwrap);
    if (!rhs_elems[0]) return false;
    for (uint32_t i = 0; i < (uint32_t)arity; i++) {
        rhs_elems[i + 1] = vars[i];
    }
    Atom *rhs = atom_expr(persistent_arena, rhs_elems, (uint32_t)arity + 1);
    Atom *eq = atom_expr3(persistent_arena,
                          atom_symbol(persistent_arena, "="),
                          lhs,
                          rhs);
    (void)space_admit_atom(target_space, persistent_arena, eq);
    return true;
}

static bool module_add_export_value(CettaForeignRuntime *rt, Space *target_space,
                                    Arena *persistent_arena,
                                    const char *name, PyObject *value_obj,
                                    Atom **error_out) {
    if (g_bridge_operation_atom_class &&
        PyObject_IsInstance(value_obj, g_bridge_operation_atom_class) == 1) {
        PyObject *callable_obj = PyObject_GetAttrString(value_obj, "callable");
        if (!callable_obj) {
            if (error_out) *error_out = python_error_atom(rt, persistent_arena, "failed to read OperationAtom.callable");
            return false;
        }
        PyObject *unwrap_obj = PyObject_GetAttrString(value_obj, "unwrap");
        bool unwrap = !unwrap_obj || PyObject_IsTrue(unwrap_obj);
        Py_XDECREF(unwrap_obj);
        long arity = python_callable_arity(callable_obj);
        bool ok = module_add_export_callable(rt, target_space, persistent_arena,
                                             name, callable_obj, unwrap, arity);
        Py_DECREF(callable_obj);
        return ok;
    }

    if (PyCallable_Check(value_obj)) {
        return module_add_export_callable(rt, target_space, persistent_arena,
                                          name, value_obj, true,
                                          python_callable_arity(value_obj));
    }

    return module_add_export_constant(rt, target_space, persistent_arena,
                                      name, value_obj, error_out);
}

static bool module_export_dict(CettaForeignRuntime *rt, Space *target_space,
                               Arena *persistent_arena,
                               PyObject *mapping, Atom **error_out) {
    PyObject *items = PyMapping_Items(mapping);
    if (!items) {
        if (error_out) *error_out = python_error_atom(rt, persistent_arena, "python module export mapping failed");
        return false;
    }
    Py_ssize_t len = PyList_Size(items);
    for (Py_ssize_t i = 0; i < len; i++) {
        PyObject *pair = PyList_GetItem(items, i);
        PyObject *key = PyTuple_GetItem(pair, 0);
        PyObject *value = PyTuple_GetItem(pair, 1);
        const char *token = PyUnicode_Check(key) ? PyUnicode_AsUTF8(key) : NULL;
        if (!token || !literal_token_name(token)) {
            continue;
        }
        if (!module_add_export_value(rt, target_space, persistent_arena, token, value, error_out)) {
            Py_DECREF(items);
            return false;
        }
    }
    Py_DECREF(items);
    return true;
}

bool cetta_foreign_load_module(CettaForeignRuntime *rt,
                               const char *canonical_path,
                               Space *target_space,
                               Arena *persistent_arena,
                               Atom **error_out) {
    __attribute__((cleanup(python_execution_guard_leave)))
    PythonExecutionGuard python = {0};
    if (!python_execution_guard_enter(
            &python, persistent_arena, error_out)) {
        return false;
    }
    if (!ensure_python_bridge(persistent_arena, error_out)) return false;

    PyObject *module = call_python_load_module(canonical_path, persistent_arena, error_out);
    if (!module) return false;

    PyObject *names = PyObject_Dir(module);
    if (!names) {
        Py_DECREF(module);
        if (error_out) *error_out = python_error_atom(rt, persistent_arena, "failed to enumerate python module exports");
        return false;
    }

    bool ok = true;
    __attribute__((cleanup(python_space_hold_release))) void *space_hold =
        space_lifetime_pin ? space_lifetime_pin(target_space) : NULL;
    Space *saved_space = g_python_callback_space;
    g_python_callback_space = target_space;

    Py_ssize_t n = PyList_Size(names);
    for (Py_ssize_t i = 0; i < n; i++) {
        PyObject *name_obj = PyList_GetItem(names, i);
        const char *name = PyUnicode_Check(name_obj) ? PyUnicode_AsUTF8(name_obj) : NULL;
        if (!name) continue;
        PyObject *attr = PyObject_GetAttrString(module, name);
        if (!attr) {
            ok = false;
            if (error_out) *error_out = python_error_atom(rt, persistent_arena, "failed to inspect python module attribute");
            break;
        }
        if (!PyObject_HasAttrString(attr, "metta_type")) {
            Py_DECREF(attr);
            continue;
        }

        PyObject *pass_metta_obj = PyObject_GetAttrString(attr, "metta_pass_metta");
        bool pass_metta = pass_metta_obj && PyObject_IsTrue(pass_metta_obj);
        Py_XDECREF(pass_metta_obj);

        PyObject *mapping = pass_metta
            ? python_make_metta_bridge(persistent_arena, error_out)
            : NULL;
        if (pass_metta && !mapping) {
            Py_DECREF(attr);
            ok = false;
            if (error_out) *error_out = python_error_atom(rt, persistent_arena, "failed to construct MeTTa bridge for python module");
            break;
        }

        PyObject *exports = pass_metta
            ? PyObject_CallFunctionObjArgs(attr, mapping, NULL)
            : PyObject_CallFunctionObjArgs(attr, NULL);
        Py_XDECREF(mapping);
        if (!exports) {
            Py_DECREF(attr);
            ok = false;
            if (error_out) *error_out = python_error_atom(rt, persistent_arena, "python register_atoms function failed");
            break;
        }

        if (PyMapping_Check(exports)) {
            ok = module_export_dict(rt, target_space, persistent_arena, exports, error_out);
        }
        Py_DECREF(exports);
        Py_DECREF(attr);
        if (!ok) break;
    }

    g_python_callback_space = saved_space;
    Py_DECREF(names);
    Py_DECREF(module);
    return ok;
}

struct CettaForeignHEModule {
    CettaForeignRuntime *runtime;
    CettaForeignValue *module;
};

bool cetta_foreign_he_module_execute(CettaForeignRuntime *rt,
                                     const char *canonical_path,
                                     const uint8_t *source, size_t length,
                                     Arena *arena,
                                     CettaForeignHEModule **out,
                                     Atom **error_out) {
    if (out)
        *out = NULL;
    __attribute__((cleanup(python_execution_guard_leave)))
    PythonExecutionGuard python = {0};
    if (!python_execution_guard_enter(&python, arena, error_out))
        return false;
    if (!ensure_python_bridge(arena, error_out))
        return false;
    char unique_name[128];
    snprintf(unique_name, sizeof(unique_name), "cetta_ext_%llu",
             (unsigned long long)++g_bridge_module_counter);
    PyObject *module = source
        ? PyObject_CallFunction(g_bridge_load_module, "ssy#", unique_name,
                                canonical_path, (const char *)source,
                                (Py_ssize_t)length)
        : PyObject_CallFunction(g_bridge_load_module, "ss", unique_name,
                                canonical_path);
    if (!module) {
        if (error_out)
            *error_out = python_error_atom(rt, arena, "python module load failed");
        return false;
    }
    if (!out) {
        Py_DECREF(module);
        return true;
    }
    CettaForeignHEModule *loaded = cetta_malloc(sizeof(*loaded));
    if (!loaded) { Py_DECREF(module); PyErr_NoMemory(); return false; }
    loaded->runtime = rt;
    loaded->module = foreign_new_python_value(rt, module, false, true);
    Py_DECREF(module);
    if (!loaded->module) { free(loaded); return false; }
    foreign_record_retain(loaded->module);
    *out = loaded;
    return true;
}

void cetta_foreign_he_module_release(CettaForeignHEModule *module) {
    if (!module)
        return;
    if (module->module) foreign_record_release(module->module);
    free(module);
}

void cetta_foreign_he_exports_free(CettaForeignHEExport *exports, size_t count) {
    for (size_t i = 0u; exports && i < count; i++)
        free(exports[i].name);
    free(exports);
}

/* The atom a reader gives for one registered value. A token's value is its
 * constructor; for a word the matched text is the word itself. */
static Atom *he_export_atom(CettaForeignRuntime *rt, Arena *arena,
                            const char *name, PyObject *value, bool token,
                            Atom **error_out) {
    PyObject *constructed = token ? PyObject_CallFunction(value, "s", name) : NULL;
    if (token && !constructed) {
        if (error_out)
            *error_out = python_error_atom(rt, arena, "python token constructor failed");
        return NULL;
    }
    PyObject *object = token ? constructed : value;
    Atom *atom = NULL;
    if (g_bridge_operation_atom_class &&
        PyObject_IsInstance(object, g_bridge_operation_atom_class) == 1) {
        PyObject *callable = PyObject_GetAttrString(object, "callable");
        PyObject *unwrap = PyObject_GetAttrString(object, "unwrap");
        if (callable)
            atom = python_foreign_atom(rt, arena, callable, true, !unwrap || PyObject_IsTrue(unwrap));
        else if (error_out)
            *error_out = python_error_atom(rt, arena, "failed to read OperationAtom.callable");
        PyErr_Clear();
        Py_XDECREF(unwrap);
        Py_XDECREF(callable);
    } else if (PyCallable_Check(object)) {
        atom = python_foreign_atom(rt, arena, object, true, true);
    } else {
        ResultSet rs;
        result_set_init(&rs);
        if (python_emit_single(rt, arena, object, &rs, error_out) && rs.len == 1)
            atom = rs.items[0];
        result_set_free(&rs);
    }
    Py_XDECREF(constructed);
    return atom;
}

bool cetta_foreign_he_module_exports(CettaForeignHEModule *module, Arena *arena,
                                     CettaForeignHEExport **exports_out,
                                     size_t *count_out, Atom **error_out) {
    *exports_out = NULL;
    *count_out = 0u;
    __attribute__((cleanup(python_execution_guard_leave)))
    PythonExecutionGuard python = {0};
    if (!module || !python_execution_guard_enter(&python, arena, error_out))
        return false;
    CettaForeignRuntime *rt = module->runtime;
    if (!module->module->obj) return false;
    PyObject *names = PyObject_Dir(module->module->obj);
    if (!names) {
        if (error_out)
            *error_out = python_error_atom(rt, arena, "failed to enumerate python module exports");
        return false;
    }
    CettaForeignHEExport *exports = NULL;
    size_t count = 0u, capacity = 0u;
    bool ok = true;
    for (Py_ssize_t i = 0; ok && i < PyList_Size(names); i++) {
        PyObject *attr = PyObject_GetAttr(module->module->obj, PyList_GetItem(names, i));
        if (!attr) {
            ok = false;
            break;
        }
        PyObject *kind = PyObject_GetAttrString(attr, "metta_type");
        if (!kind) {
            PyErr_Clear();
            Py_DECREF(attr);
            continue;
        }
        bool token = PyLong_Check(kind) && PyLong_AsLong(kind) == 2;
        Py_DECREF(kind);
        PyObject *pass = PyObject_GetAttrString(attr, "metta_pass_metta");
        bool pass_metta = pass && PyObject_IsTrue(pass);
        PyErr_Clear();
        Py_XDECREF(pass);
        PyObject *runner = pass_metta ? python_make_metta_bridge(arena, error_out) : NULL;
        PyObject *mapping = pass_metta
            ? (runner ? PyObject_CallFunctionObjArgs(attr, runner, NULL) : NULL)
            : PyObject_CallFunctionObjArgs(attr, NULL);
        Py_XDECREF(runner);
        Py_DECREF(attr);
        PyObject *items = mapping && PyMapping_Check(mapping)
            ? PyMapping_Items(mapping) : NULL;
        ok = mapping != NULL && (items != NULL || !PyMapping_Check(mapping));
        for (Py_ssize_t j = 0; ok && items && j < PyList_Size(items); j++) {
            PyObject *pair = PyList_GetItem(items, j);
            PyObject *key = PyTuple_GetItem(pair, 0);
            const char *pattern = key && PyUnicode_Check(key) ? PyUnicode_AsUTF8(key) : NULL;
            const char *word = literal_token_word(arena, pattern);
            if (!word) {
                PyErr_Clear();
                continue;
            }
            /* A constructor receives the text as written; the word is bound
               in the reader's spelling of it. */
            const char *name = parser_canonicalize_namespace_token(arena, word);
            if (!name) { PyErr_NoMemory(); ok = false; break; }
            Atom *atom = he_export_atom(rt, arena, word, PyTuple_GetItem(pair, 1),
                                        token, error_out);
            if (!atom) {
                ok = false;
                break;
            }
            if (count == capacity) {
                capacity = capacity ? capacity * 2u : 8u;
                CettaForeignHEExport *grown = realloc(exports, capacity * sizeof(*exports));
                if (!grown) { PyErr_NoMemory(); ok = false; break; }
                exports = grown;
            }
            size_t size = strlen(name) + 1u;
            exports[count].name = cetta_malloc(size);
            if (!exports[count].name) { PyErr_NoMemory(); ok = false; break; }
            memcpy(exports[count].name, name, size);
            exports[count++].atom = atom;
        }
        Py_XDECREF(items);
        Py_XDECREF(mapping);
    }
    Py_DECREF(names);
    if (!ok) {
        if (error_out && !*error_out)
            *error_out = python_error_atom(rt, arena, "python register function failed");
        PyErr_Clear();
        cetta_foreign_he_exports_free(exports, count);
        return false;
    }
    *exports_out = exports;
    *count_out = count;
    return true;
}

static CettaForeignValue *foreign_python_record(const Atom *atom) {
    if (!atom || atom->kind != ATOM_GROUNDED || atom->ground.gkind != GV_FOREIGN ||
        !atom->ground.ptr) return NULL;
    const CettaForeignHold *hold = atom->ground.ptr;
    return hold->retain == foreign_record_retain ? atom->ground.ptr : NULL;
}

bool cetta_foreign_is_callable_atom(Atom *atom) {
    CettaForeignValue *value = foreign_python_record(atom);
    return (atom && atom->kind == ATOM_GROUNDED && cetta_foreign_provider_callable(atom)) ||
        (value && value->callable);
}

bool cetta_foreign_call(CettaForeignRuntime *rt,
                        Space *space,
                        Arena *a,
                        Atom *callable,
                        Atom **args,
                        uint32_t nargs,
                        ResultSet *rs,
                        Atom **error_out) {
    if (!foreign_python_record(callable)) {
        if (error_out) *error_out = foreign_error_atom(a, "not a foreign callable");
        return false;
    }
    CettaForeignValue *value = (CettaForeignValue *)callable->ground.ptr;
    if (!value->callable || value->backend != CETTA_FOREIGN_BACKEND_PYTHON) {
        if (error_out) *error_out = foreign_error_atom(a, "unsupported foreign callable backend");
        return false;
    }
    __attribute__((cleanup(python_execution_guard_leave)))
    PythonExecutionGuard python = {0};
    if (!python_execution_guard_enter(&python, a, error_out))
        return false;
    if (!value->object_mode && !ensure_python_bridge(a, error_out))
        return false;
    return python_call_object(rt, space, a, value->obj, value->unwrap, value->object_mode,
                              args, nargs, rs, error_out);
}

static Atom *result_set_collapse_for_native(Arena *a, ResultSet *rs) {
    if (rs->len == 1) return rs->items[0];
    return atom_expr(a, rs->items, rs->len);
}

static void foreign_result_set_append(ResultSet *dst, const ResultSet *src) {
    if (!dst || !src)
        return;
    for (CettaCount i = 0; i < src->len; i++)
        result_set_add(dst, src->items[i]);
}

/* A failed foreign operation: PeTTa raises its error, which ends the call;
 * HE and Prime answer with it. */
static void foreign_fail(ResultSet *results, CettaCallOutcome *end,
                         Atom *error) {
    if (foreign_language_is_petta())
        *end = cetta_call_raised(error);
    else
        result_set_add(results, error);
}

static void foreign_result_set_add_failure(ResultSet *results,
                                           CettaCallOutcome *end, Arena *a,
                                           Atom *error,
                                           const char *fallback) {
    foreign_fail(results, end,
                 error ? error : python_error_atom(NULL, a, fallback));
}

bool cetta_foreign_dispatch_native_results(CettaForeignRuntime *rt,
                                           Space *space,
                                           Arena *a,
                                           Atom *head,
                                           Atom **args,
                                           uint32_t nargs,
                                           ResultSet *results,
                                           CettaCallOutcome *end) {
    if (!head || head->kind != ATOM_SYMBOL || !results || !end)
        return false;
    *end = cetta_call_failure();
    const char *head_name = atom_name_cstr(head);
    if (!head_name)
        return false;
    bool is_py_atom = strcmp(head_name, "py-atom") == 0;
    bool is_py_dot = strcmp(head_name, "py-dot") == 0;
    bool is_py_call = strcmp(head_name, "py-call") == 0;
    if (!is_py_atom && !is_py_dot && !is_py_call)
        return false;

    Atom *bridge_error = NULL;
    __attribute__((cleanup(python_execution_guard_leave)))
    PythonExecutionGuard python = {0};
    if (!python_execution_guard_enter(&python, a, &bridge_error)) {
        foreign_result_set_add_failure(results, end, a, bridge_error,
                                       "python provider entry failed");
        return true;
    }
    if (!ensure_python_bridge(a, &bridge_error)) {
        foreign_result_set_add_failure(results, end, a, bridge_error,
                                       "python bridge initialization failed");
        return true;
    }

    if (is_py_atom) {
        if (nargs < 1 || nargs > 3) {
            foreign_fail(
                results, end,
                atom_error(a, atom_expr(a, (Atom *[]){ head }, 1),
                           atom_symbol(a, "IncorrectNumberOfArguments")));
            return true;
        }
        bool unwrap = true;
        parse_optional_unwrap(args, nargs, 1, &unwrap);
        Atom *path_atom = args[0];
        Atom *error = NULL;
        PyObject *obj = python_resolve_path(rt, path_atom, NULL, a, &error);
        if (!obj) {
            foreign_result_set_add_failure(results, end, a, error,
                                           "py-atom failed");
            return true;
        }
        if (PyCallable_Check(obj)) {
            result_set_add(
                results,
                python_foreign_atom(rt, a, obj, true, unwrap));
        } else {
            ResultSet produced;
            result_set_init(&produced);
            if (python_emit_single(rt, a, obj, &produced, &error)) {
                foreign_result_set_append(results, &produced);
            } else {
                foreign_result_set_add_failure(results, end, a, error,
                                               "py-atom conversion failed");
            }
            result_set_free(&produced);
        }
        Py_DECREF(obj);
        return true;
    }

    if (is_py_dot) {
        if (nargs < 2 || nargs > 4) {
            foreign_fail(
                results, end,
                atom_error(a, atom_expr(a, (Atom *[]){ head }, 1),
                           atom_symbol(a, "IncorrectNumberOfArguments")));
            return true;
        }
        bool unwrap = true;
        parse_optional_unwrap(args, nargs, 2, &unwrap);

        PyObject *base = NULL;
        Atom *error = NULL;
        if (args[0]->kind == ATOM_GROUNDED && args[0]->ground.gkind == GV_FOREIGN) {
            CettaForeignValue *value = foreign_python_record(args[0]);
            if (value && value->backend == CETTA_FOREIGN_BACKEND_PYTHON) {
                base = value->obj;
                Py_INCREF(base);
            }
        } else {
            base = python_resolve_path(rt, args[0], NULL, a, &error);
        }
        if (!base) {
            foreign_result_set_add_failure(
                results, end, a, error, "py-dot base resolution failed");
            return true;
        }

        PyObject *obj = python_resolve_path(rt, args[1], base, a, &error);
        Py_DECREF(base);
        if (!obj) {
            foreign_result_set_add_failure(
                results, end, a, error, "py-dot attribute resolution failed");
            return true;
        }

        if (PyCallable_Check(obj)) {
            result_set_add(
                results,
                python_foreign_atom(rt, a, obj, true, unwrap));
        } else {
            ResultSet produced;
            result_set_init(&produced);
            if (python_emit_single(rt, a, obj, &produced, &error)) {
                foreign_result_set_append(results, &produced);
            } else {
                foreign_result_set_add_failure(results, end, a, error,
                                               "py-dot conversion failed");
            }
            result_set_free(&produced);
        }
        Py_DECREF(obj);
        return true;
    }

    if (is_py_call) {
        if (nargs != 1) {
            foreign_fail(
                results, end,
                atom_error(a, atom_expr(a, (Atom *[]){ head }, 1),
                           atom_symbol(a, "IncorrectNumberOfArguments")));
            return true;
        }
        /* PeTTa's py-call takes a call spec, `(path args...)`; any other
         * value, the empty expression included, matches none of its
         * clauses, so the call has no answer. */
        if (foreign_language_is_petta() &&
            (args[0]->kind != ATOM_EXPR || args[0]->expr.len == 0u))
            return true;
        /* `(py-call path)` denotes the Python callable itself.  Ordinary
         * MeTTa application may then supply its arguments, as in
         * `((py-call time.sleep) 1.0)`.  Keep lookup distinct from the
         * immediate invocation form `(py-call (path args...))`. */
        if (args[0]->kind != ATOM_EXPR) {
            Atom *error = NULL;
            PyObject *obj = python_resolve_path(rt, args[0], NULL, a, &error);
            if (!obj) {
                foreign_result_set_add_failure(
                    results, end, a, error, "py-call path resolution failed");
                return true;
            }
            if (PyCallable_Check(obj)) {
                result_set_add(
                    results,
                    python_foreign_atom(rt, a, obj, true, true));
            } else {
                ResultSet produced;
                result_set_init(&produced);
                if (python_emit_single(
                        rt, a, obj, &produced, &error)) {
                    foreign_result_set_append(results, &produced);
                } else {
                    foreign_result_set_add_failure(
                        results, end, a, error,
                        "py-call path conversion failed");
                }
                result_set_free(&produced);
            }
            Py_DECREF(obj);
            return true;
        }
        if (args[0]->expr.len < 1) {
            foreign_fail(
                results, end,
                atom_error(a, atom_expr(a, (Atom *[]){ head }, 1),
                           atom_symbol(a, "IncorrectNumberOfArguments")));
            return true;
        }
        Atom *call_expr = args[0];
        Atom *call_head = call_expr->expr.elems[0];
        Atom **call_args = call_expr->expr.elems + 1;
        if (!cetta_expr_len_fits_u32(call_expr->expr.len - 1)) {
            foreign_fail(
                results, end,
                atom_error(a, call_expr, atom_symbol(a, "ArityTooLarge")));
            return true;
        }
        uint32_t call_nargs = (uint32_t)(call_expr->expr.len - 1);

        const char *call_head_name =
            call_head->kind == ATOM_SYMBOL
                ? atom_name_cstr(call_head) : NULL;
        if (eval_current_language_id &&
            eval_current_language_id() == CETTA_LANGUAGE_PETTA &&
            call_head_name && call_head_name[0] == '.') {
            if (call_head_name[1] == '\0' || call_nargs < 1u) {
                foreign_fail(
                    results, end,
                    atom_error(
                        a, call_expr,
                        atom_symbol(a, "IncorrectNumberOfArguments")));
                return true;
            }
            PyObject *base =
                python_from_atom(a, call_args[0], true);
            if (!base) {
                foreign_fail(
                    results, end,
                    python_error_atom(
                        rt, a, "py-call method receiver conversion failed"));
                return true;
            }
            PyObject *method = PyObject_GetAttrString(
                base, call_head_name + 1u);
            Py_DECREF(base);
            if (!method) {
                foreign_fail(
                    results, end,
                    python_error_atom(
                        rt, a, "py-call method resolution failed"));
                return true;
            }
            if (!PyCallable_Check(method)) {
                Py_DECREF(method);
                foreign_fail(
                    results, end,
                    foreign_error_atom(
                        a, "py-call method is not callable"));
                return true;
            }
            ResultSet method_results;
            result_set_init(&method_results);
            Atom *method_error = NULL;
            bool called = python_call_object(
                rt, space, a, method, true, false,
                call_args + 1u, call_nargs - 1u,
                &method_results, &method_error);
            Py_DECREF(method);
            if (!called) {
                result_set_free(&method_results);
                foreign_result_set_add_failure(
                    results, end, a, method_error, "py-call method failed");
                return true;
            }
            foreign_result_set_append(results, &method_results);
            result_set_free(&method_results);
            return true;
        }

        Atom *callable_atom = NULL;
        Atom *error = NULL;
        if (call_head->kind == ATOM_GROUNDED && call_head->ground.gkind == GV_FOREIGN) {
            callable_atom = call_head;
        } else {
            PyObject *obj = python_resolve_path(rt, call_head, NULL, a, &error);
            if (!obj) {
                foreign_result_set_add_failure(
                    results, end, a, error, "py-call head resolution failed");
                return true;
            }
            if (PyCallable_Check(obj)) {
                callable_atom = python_foreign_atom(rt, a, obj, true, true);
            } else {
                ResultSet produced;
                result_set_init(&produced);
                if (python_emit_single(rt, a, obj, &produced, &error)) {
                    foreign_result_set_append(results, &produced);
                } else {
                    foreign_result_set_add_failure(
                        results, end, a, error, "py-call value conversion failed");
                }
                result_set_free(&produced);
            }
            Py_DECREF(obj);
        }
        if (!callable_atom)
            return true;

        ResultSet produced;
        result_set_init(&produced);
        if (!cetta_foreign_call(rt, space, a, callable_atom, call_args,
                                call_nargs, &produced, &error)) {
            result_set_free(&produced);
            foreign_result_set_add_failure(results, end, a, error,
                                           "py-call failed");
            return true;
        }
        foreign_result_set_append(results, &produced);
        result_set_free(&produced);
        return true;
    }

    return false;
}

#include "python_streams.inc"
#include "python_context.inc"
#include "python_objects.inc"
#include "python_provider.inc"

bool cetta_foreign_call_native(CettaForeignRuntime *rt,
                               Space *space,
                               Arena *a,
                               Atom *head,
                               Atom **args,
                               uint32_t nargs,
                               CettaCallOutcome *out) {
    if (head && head->kind == ATOM_SYMBOL && python_object_head_at(rt, space, atom_name_cstr(head)))
        return python_objects_call(rt, space, a, head, args, nargs, out);
    ResultSet results;
    result_set_init(&results);
    CettaCallOutcome end;
    if (!out ||
        !cetta_foreign_dispatch_native_results(
            rt, space, a, head, args, nargs, &results, &end)) {
        result_set_free(&results);
        return false;
    }
    *out = end.kind != CETTA_CALL_FAILURE ? end
        : results.len == 0u ? cetta_call_failure()
        : cetta_call_value(result_set_collapse_for_native(a, &results));
    result_set_free(&results);
    /* Dispatch entered already. Zero answers are failure, not refusal;
     * the spelling of an ordinary value supplies no control authority. */
    return true;
}

/* The Python exception an uncaught (Error (python_error Type Value) _)
 * carries, NULL for any other error. */
static PyObject *python_error_exception(Atom *error) {
    if (!error || !atom_is_error(error) || error->kind != ATOM_EXPR ||
        error->expr.len < 2u)
        return NULL;
    Atom *formal = error->expr.elems[1];
    if (!formal || formal->kind != ATOM_EXPR || formal->expr.len != 3u)
        return NULL;
    Atom *head = formal->expr.elems[0];
    const char *name = head && head->kind == ATOM_SYMBOL
        ? atom_name_cstr(head) : NULL;
    Atom *object = formal->expr.elems[2];
    if (!name || strcmp(name, "python_error") != 0 || !object ||
        object->kind != ATOM_GROUNDED ||
        object->ground.gkind != GV_FOREIGN)
        return NULL;
    CettaForeignValue *value = (CettaForeignValue *)object->ground.ptr;
    if (!value || value->backend != CETTA_FOREIGN_BACKEND_PYTHON ||
        !value->obj)
        return NULL;
    return value->obj;
}

char *cetta_foreign_python_error_report(Atom *error) {
    PyObject *exception = python_error_exception(error);
    if (!exception || !Py_IsInitialized() || !g_bridge_module)
        return NULL;
    Arena scratch;
    arena_init(&scratch);
    char *report = NULL;
    {
        __attribute__((cleanup(python_execution_guard_leave)))
        PythonExecutionGuard python = {0};
        Atom *ignored = NULL;
        if (python_execution_guard_enter(&python, &scratch, &ignored) &&
            PyExceptionInstance_Check(exception)) {
            PyObject *text = PyObject_CallMethod(
                g_bridge_module, "_cetta_error_report", "O", exception);
            const char *utf8 = text ? PyUnicode_AsUTF8(text) : NULL;
            if (utf8)
                report = strdup(utf8);
            Py_XDECREF(text);
            PyErr_Clear();
        }
    }
    arena_free(&scratch);
    return report;
}

/* A borrowed native exception is projected without invoking Python formatting
 * methods. This function neither initializes Python nor drains finalizers. */
bool cetta_foreign_exception_detail(Atom *atom, char *out, size_t capacity,
                                    bool *truncated) {
    if (truncated) *truncated = false;
    if (!out || !capacity) return false;
    memset(out, 0, capacity);
    if (!atom || atom->kind != ATOM_GROUNDED || atom->ground.gkind != GV_FOREIGN ||
        !atom->ground.ptr || !Py_IsInitialized()) return false;
    const CettaForeignHold *hold = atom->ground.ptr;
    if (hold->retain != foreign_record_retain) return false;
    CettaForeignValue *value = atom->ground.ptr;
    if (value->backend != CETTA_FOREIGN_BACKEND_PYTHON || !value->obj) return false;
    PyGILState_STATE state = PyGILState_Ensure();
    PyObject *saved_type = NULL, *saved_value = NULL, *saved_trace = NULL;
    PyErr_Fetch(&saved_type, &saved_value, &saved_trace);
    bool ok = false;
    PyObject *args = NULL;
    if (PyExceptionInstance_Check(value->obj)) {
#if PY_VERSION_HEX >= 0x030c0000
        args = PyException_GetArgs(value->obj);
#else
        /* Older CPython has no public args getter. Keep the total fallback;
         * do not invoke an arbitrary __getattribute__ implementation. */
        args = NULL;
#endif
    }
    if (args && PyTuple_CheckExact(args) && PyTuple_GET_SIZE(args) == 1) {
        PyObject *text = PyTuple_GET_ITEM(args, 0);
        if (PyUnicode_CheckExact(text)) {
            Py_ssize_t length = PyUnicode_GET_LENGTH(text), i = 0;
            size_t used = 0u;
            int kind = PyUnicode_KIND(text);
            const void *data = PyUnicode_DATA(text);
            while (i < length) {
                Py_UCS4 ch = PyUnicode_READ(kind, data, i);
                if (ch < 0x20u || ch == 0x7fu || ch == 0x2028u || ch == 0x2029u) ch = ' ';
                if (ch >= 0xd800u && ch <= 0xdfffu) ch = 0xfffdu;
                size_t width = ch < 0x80u ? 1u : ch < 0x800u ? 2u : ch < 0x10000u ? 3u : 4u;
                if (width >= capacity - used) break;
                if (width == 1u) out[used++] = (char)ch;
                else {
                    if (width == 2u) out[used++] = (char)(0xc0u | (ch >> 6));
                    else if (width == 3u) {
                        out[used++] = (char)(0xe0u | (ch >> 12));
                        out[used++] = (char)(0x80u | ((ch >> 6) & 0x3fu));
                    } else {
                        out[used++] = (char)(0xf0u | (ch >> 18));
                        out[used++] = (char)(0x80u | ((ch >> 12) & 0x3fu));
                        out[used++] = (char)(0x80u | ((ch >> 6) & 0x3fu));
                    }
                    out[used++] = (char)(0x80u | (ch & 0x3fu));
                }
                i++;
            }
            out[used] = '\0';
            if (truncated) *truncated = i < length;
            ok = true;
        }
    }
    Py_XDECREF(args);
    PyErr_Clear();
    PyErr_Restore(saved_type, saved_value, saved_trace);
    PyGILState_Release(state);
    return ok;
}
