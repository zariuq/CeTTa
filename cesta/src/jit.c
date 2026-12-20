#define _POSIX_C_SOURCE 200809L
#include "jit.h"
#include "jit_params.h"
#include "checked.h"
#include "digest.h"
#include "native.h"
#include "pp.h"
#include "sema.h"

#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>

CeText ce_builtin_CPPGNUGrammar(void);

enum { CE_JIT_PURE = 0, CE_JIT_BORROW_WRITE = 1, CE_JIT_HOST = 2 };
enum { CE_JIT_TARGET_PORTABLE = 0, CE_JIT_TARGET_MIR = 1, CE_JIT_TARGET_LLVM_ORC = 2 };

/* Finalize an already-preprocessed (markers=false) translation unit into a
   strictly directive-free closed C11 snapshot. Only compiler diagnostic pragmas
   from system headers (#pragma GCC/clang diagnostic ...) are cleared (keeping
   line numbers); any other '#' directive causes a fail-closed refusal. */
static bool finalize_closed_tu(CeArena *arena, CeText raw, CeText *out, CeError *error) {
    unsigned char *buf = ce_alloc(arena,raw.len + 2);
    size_t out_len = 0, i = 0;
    while (i < raw.len) {
        size_t line_start = i;
        while (i < raw.len && raw.data[i] != '\n') ++i;
        size_t line_end = i;
        bool has_nl = i < raw.len && raw.data[i] == '\n';
        if (has_nl) ++i;
        size_t p = line_start;
        while (p < line_end && (raw.data[p] == ' ' || raw.data[p] == '\t' || raw.data[p] == '\r')) ++p;
        if (p < line_end && raw.data[p] == '#') {
            const char *s = (const char *)(raw.data + p);
            size_t rem = line_end - p;
            bool diag_pragma =
                (rem >= 22 && !memcmp(s,"#pragma GCC diagnostic",22)) ||
                (rem >= 24 && !memcmp(s,"#pragma clang diagnostic",24));
            if (!diag_pragma) {
                size_t show = rem < 48 ? rem : 48;
                return ce_error(error,0,"jit-check closed translation unit contains remaining directive '%.*s'",
                                (int)show,s);
            }
            if (has_nl) buf[out_len++] = '\n';
            continue;
        }
        if (line_end > line_start) {
            memcpy(buf + out_len,raw.data + line_start,line_end - line_start);
            out_len += line_end - line_start;
        }
        if (has_nl) buf[out_len++] = '\n';
    }
    buf[out_len] = '\0';
    *out = (CeText){buf,out_len};
    return true;
}

static unsigned long long count_nonempty_lines(CeText text) {
    unsigned long long count = 0;
    bool nonempty = false;
    for (size_t i = 0; i < text.len; ++i) {
        unsigned char c = text.data[i];
        if (c == '\n') { if (nonempty) ++count; nonempty = false; }
        else if (c != ' ' && c != '\t' && c != '\r') nonempty = true;
    }
    if (nonempty) ++count;
    return count;
}

static bool head(const CeAtom *a, const char *word) {
    return a && a->kind == CE_ATOM_LIST && a->len &&
        a->items[0]->kind == CE_ATOM_SYMBOL && ce_is(a->items[0]->text,word);
}
static bool symbol(const CeAtom *a, const char *word) {
    return a && a->kind == CE_ATOM_SYMBOL && ce_is(a->text,word);
}
static const CeAtom *field(const CeAtom *list, const char *name) {
    for (size_t i = 1; list && list->kind == CE_ATOM_LIST && i < list->len; ++i)
        if (head(list->items[i],name)) return list->items[i];
    return NULL;
}
static bool parse_u64(const CeAtom *a, unsigned long long *out) {
    if (!a || a->kind != CE_ATOM_SYMBOL || !a->text.len) return false;
    unsigned long long v = 0;
    for (size_t i = 0; i < a->text.len; ++i) {
        unsigned c = a->text.data[i];
        if (c < '0' || c > '9') return false;
        v = v * 10 + (c - '0');
    }
    *out = v;
    return true;
}
static void sha256_text(CeText text, char hex[65]) {
    CeDigest d; ce_digest_init(&d);
    ce_digest_update(&d,text.data,text.len);
    ce_digest_finish(&d,hex);
}
static bool write_all(const char *path, const void *data, size_t len, CeError *error) {
    FILE *f = path ? fopen(path,"wb") : stdout;
    if (!f) return ce_error(error,0,"cannot open %s: %s",path ? path : "stdout",strerror(errno));
    bool ok = len == 0 || fwrite(data,1,len,f) == len;
    if (path && fclose(f)) ok = false;
    if (!ok) return ce_error(error,0,"cannot write %s",path ? path : "stdout");
    return true;
}
static int effect_rank(const CeAtom *sym) {
    if (symbol(sym,"pure")) return CE_JIT_PURE;
    if (symbol(sym,"borrow-write")) return CE_JIT_BORROW_WRITE;
    if (symbol(sym,"host-effect")) return CE_JIT_HOST;
    return -1;
}
static bool foreign_allowed(CeText name, const char **allow, size_t nallow) {
    for (size_t i = 0; i < nallow; ++i)
        if (ce_is(name,allow[i])) return true;
    return false;
}

/* ---- Typed (static-params ...) specialization & --instantiable ------------ */

static bool is_ident_start(unsigned char c) {
    return c == '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z');
}
static bool is_ident_cont(unsigned char c) {
    return is_ident_start(c) || (c >= '0' && c <= '9');
}

/* Refuse reserved slot sentinel prefix and any preprocessor conditional or
   macro definition/undefinition referencing a static-param name (or _LEN/_CAP)
   in raw (native ...) source — even inside inactive #if 0 branches. */
static bool check_raw_native_for_params(const CeAtom *unit, const CeJitParam *params,
                                        size_t nparams, CeError *error) {
    size_t pfx_len = strlen(CE_JIT_SLOT_PREFIX);
    for (size_t it = 1; it < unit->len; ++it) {
        const CeAtom *item = unit->items[it];
        if (!head(item,"native") || item->len < 2 || item->items[1]->kind != CE_ATOM_TEXT) continue;
        CeText txt = item->items[1]->text;
        const unsigned char *s = txt.data;
        size_t n = txt.len;
        for (size_t k = 0; k + pfx_len <= n; ++k) {
            if (!memcmp(s + k,CE_JIT_SLOT_PREFIX,pfx_len))
                return ce_error(error,item->offset,"native source must not contain reserved Cesta slot identifier '%s'",
                                CE_JIT_SLOT_PREFIX);
        }
        bool line_start = true, in_block = false;
        size_t i = 0;
        while (i < n) {
            if (in_block) {
                if (s[i] == '*' && i + 1 < n && s[i + 1] == '/') { in_block = false; i += 2; }
                else ++i;
                continue;
            }
            if (s[i] == '/' && i + 1 < n && s[i + 1] == '*') { in_block = true; i += 2; continue; }
            if (s[i] == '/' && i + 1 < n && s[i + 1] == '/') {
                while (i < n && s[i] != '\n') ++i;
                continue;
            }
            if (s[i] == '\n') { line_start = true; ++i; continue; }
            if (s[i] == ' ' || s[i] == '\t' || s[i] == '\r') { ++i; continue; }
            if (line_start && s[i] == '#') {
                ++i;
                while (i < n && (s[i] == ' ' || s[i] == '\t' || s[i] == '\r')) ++i;
                size_t dstart = i;
                while (i < n && is_ident_cont(s[i])) ++i;
                CeText dir = {(unsigned char *)(s + dstart),i - dstart};
                bool is_cond = ce_is(dir,"if") || ce_is(dir,"ifdef") || ce_is(dir,"ifndef") ||
                               ce_is(dir,"elif") || ce_is(dir,"elifdef") || ce_is(dir,"elifndef");
                bool is_def = ce_is(dir,"define") || ce_is(dir,"undef");
                bool first_tok = true;
                while (i < n) {
                    if (s[i] == '\\' && i + 1 < n && s[i + 1] == '\n') { i += 2; continue; }
                    if (s[i] == '\\' && i + 2 < n && s[i + 1] == '\r' && s[i + 2] == '\n') { i += 3; continue; }
                    if (s[i] == '\n') break;
                    if (s[i] == '/' && i + 1 < n && s[i + 1] == '/') {
                        while (i < n && s[i] != '\n') ++i;
                        break;
                    }
                    if (s[i] == '/' && i + 1 < n && s[i + 1] == '*') {
                        i += 2;
                        while (i + 1 < n && !(s[i] == '*' && s[i + 1] == '/')) ++i;
                        if (i + 1 < n) i += 2;
                        continue;
                    }
                    if (s[i] == '"' || s[i] == '\'') {
                        unsigned char q = s[i++];
                        while (i < n && s[i] != '\n') {
                            if (s[i] == '\\' && i + 1 < n) { i += 2; continue; }
                            if (s[i++] == q) break;
                        }
                        continue;
                    }
                    if (is_ident_start(s[i])) {
                        size_t t0 = i;
                        while (i < n && is_ident_cont(s[i])) ++i;
                        CeText id = {(unsigned char *)(s + t0),i - t0};
                        if ((is_cond || (is_def && first_tok)) &&
                            ce_jit_params_name_matches(params,nparams,id)) {
                            return ce_error(error,item->offset,
                                            "jit-check refuses static-param '%.*s' in preprocessor #%.*s directive",
                                            (int)id.len,id.data,(int)dir.len,dir.data);
                        }
                        first_tok = false;
                        continue;
                    }
                    ++i;
                }
                line_start = false;
                continue;
            }
            if (s[i] == '"' || s[i] == '\'') {
                unsigned char q = s[i++];
                while (i < n && s[i] != '\n') {
                    if (s[i] == '\\' && i + 1 < n) { i += 2; continue; }
                    if (s[i++] == q) break;
                }
            } else {
                ++i;
            }
            line_start = false;
        }
    }
    return true;
}

static bool specialize_native_doc(CeArena *arena, const CeAtom *doc,
                                  const CeJitParam *params, size_t nparams,
                                  bool instantiable, CeText *out_source, CeError *error) {
    CeText decls = {0};
    if (instantiable) {
        if (!ce_jit_params_render_abstract(arena,params,nparams,&decls,error)) return false;
    } else {
        if (!ce_jit_params_render_concrete(arena,params,nparams,&decls,error)) return false;
    }
    static const char std_hdrs[] = "#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n";
    size_t hlen = sizeof(std_hdrs) - 1;
    unsigned char *pbuf = ce_alloc(arena,hlen + decls.len + 1);
    memcpy(pbuf,std_hdrs,hlen);
    if (decls.len) memcpy(pbuf + hlen,decls.data,decls.len);
    pbuf[hlen + decls.len] = '\0';

    const CeAtom *unit = doc->items[3];
    CeAtom *prologue_item = ce_atom_new(arena,CE_ATOM_LIST,(CeText){0},2);
    prologue_item->items[0] = ce_atom_new(arena,CE_ATOM_SYMBOL,ce_cstr(arena,"native"),0);
    prologue_item->items[1] = ce_atom_new(arena,CE_ATOM_TEXT,(CeText){pbuf,hlen + decls.len},0);

    /* Rewrite (unit ...) dropping (static-params ...) and prepending prologue before first code item. */
    CeAtom *new_unit = ce_atom_new(arena,CE_ATOM_LIST,(CeText){0},unit->len);
    size_t u = 0;
    new_unit->items[u++] = unit->items[0];
    bool inserted = false;
    for (size_t i = 1; i < unit->len; ++i) {
        if (head(unit->items[i],"static-params")) continue;
        if (!inserted && !head(unit->items[i],"ownership")) {
            new_unit->items[u++] = prologue_item;
            inserted = true;
        }
        new_unit->items[u++] = unit->items[i];
    }
    if (!inserted) new_unit->items[u++] = prologue_item;
    new_unit->len = u;

    CeAtom *new_doc = ce_atom_new(arena,CE_ATOM_LIST,(CeText){0},doc->len);
    for (size_t i = 0; i < doc->len; ++i) new_doc->items[i] = i == 3 ? new_unit : doc->items[i];

    char *dbuf = NULL; size_t dlen = 0;
    FILE *df = open_memstream(&dbuf,&dlen);
    if (!df) return ce_error(error,0,"cannot allocate specialized native document");
    ce_atom_write(new_doc,df);
    fputc('\n',df);
    bool ok = !ferror(df);
    if (fclose(df)) ok = false;
    if (ok) *out_source = ce_text(arena,dbuf,dlen);
    else ce_error(error,0,"cannot finish specialized native document");
    free(dbuf);
    return ok;
}

int ce_jit_command(int argc, char **argv) {
    const char *usage =
        "usage: cesta jit-check [--cc COMPILER] [--mode pure|borrow-write|host] [--target portable|mir|llvm-orc]\n"
        "                       [--no-globals] [--max-pp-lines N] [--max-header-inlines N]\n"
        "                       [--allow-foreign NAME]... [--instantiable | --param NAME=VALUE...]\n"
        "                       [--emit-c OUTPUT.c] [--plan OUTPUT.plan] [-o MANIFEST] INPUT.cesta [-- NATIVE-FLAGS]\n";
    const char *compiler = getenv("CESTA_CC");
    if (!compiler || !*compiler) compiler = "cc";
    const char *path = NULL, *manifest_path = NULL, *emit_c_path = NULL, *plan_path = NULL;
    int mode = CE_JIT_BORROW_WRITE;
    int target = CE_JIT_TARGET_PORTABLE;
    bool no_globals = false, restrict_foreign = false, instantiable = false;
    bool has_max_pp_lines = false, has_max_header_inlines = false;
    unsigned long long max_pp_lines = 0, max_header_inlines = 0;
    CeArena arena = {0}; CeGrammar grammar = {0}; CeError error = {{0},0};
    CeText source = {0}; CeNativeOutput expanded = {0};
    const char **allow_foreign = ce_alloc(&arena,((size_t)argc + 1) * sizeof(*allow_foreign));
    size_t nallow_foreign = 0;
    CeJitParamKV *cli_params = ce_alloc(&arena,((size_t)argc + 1) * sizeof(*cli_params));
    size_t ncli_params = 0;
    CeJitParam *static_params = NULL;
    size_t nstatic_params = 0;
    char **flags = ce_alloc(&arena,((size_t)argc + 6) * sizeof(*flags));
    size_t nflags = 1;
    char *plan_text = NULL, *manifest_text = NULL;
    size_t plan_length = 0, manifest_length = 0;
    FILE *plan = NULL;
    int result = 1;

    for (int i = 2; i < argc; ++i) {
        if (!strcmp(argv[i],"--")) {
            while (++i < argc) flags[nflags++] = argv[i];
            break;
        }
        if (!strcmp(argv[i],"--cc")) {
            if (++i == argc) { ce_error(&error,0,"--cc requires a compiler"); goto done; }
            compiler = argv[i];
        } else if (!strcmp(argv[i],"--mode")) {
            if (++i == argc) { ce_error(&error,0,"--mode requires pure, borrow-write or host"); goto done; }
            if (!strcmp(argv[i],"pure")) mode = CE_JIT_PURE;
            else if (!strcmp(argv[i],"borrow-write")) mode = CE_JIT_BORROW_WRITE;
            else if (!strcmp(argv[i],"host")) mode = CE_JIT_HOST;
            else { ce_error(&error,0,"unknown --mode '%s' (expected pure, borrow-write or host)",argv[i]); goto done; }
        } else if (!strcmp(argv[i],"--target")) {
            if (++i == argc) { ce_error(&error,0,"--target requires portable, mir or llvm-orc"); goto done; }
            if (!strcmp(argv[i],"portable")) target = CE_JIT_TARGET_PORTABLE;
            else if (!strcmp(argv[i],"mir")) target = CE_JIT_TARGET_MIR;
            else if (!strcmp(argv[i],"llvm-orc")) target = CE_JIT_TARGET_LLVM_ORC;
            else { ce_error(&error,0,"unknown --target '%s' (expected portable, mir or llvm-orc)",argv[i]); goto done; }
        } else if (!strcmp(argv[i],"--max-pp-lines")) {
            if (++i == argc) { ce_error(&error,0,"--max-pp-lines requires a count"); goto done; }
            char *end = NULL; errno = 0;
            if (!argv[i][0] || argv[i][0] == '-' || argv[i][0] == '+') {
                ce_error(&error,0,"invalid --max-pp-lines value '%s'",argv[i]); goto done;
            }
            max_pp_lines = strtoull(argv[i],&end,10);
            if (errno || !end || *end) { ce_error(&error,0,"invalid --max-pp-lines value '%s'",argv[i]); goto done; }
            has_max_pp_lines = true;
        } else if (!strcmp(argv[i],"--max-header-inlines")) {
            if (++i == argc) { ce_error(&error,0,"--max-header-inlines requires a count"); goto done; }
            char *end = NULL; errno = 0;
            if (!argv[i][0] || argv[i][0] == '-' || argv[i][0] == '+') {
                ce_error(&error,0,"invalid --max-header-inlines value '%s'",argv[i]); goto done;
            }
            max_header_inlines = strtoull(argv[i],&end,10);
            if (errno || !end || *end) { ce_error(&error,0,"invalid --max-header-inlines value '%s'",argv[i]); goto done; }
            has_max_header_inlines = true;
        } else if (!strcmp(argv[i],"--no-globals")) {
            no_globals = true;
        } else if (!strcmp(argv[i],"--allow-foreign")) {
            if (++i == argc) { ce_error(&error,0,"--allow-foreign requires a symbol name or 'none'"); goto done; }
            restrict_foreign = true;
            if (strcmp(argv[i],"none")) allow_foreign[nallow_foreign++] = argv[i];
        } else if (!strcmp(argv[i],"--instantiable")) {
            instantiable = true;
        } else if (!strcmp(argv[i],"--param")) {
            if (++i == argc) { ce_error(&error,0,"--param requires NAME=VALUE"); goto done; }
            const char *eq = strchr(argv[i],'=');
            if (!eq || eq == argv[i]) {
                ce_error(&error,0,"invalid --param '%s' (expected NAME=VALUE)",argv[i]); goto done;
            }
            size_t nlen = (size_t)(eq - argv[i]);
            char *pname = ce_alloc(&arena,nlen + 1);
            memcpy(pname,argv[i],nlen); pname[nlen] = '\0';
            cli_params[ncli_params++] = (CeJitParamKV){.name=pname,.value=eq + 1};
        } else if (!strcmp(argv[i],"--emit-c")) {
            if (++i == argc) { ce_error(&error,0,"--emit-c requires a path"); goto done; }
            emit_c_path = argv[i];
        } else if (!strcmp(argv[i],"--plan")) {
            if (++i == argc) { ce_error(&error,0,"--plan requires a path"); goto done; }
            plan_path = argv[i];
        } else if (!strcmp(argv[i],"-o")) {
            if (++i == argc) { ce_error(&error,0,"-o requires a manifest path"); goto done; }
            manifest_path = argv[i];
        } else if (argv[i][0] == '-') {
            fputs(usage,stderr); result = 2; goto done;
        } else if (path) {
            ce_error(&error,0,"jit-check takes one input file"); goto done;
        } else {
            path = argv[i];
        }
    }
    if (!path) { fputs(usage,stderr); result = 2; goto done; }
    if (instantiable && ncli_params > 0) {
        ce_error(&error,0,"jit-check --instantiable cannot be combined with --param");
        goto done;
    }
    if (!ce_read_file(&arena,path,&source,&error)) goto done;

    CeAtom *doc = NULL;
    if (!ce_atom_read(&arena,source,&doc,&error)) goto done;
    if (ce_wire_envelope(doc) && !ce_wire_unpack(&arena,doc,&doc,&error)) goto done;
    bool is_checked = ce_checked_document(doc);

    if (plan_path && !(plan = open_memstream(&plan_text,&plan_length))) {
        ce_error(&error,0,"cannot allocate JIT proof plan"); goto done;
    }

    expanded.want_jit = true;
    CeText closed_raw = {0};
    CeText closed_c = {0};
    const CeAbi *checked_abi = NULL;
    unsigned long long checked_char_signed = 1;
    if (is_checked) {
        if (instantiable || ncli_params > 0) {
            ce_error(&error,0,"jit-check --instantiable/--param is supported on native-c/1 units with (static-params ...)");
            goto done;
        }
        if (!ce_checked_text(&arena,source,path,false,plan,&expanded,&error)) goto done;
        /* Close checked-c/1's generated C11 through Cesta's preprocessor so
           backends compile a zero-directive closed snapshot without re-preprocessing. */
        char **pp_args = ce_alloc(&arena,(nflags + 6) * sizeof(*pp_args));
        size_t pn = 0;
        pp_args[pn++] = "--cc"; pp_args[pn++] = (char *)compiler;
        bool has_std = false;
        for (size_t i = 1; i < nflags; ++i) {
            has_std |= !strncmp(flags[i],"-std=",5);
            pp_args[pn++] = flags[i];
        }
        if (!has_std) pp_args[pn++] = "-std=c11";
        pp_args[pn++] = (char *)path;
        CePPResult pp = {0};
        if (!ce_pp_run_source(ce_builtin_CPPGNUGrammar(),(int)pn,pp_args,expanded.text,false,&pp,&error)) {
            ce_pp_result_free(&pp);
            goto done;
        }
        checked_abi = pp.predefined.data ? ce_abi_predefined((const char *)pp.predefined.data) : NULL;
        if (!checked_abi) {
            ce_pp_result_free(&pp);
            ce_error(&error,0,"jit-check has no ABI model for the selected compiler target");
            goto done;
        }
        checked_char_signed =
            (pp.predefined.data && strstr((const char *)pp.predefined.data,"#define __CHAR_UNSIGNED__ 1\n")) ? 0 : 1;
        closed_raw = ce_text(&arena,pp.text.data,pp.text.len);
        ce_pp_result_free(&pp);
    } else {
        /* Inspect optional (static-params ...) declaration inside (cesta native-c/1 ... (unit ...)). */
        CeText native_source = source;
        if (head(doc,"cesta") && doc->len >= 4 && head(doc->items[3],"unit")) {
            const CeAtom *unit = doc->items[3];
            const CeAtom *sp_block = NULL;
            for (size_t i = 1; i < unit->len; ++i) {
                if (head(unit->items[i],"static-params")) {
                    if (sp_block) {
                        ce_error(&error,unit->items[i]->offset,"unit declares (static-params ...) more than once");
                        goto done;
                    }
                    sp_block = unit->items[i];
                }
            }
            if (sp_block) {
                if (!ce_jit_params_parse_block(&arena,sp_block,&static_params,&nstatic_params,&error)) goto done;
                if (instantiable && nstatic_params == 0) {
                    ce_error(&error,sp_block->offset,"jit-check --instantiable requires at least one declared static-param");
                    goto done;
                }
                if (!check_raw_native_for_params(unit,static_params,nstatic_params,&error)) goto done;
                if (!instantiable) {
                    if (!ce_jit_params_apply_kv(static_params,nstatic_params,cli_params,ncli_params,&error)) goto done;
                }
                if (!specialize_native_doc(&arena,doc,static_params,nstatic_params,instantiable,&native_source,&error)) goto done;
            } else if (instantiable) {
                ce_error(&error,0,"jit-check --instantiable requires a native-c/1 unit with (static-params ...)");
                goto done;
            } else if (ncli_params > 0) {
                ce_error(&error,0,"jit-check --param '%s' supplied, but unit has no (static-params ...) declaration",
                         cli_params[0].name);
                goto done;
            }
        } else if (instantiable || ncli_params > 0) {
            ce_error(&error,0,"jit-check --instantiable/--param requires a native-c/1 unit with (static-params ...)");
            goto done;
        }
        /* Strict ISO C11 grammar and preprocessor environment for native JIT units. */
        flags[0] = (char *)compiler;
        bool has_std = false;
        for (size_t i = 1; i < nflags; ++i) has_std |= !strncmp(flags[i],"-std=",5);
        if (!has_std) flags[nflags++] = "-std=c11";
        const char *cache = ce_generated_cache(&arena,emit_c_path ? emit_c_path : manifest_path);
        if (!ce_builtin_language(&grammar,false,&error)) goto done;
        if (!ce_native_export(&grammar,&arena,native_source,NULL,path,nflags,flags,cache,plan,&expanded,&error))
            goto done;
        if (!expanded.ownership) {
            ce_error(&error,0,"jit-check requires a checked-c/1 module or a native-c/1 unit with (ownership (check-all) ...)");
            goto done;
        }
        if (nstatic_params > 0) {
            for (size_t k = 0; k < expanded.nmacro_reads; ++k) {
                const CePPMacroRead *mr = &expanded.macro_reads[k];
                if (ce_jit_params_name_matches(static_params,nstatic_params,mr->name)) {
                    ce_error(&error,0,
                             "jit-check refuses static-param '%.*s' read or tested by preprocessor at %s:%u",
                             (int)mr->name.len,mr->name.data,
                             mr->first_file ? mr->first_file : "<input>",mr->first_line);
                    goto done;
                }
            }
        }
        closed_raw = expanded.jit_c;
    }
    if (!finalize_closed_tu(&arena,closed_raw,&closed_c,&error)) goto done;
    if (instantiable) {
        if (!ce_jit_params_strip_abstract_slot(&arena,closed_c,&closed_c,&error)) goto done;
    }

    if (plan) {
        bool good = !ferror(plan);
        if (fclose(plan)) good = false;
        plan = NULL;
        if (!good) { ce_error(&error,0,"cannot finish JIT proof plan"); goto done; }
    }

    if (!expanded.jit_unit.len) {
        ce_error(&error,0,"jit-check produced no verified JIT summary"); goto done;
    }

    CeAtom *summary = NULL;
    if (!ce_atom_read(&arena,expanded.jit_unit,&summary,&error) || !head(summary,"jit-unit")) {
        ce_error(&error,0,"jit-check internal summary is malformed"); goto done;
    }
    const CeAtom *abi_atom = field(summary,"abi");
    const CeAtom *char_atom = field(summary,"char-signed");
    const CeAtom *globals_atom = field(summary,"globals");
    const CeAtom *unchecked_atom = field(summary,"unchecked");
    const CeAtom *pp_lines_atom = field(summary,"pp-lines");
    const CeAtom *header_inlines_atom = field(summary,"header-inlines");
    const CeAtom *atomics_atom = field(summary,"atomics");
    const CeAtom *tls_atom = field(summary,"thread-locals");
    const CeAtom *builtins_atom = field(summary,"builtins");
    const CeAtom *exports_atom = field(summary,"exports");
    const CeAtom *imports_atom = field(summary,"imports");
    unsigned long long nglobals = 0, nunchecked = 0, char_signed = 1;
    unsigned long long pp_lines = 0, header_inlines = 0, natomics = 0, ntls = 0;
    if (!abi_atom || abi_atom->len != 2 || !char_atom || char_atom->len != 2 ||
        !parse_u64(char_atom->items[1],&char_signed) ||
        !globals_atom || globals_atom->len != 2 || !parse_u64(globals_atom->items[1],&nglobals) ||
        !unchecked_atom || unchecked_atom->len != 2 || !parse_u64(unchecked_atom->items[1],&nunchecked) ||
        !pp_lines_atom || pp_lines_atom->len != 2 || !parse_u64(pp_lines_atom->items[1],&pp_lines) ||
        !header_inlines_atom || header_inlines_atom->len != 2 ||
        !parse_u64(header_inlines_atom->items[1],&header_inlines) ||
        !atomics_atom || atomics_atom->len != 3 || !parse_u64(atomics_atom->items[1],&natomics) ||
        !tls_atom || tls_atom->len != 3 || !parse_u64(tls_atom->items[1],&ntls) ||
        !builtins_atom || !exports_atom || !imports_atom) {
        ce_error(&error,0,"jit-check summary is missing required fields"); goto done;
    }

    if (is_checked) {
        pp_lines = count_nonempty_lines(closed_c);
        char_signed = checked_char_signed;
    }

    if (nunchecked != 0) {
        ce_error(&error,0,"jit-check refuses units with unchecked function definitions (%llu unchecked)",nunchecked);
        goto done;
    }
    if (has_max_pp_lines && pp_lines > max_pp_lines) {
        ce_error(&error,0,"jit-check header budget exceeded: %llu preprocessed lines > --max-pp-lines %llu (split a slim JIT header)",
                 pp_lines,max_pp_lines);
        goto done;
    }
    if (has_max_header_inlines && header_inlines > max_header_inlines) {
        ce_error(&error,0,"jit-check header inline budget exceeded: %llu header definitions > --max-header-inlines %llu (slim header or use lazy JIT generation)",
                 header_inlines,max_header_inlines);
        goto done;
    }
    if (target != CE_JIT_TARGET_LLVM_ORC) {
        const char *tname = target == CE_JIT_TARGET_MIR ? "mir" : "portable";
        if (natomics != 0) {
            CeText site = atomics_atom->items[2]->text;
            ce_error(&error,0,"jit-check --target %s refuses C11 atomics (%llu occurrence%s, first at %.*s): move atomics out of the slim JIT header or use --target llvm-orc",
                     tname,natomics,natomics == 1 ? "" : "s",(int)site.len,site.data);
            goto done;
        }
        if (ntls != 0) {
            CeText site = tls_atom->items[2]->text;
            ce_error(&error,0,"jit-check --target %s refuses _Thread_local/__thread (%llu occurrence%s, first at %.*s): move thread-locals out of the slim JIT header or use --target llvm-orc",
                     tname,ntls,ntls == 1 ? "" : "s",(int)site.len,site.data);
            goto done;
        }
        if (builtins_atom->len > 1) {
            CeText b = builtins_atom->items[1]->text;
            ce_error(&error,0,"jit-check --target %s refuses compiler builtin '%.*s': supply a portable C11 fallback/foreign contract or use --target llvm-orc",
                     tname,(int)b.len,b.data);
            goto done;
        }
    }
    if (nglobals != 0 && (no_globals || mode != CE_JIT_HOST)) {
        ce_error(&error,0,"jit-check refuses mutable file-scope globals in %s mode (%llu global%s)",
                 no_globals ? "--no-globals" : mode == CE_JIT_PURE ? "pure" : "borrow-write",
                 nglobals,nglobals == 1 ? "" : "s");
        goto done;
    }
    if (exports_atom->len < 2) {
        ce_error(&error,0,"jit-check requires at least one verified external exported function");
        goto done;
    }

    /* Validate every exported function against the requested JIT mode. */
    for (size_t i = 1; i < exports_atom->len; ++i) {
        const CeAtom *exp = exports_atom->items[i];
        if (!head(exp,"export") || exp->len < 3 || exp->items[1]->kind != CE_ATOM_SYMBOL) {
            ce_error(&error,0,"malformed JIT export entry"); goto done;
        }
        CeText fname = exp->items[1]->text;
        const CeAtom *eff = field(exp,"effect");
        const CeAtom *var = field(exp,"variadic");
        const CeAtom *proto = field(exp,"prototype");
        unsigned long long variadic = 0, prototype = 0;
        if (!eff || eff->len != 2 || !var || var->len != 2 || !parse_u64(var->items[1],&variadic) ||
            !proto || proto->len != 2 || !parse_u64(proto->items[1],&prototype)) {
            ce_error(&error,0,"malformed JIT export metadata for %.*s",(int)fname.len,fname.data); goto done;
        }
        if (!prototype) {
            ce_error(&error,0,"jit-check refuses non-prototyped exported function %.*s",(int)fname.len,fname.data);
            goto done;
        }
        if (variadic) {
            ce_error(&error,0,"jit-check refuses variadic exported function %.*s",(int)fname.len,fname.data);
            goto done;
        }
        int rank = effect_rank(eff->items[1]);
        if (rank < 0 || rank > mode) {
            ce_error(&error,0,"jit-check refuses %.*s: effect '%.*s' exceeds mode '%s'",
                     (int)fname.len,fname.data,(int)eff->items[1]->text.len,eff->items[1]->text.data,
                     mode == CE_JIT_PURE ? "pure" : mode == CE_JIT_BORROW_WRITE ? "borrow-write" : "host");
            goto done;
        }
    }

    /* Validate every external import against the foreign allowlist & mode. */
    for (size_t i = 1; i < imports_atom->len; ++i) {
        const CeAtom *imp = imports_atom->items[i];
        if (!head(imp,"import") || imp->len < 3 || imp->items[1]->kind != CE_ATOM_SYMBOL) {
            ce_error(&error,0,"malformed JIT import entry"); goto done;
        }
        CeText sym = imp->items[1]->text;
        const CeAtom *kind = field(imp,"kind");
        bool is_trap = kind && kind->len == 2 && symbol(kind->items[1],"trap");
        if (is_trap) continue;
        if (restrict_foreign) {
            if (!foreign_allowed(sym,allow_foreign,nallow_foreign)) {
                ce_error(&error,0,"jit-check refuses external symbol '%.*s': not in --allow-foreign allowlist",
                         (int)sym.len,sym.data);
                goto done;
            }
        } else if (mode != CE_JIT_HOST) {
            ce_error(&error,0,"jit-check refuses external symbol '%.*s' in %s mode (use --mode host or --allow-foreign)",
                     (int)sym.len,sym.data,mode == CE_JIT_PURE ? "pure" : "borrow-write");
            goto done;
        }
    }

    /* Check output paths do not overwrite input or dependencies or each other. */
    const char *outputs[] = {manifest_path,emit_c_path,plan_path};
    for (size_t i = 0; i < 3; ++i) if (outputs[i]) {
        if (ce_same_file(outputs[i],path)) {
            ce_error(&error,0,"jit-check output would overwrite the input document"); goto done;
        }
        for (size_t j = 0; j < expanded.ndependencies; ++j)
            if (ce_same_file(outputs[i],(const char *)expanded.dependencies[j].data)) {
                ce_error(&error,0,"jit-check output would overwrite a source dependency"); goto done;
            }
        for (size_t j = i + 1; j < 3; ++j)
            if (outputs[j] && ce_same_file(outputs[i],outputs[j])) {
                ce_error(&error,0,"jit-check outputs must have distinct paths"); goto done;
            }
    }

    /* Build the canonical (cesta jit-manifest/1 ...) artifact over the exact closed TU. */
    char source_sha[65], c_sha[65];
    sha256_text(source,source_sha);
    sha256_text(closed_c,c_sha);
    FILE *mf = open_memstream(&manifest_text,&manifest_length);
    if (!mf) { ce_error(&error,0,"cannot allocate JIT manifest"); goto done; }
    fprintf(mf,"(cesta jit-manifest/1\n"
               "  (closed-tu 1)\n");
    if (instantiable) {
        fprintf(mf,"  (instantiable 1)\n"
                   "  (renderer-version %u)\n",CE_JIT_RENDERER_VERSION);
    }
    fprintf(mf,"  (profile \"%s\")\n"
               "  (mode \"%s\")\n"
               "  (target \"%s\")\n"
               "  (abi ",is_checked ? "checked-c/1" : "native-c/1",
               mode == CE_JIT_PURE ? "pure" : mode == CE_JIT_BORROW_WRITE ? "borrow-write" : "host",
               target == CE_JIT_TARGET_MIR ? "mir" : target == CE_JIT_TARGET_LLVM_ORC ? "llvm-orc" : "portable");
    if (checked_abi) fprintf(mf,"\"%s\"",checked_abi->name);
    else ce_atom_write(abi_atom->items[1],mf);
    fprintf(mf,")\n  (char-signed %llu)\n"
               "  (pp-lines %llu)\n"
               "  (header-inlines %llu)\n"
               "  (source-sha256 \"%s\")\n"
               "  (%s \"%s\")\n"
               "  (globals %llu)\n"
               "  (exports\n",char_signed,pp_lines,header_inlines,source_sha,
               instantiable ? "body-sha256" : "c-sha256",c_sha,nglobals);
    for (size_t i = 1; i < exports_atom->len; ++i) {
        fputs("    ",mf); ce_atom_write(exports_atom->items[i],mf); fputc('\n',mf);
    }
    fputs("  )\n  (imports\n",mf);
    for (size_t i = 1; i < imports_atom->len; ++i) {
        fputs("    ",mf); ce_atom_write(imports_atom->items[i],mf); fputc('\n',mf);
    }
    fputs("  )\n",mf);
    if (nstatic_params > 0) {
        if (instantiable) ce_jit_params_write_schema(mf,static_params,nstatic_params);
        else ce_jit_params_write_values(mf,static_params,nstatic_params);
    }
    fputs(")\n",mf);
    bool good_m = !ferror(mf);
    if (fclose(mf)) good_m = false;
    if (!good_m) { ce_error(&error,0,"cannot finish JIT manifest"); goto done; }

    if (emit_c_path && !write_all(emit_c_path,closed_c.data,closed_c.len,&error)) goto done;
    if (plan_path && !write_all(plan_path,plan_text,plan_length,&error)) goto done;
    if (!write_all(manifest_path,manifest_text,manifest_length,&error)) goto done;
    result = 0;

done:
    if (result && error.message[0]) {
        size_t line = 1, column = 1;
        for (size_t i = 0; i < error.offset && i < source.len; ++i)
            if (source.data[i] == '\n') { ++line; column = 1; } else ++column;
        fprintf(stderr,"%s:%zu:%zu: %s\n",path ? path : "cesta jit-check",line,column,error.message);
    }
    if (plan) fclose(plan);
    free(plan_text);
    free(manifest_text);
    ce_grammar_free(&grammar);
    ce_arena_free(&arena);
    return result;
}
