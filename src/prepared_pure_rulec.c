#define _GNU_SOURCE
#include "prepared_pure_rulec.h"

#include "native_sha256.h"
#include "../native/open_memstream_v1.h"

#include <dlfcn.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    MAX_HEADS = 64,
    MAX_REGISTERS = 64,
    MAX_CHOICES = 64,
    /* A worker runs between interrupt polls. Bound the work including
     * repeated calls, rather than only the size of the shared program. */
    MAX_STEPS = 4096,
};

typedef enum { UNSET, VARIABLE, LITERAL } SlotKind;

typedef struct {
    SlotKind kind;
    uint32_t value;
} Slot;

typedef struct {
    const PpnView *view;
    FILE *paper;
    unsigned work[MAX_HEADS];
    bool active[MAX_HEADS];
    unsigned choices;
} Lowering;

typedef struct {
    const char *name;
    Slot *slots;
    uint32_t arity;
    uint32_t first;
    uint32_t end;
    uint32_t registers;
    int guard;
} Body;

static bool fits(int64_t value) {
    return value >= -CETTA_PREPARED_RULEC_BIAS && value < CETTA_PREPARED_RULEC_BIAS;
}

static Slot operand(const Slot *slots, uint32_t count, PpnOperand op) {
    if (!op.literal)
        return op.reg < count ? slots[op.reg] : (Slot){0};
    if (op.literal_type != PPN_TYPE_INT || !fits(op.value)) return (Slot){0};
    return (Slot){LITERAL, (uint32_t)(op.value + CETTA_PREPARED_RULEC_BIAS)};
}

static void write_slot(FILE *file, Slot slot) {
    if (slot.kind == VARIABLE) fprintf(file, "$v%u", slot.value);
    else fprintf(file, "%u", slot.value);
}

static void write_slots(FILE *file, const Slot *slots, uint32_t count) {
    for (uint32_t i = 0; i < count; ++i) {
        fputc(' ', file);
        write_slot(file, slots[i]);
    }
}

static void write_mode(FILE *file, const char *name, uint32_t arity, bool exported) {
    fprintf(file, "(mode %s (in", name);
    for (uint32_t i = 0; i < arity; ++i) fprintf(file, " $v%u", i);
    fprintf(file, ") (out $result)%s)\n", exported ? " export" : "");
}

static const char *operation(PpnOp op) {
    switch (op) {
    case PPN_ADD: return "integer-add";
    case PPN_SUB: return "integer-sub";
    case PPN_MUL: return "integer-mul";
    default: return NULL;
    }
}

static const char *comparison(PpnOp op) {
    switch (op) {
    case PPN_EQ:
    case PPN_SAME:
    case PPN_SAME_TYPED: return "integer-eq";
    case PPN_LT: return "integer-lt";
    case PPN_LE: return "integer-le";
    case PPN_GT: return "integer-gt";
    case PPN_GE: return "integer-ge";
    default: return NULL;
    }
}

static unsigned lower_head(Lowering *lowering, uint32_t head_id);
static unsigned lower_body(Lowering *lowering, Body source);

/* A terminal choice returns through one case of a private predicate.
 * Both arms receive the live entries. Literal and repeated entries need
 * no additional port. A jump to a later shared continuation stays on
 * the ordinary prepared route. */
static unsigned lower_choice(Lowering *lowering, FILE *body, Body source, uint32_t pc,
                             const PpnCode *code, uint32_t next_value) {
    const char *test = comparison((PpnOp)code->op);
    Slot a = operand(source.slots, source.registers, code->a);
    Slot b = operand(source.slots, source.registers, code->b);
    if (!test || !a.kind || !b.kind || code->target <= pc + 1 ||
        code->target >= source.end || lowering->choices == MAX_CHOICES)
        return 0;
    Slot captures[MAX_REGISTERS];
    Slot left[MAX_REGISTERS], right[MAX_REGISTERS];
    uint32_t count = 0;
    /* A capture coordinate follows the logical producer. Moving a bound
     * value to a different register does not permute the choice's inputs. */
    for (uint32_t i = 0; i < source.registers; ++i) {
        Slot slot = source.slots[i];
        if (slot.kind != VARIABLE) continue;
        uint32_t index = 0;
        while (index < count && captures[index].value < slot.value) ++index;
        if (index < count && captures[index].value == slot.value) continue;
        if (index < count)
            memmove(&captures[index + 1], &captures[index], (count - index) * sizeof(*captures));
        captures[index] = slot;
        ++count;
    }
    for (uint32_t i = 0; i < source.registers; ++i) {
        Slot slot = source.slots[i];
        if (slot.kind == VARIABLE) {
            uint32_t index = 0;
            while (captures[index].value != slot.value) ++index;
            slot.value = index + 1;
        }
        left[i] = right[i] = slot;
    }
    char name[24];
    snprintf(name, sizeof name, "choice%u", lowering->choices++);
    write_mode(lowering->paper, name, count + 1, false);
    unsigned yes = lower_body(lowering, (Body){
        name, left, count + 1, pc + 1, code->target, source.registers, 1
    });
    if (!yes) return 0;
    unsigned no = lower_body(lowering, (Body){
        name, right, count + 1, code->target, source.end, source.registers, 0
    });
    if (!no) return 0;

    fprintf(body, "  (%s ", test);
    write_slot(body, a);
    fputc(' ', body);
    write_slot(body, b);
    fprintf(body, " $v%u)\n  (%s $v%u", next_value, name, next_value);
    write_slots(body, captures, count);
    fprintf(body, " $v%u)\n", next_value + 1);
    return yes > no ? yes : no;
}

static unsigned lower_body(Lowering *lowering, Body source) {
    const PpnView *view = lowering->view;
    if (source.first >= source.end || source.end > view->code_len ||
        source.registers > MAX_REGISTERS)
        return 0;
    Slot *slots = source.slots;
    uint32_t register_count = source.registers;
    char *text = NULL;
    size_t size = 0;
    FILE *body = cetta_open_memstream_v1(&text, &size, NULL);
    if (!body) return 0;
    unsigned work = 0;
    uint32_t next_value = source.arity;
    Slot result = {0};
    if (source.guard >= 0)
        fprintf(body, "(infer %s-case-%d\n", source.name, source.guard);
    else
        fprintf(body, "(infer %s-body\n", source.name);
    for (uint32_t pc = source.first; pc < source.end && work < MAX_STEPS; ++pc) {
        const PpnCode *code = &view->code[pc];
        Slot value = {0};
        ++work;
        switch ((PpnKind)code->kind) {
        case PPN_MOVE:
        case PPN_RETURN:
            value = operand(slots, register_count, code->a);
            break;
        case PPN_BINARY: {
            const char *op = operation((PpnOp)code->op);
            Slot args[] = {operand(slots, register_count, code->a),
                           operand(slots, register_count, code->b)};
            if (!op || !args[0].kind || !args[1].kind) break;
            fprintf(body, "  (%s", op);
            write_slots(body, args, 2);
            fprintf(body, " $v%u)\n", next_value);
            value = (Slot){VARIABLE, next_value++};
            break;
        }
        case PPN_CALL:
        case PPN_TAIL_CALL: {
            if (code->callee >= view->head_len ||
                code->argc != view->heads[code->callee].arity ||
                code->argc > PPN_MAX_ARITY ||
                code->first_arg > view->arg_len || code->argc > view->arg_len - code->first_arg)
                break;
            Slot args[PPN_MAX_ARITY];
            bool ready = true;
            for (uint32_t i = 0; i < code->argc; ++i) {
                args[i] = operand(slots, register_count, view->args[code->first_arg + i]);
                ready &= args[i].kind != UNSET;
            }
            if (!ready) break;
            unsigned child_work = lower_head(lowering, code->callee);
            if (!child_work || child_work > MAX_STEPS - work) break;
            work += child_work;
            fprintf(body, "  (head%u", code->callee);
            write_slots(body, args, code->argc);
            fprintf(body, " $v%u)\n", next_value);
            value = (Slot){VARIABLE, next_value++};
            break;
        }
        case PPN_BRANCH_BINARY: {
            unsigned branch = lower_choice(lowering, body, source, pc, code, next_value);
            if (!branch || branch > MAX_STEPS - work) break;
            work += branch;
            result = (Slot){VARIABLE, next_value + 1};
            break;
        }
        default:
            break;
        }
        if (!value.kind) break;
        if (code->returns || code->kind == PPN_RETURN || code->kind == PPN_TAIL_CALL) {
            result = value;
            break;
        }
        if (code->dst >= register_count) break;
        slots[code->dst] = value;
    }
    if (result.kind) {
        fprintf(body, "  ---\n  (%s", source.name);
        if (source.guard >= 0) fprintf(body, " %d", source.guard);
        for (uint32_t i = source.guard >= 0 ? 1u : 0u; i < source.arity; ++i)
            fprintf(body, " $v%u", i);
        fputc(' ', body);
        write_slot(body, result);
        fputs("))\n", body);
    }
    if (fclose(body) || !result.kind || fwrite(text, 1, size, lowering->paper) != size) work = 0;
    free(text);
    return work;
}

static unsigned lower_head(Lowering *lowering, uint32_t head_id) {
    const PpnView *view = lowering->view;
    if (lowering->active[head_id]) return 0;
    if (lowering->work[head_id]) return lowering->work[head_id];
    const PpnHead *head = &view->heads[head_id];
    if (head->equation_count != 1 || head->first_equation >= view->equation_len ||
        head->arity > PPN_MAX_ARITY || head->range_from_parameter ||
        (head->range != PPN_CLASS_ANY && head->range != PPN_CLASS_NUMBER))
        return 0;
    const PpnEquation *eq = &view->equations[head->first_equation];
    if (eq->arity != head->arity || eq->guarded || eq->registers > MAX_REGISTERS ||
        eq->op_count != head->arity || eq->first_op > view->match_op_len ||
        eq->op_count > view->match_op_len - eq->first_op)
        return 0;
    for (uint32_t i = 0; i < head->arity; ++i)
        if (head->classes[i] != PPN_CLASS_ANY && head->classes[i] != PPN_CLASS_NUMBER)
            return 0;
    Slot slots[MAX_REGISTERS] = {0};
    bool used[PPN_MAX_ARITY] = {0};
    /* Only a total linear pattern on the integer inputs can enter. */
    for (uint32_t i = 0; i < eq->op_count; ++i) {
        const PpnMatchOp *match = &view->match_ops[eq->first_op + i];
        if (match->kind != PPN_MATCH_BIND || match->source >= head->arity ||
            match->operand >= eq->registers || used[match->source] ||
            slots[match->operand].kind != UNSET)
            return 0;
        used[match->source] = true;
        slots[match->operand] = (Slot){VARIABLE, match->source};
    }
    char name[24];
    snprintf(name, sizeof name, "head%u", head_id);
    lowering->active[head_id] = true;
    write_mode(lowering->paper, name, head->arity, false);
    unsigned work = lower_body(lowering, (Body){
        name, slots, head->arity, eq->first_code, eq->end_code, eq->registers, -1
    });
    lowering->active[head_id] = false;
    lowering->work[head_id] = work;
    return work;
}

static char *lower_to_paper(const PpnView *view, size_t *size) {
    if (view->head_len > MAX_HEADS || view->root_arguments > PPN_MAX_ARITY ||
        view->root_registers > MAX_REGISTERS || view->root_argument_base > view->root_registers ||
        view->root_arguments > view->root_registers - view->root_argument_base)
        return NULL;
    Slot slots[MAX_REGISTERS] = {0};
    for (uint32_t i = 0; i < view->root_arguments; ++i) {
        if (view->root_argument_types[i] != PPN_TYPE_INT) return NULL;
        slots[view->root_argument_base + i] = (Slot){VARIABLE, i};
    }
    char *text = NULL;
    FILE *paper = cetta_open_memstream_v1(&text, size, NULL);
    if (!paper) return NULL;
    fprintf(paper, "; prepared scalar region %zu instructions %zu heads\n",
            view->code_len, view->head_len);
    fputs("(store set)\n(prefix \"prepared_rulec_\")\n"
          "(host-rel integer-add (in $a $b) (out $c))\n"
          "(host-rel integer-sub (in $a $b) (out $c))\n"
          "(host-rel integer-mul (in $a $b) (out $c))\n"
          "(host-rel integer-eq (in $a $b) (out $c))\n"
          "(host-rel integer-lt (in $a $b) (out $c))\n"
          "(host-rel integer-le (in $a $b) (out $c))\n"
          "(host-rel integer-gt (in $a $b) (out $c))\n"
          "(host-rel integer-ge (in $a $b) (out $c))\n", paper);
    write_mode(paper, "run", view->root_arguments, true);
    Lowering lowering = {.view = view, .paper = paper};
    unsigned work = lower_body(&lowering, (Body){
        "run", slots, view->root_arguments, view->root_code, view->root_end,
        view->root_registers, -1
    });
    if (fclose(paper) || !work) {
        free(text);
        return NULL;
    }
    return text;
}

static pthread_once_t worker_once = PTHREAD_ONCE_INIT;
static const CettaPreparedRulecWorker *worker;
static const char *export_directory;

static void install_worker(void) {
    export_directory = getenv("CETTA_PREPARED_RULEC_EXPORT");
    const char *path = getenv("CETTA_PREPARED_RULEC_WORKER");
    if (!path || !*path) return;
    void *library = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    if (!library) return;
    const CettaPreparedRulecWorker *installed = dlsym(library, "cetta_prepared_rulec_worker");
    if (installed && installed->abi == CETTA_PREPARED_RULEC_ABI &&
        installed->arity <= PPN_MAX_ARITY && installed->paper && installed->run)
        worker = installed; /* Keep installed code and its paper text alive. */
    else
        dlclose(library);
}

/* The leading comment records physical compiler statistics for older tools.
 * The typed paper program, including its declared inputs, is the identity. */
static bool paper_program(const char **text, size_t *size) {
    static const char header[] = "; prepared scalar region ";
    if (*size < sizeof(header) - 1u || memcmp(*text, header, sizeof(header) - 1u))
        return false;
    const char *end = memchr(*text, '\n', *size);
    if (!end) return false;
    *size -= (size_t)(end + 1 - *text);
    *text = end + 1;
    return *size > 0;
}

static void export_paper(const char *text, size_t size, const char *body, size_t body_size) {
    if (!export_directory || !*export_directory) return;
    char digest[65];
    cetta_native_sha256_hex((const uint8_t *)body, body_size, digest);
    size_t dir_size = strlen(export_directory);
    if (dir_size > SIZE_MAX - sizeof digest - sizeof "/.tcalc") return;
    size_t path_size = dir_size + sizeof digest + sizeof "/.tcalc";
    char *path = malloc(path_size);
    if (!path) return;
    snprintf(path, path_size, "%s/%s.tcalc", export_directory, digest);
    FILE *out = fopen(path, "wx");
    if (out) {
        if (fwrite(text, 1, size, out) != size)
            fprintf(stderr, "prepared-rulec: failed writing %s\n", path);
        if (fclose(out))
            fprintf(stderr, "prepared-rulec: failed closing %s\n", path);
    }
    free(path);
}

bool cetta_prepared_rulec_candidate(size_t arity) {
    pthread_once(&worker_once, install_worker);
    return worker && worker->arity == arity;
}

const CettaPreparedRulecWorker *cetta_prepared_rulec_prepare(const PpnView *view) {
    bool candidate = cetta_prepared_rulec_candidate(view->root_arguments);
    if (!candidate && !export_directory) return NULL;
    size_t size = 0;
    char *paper = lower_to_paper(view, &size);
    if (!paper) return NULL;
    const char *body = paper;
    size_t body_size = size;
    const CettaPreparedRulecWorker *match = NULL;
    if (paper_program(&body, &body_size)) {
        export_paper(paper, size, body, body_size);
        if (candidate) {
            const char *expected = worker->paper;
            size_t expected_size = worker->paper_size;
            if (paper_program(&expected, &expected_size) && expected_size == body_size &&
                memcmp(expected, body, body_size) == 0)
                match = worker;
        }
    }
    free(paper);
    return match;
}
