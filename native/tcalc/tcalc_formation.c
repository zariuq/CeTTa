#include "tcalc_formation.h"

#include "tcalc_binder.h"
#include "tcalc_collection.h"
#include "tcalc_derivation.h"

#include <stdlib.h>
#include <string.h>

static uint32_t arity(const TcTerms *terms, TcTerm term) {
    return term && tc_kind(terms, term) == TC_EXPRESSION ? tc_length(terms, term) : 0;
}

static bool head_is(const TcTerms *terms, TcTerm value, const char *name) {
    TcTerm head = tc_item(terms, value, 0);
    if (tc_kind(terms, head) != TC_SYMBOL) return false;
    size_t n;
    const char *bytes = tc_bytes(terms, head, &n);
    return n == strlen(name) && !memcmp(bytes, name, n);
}

const TcContextPort *tc_port(const ProgramView *program, TcTerm head, uint32_t port, bool equational) {
    const TcContextPort *all = NULL;
    for (size_t i = 0; i < program->ports; ++i) {
        const TcContextPort *field = &program->port[i];
        if (field->head != head || field->equational != equational) continue;
        if (field->port == port) return field;
        if (field->port == UINT32_MAX) all = field;
    }
    return all;
}

static TcTerm free_sort(const TcTerms *terms, TcTerm value, TcTerm head) {
    if (arity(terms, value) != 2 || arity(terms, head) != 2 || !head_is(terms, head, "Free")) return 0;
    TcKind name = tc_kind(terms, tc_item(terms, value, 1));
    return name == TC_SYMBOL || name == TC_STRING ? tc_item(terms, head, 1) : 0;
}

TcTerm tc_free_name(const TcTerms *terms, TcTerm value) {
    TcTerm head = arity(terms, value) ? tc_item(terms, value, 0) : 0;
    return free_sort(terms, value, head) ? tc_item(terms, value, 1) : 0;
}

const TcConstructor *tc_constructor(const ProgramView *program, TcTerm head) {
    for (size_t i = 0; i < program->constructors; ++i)
        if (program->constructor[i].head == head) return &program->constructor[i];
    return NULL;
}

/* A nullary type constructor has the same spelling as a sort name. */
TcTerm tc_sort_value(const TcTerms *terms, TcTerm value) {
    if (arity(terms, value) == 1) {
        TcTerm head = tc_item(terms, value, 0);
        TcKind kind = tc_kind(terms, head);
        if (kind == TC_SYMBOL || kind == TC_STRING) return head;
    }
    return value;
}

bool tc_telescope_field(const TcTerms *terms, TcTerm telescope, TcTerm *domain, TcTerm *abstraction) {
    if (arity(terms, telescope) != 3 || !tc_form_head(terms, telescope, "Pi")) return false;
    *domain = tc_sort_value(terms, tc_item(terms, telescope, 1));
    *abstraction = tc_item(terms, telescope, 2);
    return arity(terms, *abstraction) == 2 && tc_binder_tag(terms, *abstraction) == TC_BINDER_LAMBDA;
}

TcTerm tc_telescope_result(const TcTerms *terms, TcTerm telescope) {
    if (arity(terms, telescope) != 2 || !tc_form_head(terms, telescope, "result")) return 0;
    return tc_sort_value(terms, tc_item(terms, telescope, 1));
}

static TcDecision telescope_apply(TcTerms *terms, TcBinder **binder, TcTerm *telescope,
                                  TcTerm field, TcTerm *sort) {
    TcTerm abstraction;
    if (!tc_telescope_field(terms, *telescope, sort, &abstraction)) return TC_DECIDED_DECLINED;
    if (!*binder) *binder = tc_binder_new(terms);
    if (!*binder) return TC_DECIDED_NO_MEMORY;
    *telescope = tc_binder_substitute(*binder, tc_item(terms, abstraction, 1), field);
    return *telescope ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
}

static uint32_t constructor_fields(const TcTerms *terms, TcTerm value) {
    uint32_t length = arity(terms, value);
    return length ? length - 1 : 0;
}

/* A prefix of the actual fields determines the next domain, or the result
 * once all fields have been supplied. */
TcDecision tc_constructor_type_at(TcTerms *terms, const TcConstructor *constructor, TcTerm value,
                                 uint32_t port, TcTerm *sort) {
    if (!constructor->dependent || port > constructor->fields ||
        constructor_fields(terms, value) != constructor->fields) return TC_DECIDED_DECLINED;
    TcBinder *binder = NULL;
    TcTerm telescope = constructor->type;
    TcDecision status = TC_DECIDED_ADMITTED;
    for (uint32_t i = 0; i < port && status == TC_DECIDED_ADMITTED; ++i) {
        TcTerm domain;
        status = telescope_apply(terms, &binder, &telescope, tc_item(terms, value, i + 1), &domain);
    }
    tc_binder_free(binder);
    if (status != TC_DECIDED_ADMITTED) return status;
    if (port == constructor->fields) {
        *sort = tc_telescope_result(terms, telescope);
        return *sort ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
    }
    TcTerm abstraction;
    return tc_telescope_field(terms, telescope, sort, &abstraction) ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
}

static TcTerm opened_sort(const TcSortEntry *opened, size_t count, TcTerm value) {
    for (size_t i = 0; i < count; ++i)
        if (opened[i].name == value) return opened[i].sort;
    return 0;
}

TcTerm tc_formation_sort(TcTerms *terms, const ProgramView *program, TcTerm value,
                         const TcSortEntry *opened, size_t openings) {
    TcTerm head = arity(terms, value) ? tc_item(terms, value, 0) : 0;
    const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections, head);
    if (law && law->sort) return law->sort;
    if (arity(terms, head) && tc_builtin_collection_kind(terms, head)) return head;
    TcTerm free = free_sort(terms, value, head);
    if (free) return free;
    TcTerm opened_type = opened_sort(opened, openings, value);
    if (opened_type) return opened_type;
    const TcConstructor *constructor = tc_constructor(program, head ? head : value);
    if (!constructor) return 0;
    if (!constructor->dependent) return constructor->type;
    TcTerm result;
    return tc_constructor_type_at(terms, constructor, value, constructor->fields, &result) == TC_DECIDED_ADMITTED ? result : 0;
}

TcTerm tc_element_sort(const TcTerms *terms, const ProgramView *program, TcTerm head) {
    const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections, head);
    TcTerm payload = law ? law->rest : head;
    if (arity(terms, payload) == 2 && tc_builtin_collection_kind(terms, payload))
        return tc_item(terms, payload, 1);
    return law && law->flatten ? law->sort : 0;
}

static bool arrow_sort(const TcTerms *terms, TcTerm type, TcTerm *domain, TcTerm *range) {
    if (arity(terms, type) != 3 || !head_is(terms, type, "Arrow")) return false;
    *domain = tc_item(terms, type, 1);
    *range = tc_item(terms, type, 2);
    return true;
}

bool tc_variadic_arrow(const TcTerms *terms, TcTerm type) {
    TcTerm domain, range;
    return type && arrow_sort(terms, type, &domain, &range) &&
           arity(terms, domain) == 2 && tc_form_head(terms, domain, "Multi");
}

/* (@bind k body) at A* -> B contains a native k-fold abstraction over A.
 * The count distinguishes an empty telescope from a missing abstraction,
 * and a function-valued body from another parameter of this telescope. */
TcDecision tc_block_type(TcTerms *terms, TcTerm type, TcTerm block, TcTerm *body_type,
                         uint64_t *remaining) {
    if (!tc_variadic_arrow(terms, type) || arity(terms, block) != 3 ||
        !tc_form_head(terms, block, "@bind")) return TC_DECIDED_DECLINED;
    TcTerm size = tc_item(terms, block, 1);
    if (tc_kind(terms, size) != TC_INTEGER || tc_value(terms, size) < 0 ||
        tc_value(terms, size) > UINT32_MAX) return TC_DECIDED_DECLINED;
    uint32_t count = (uint32_t)tc_value(terms, size);
    TcTerm cursor = tc_item(terms, block, 2);
    TcTerm arrow[] = {tc_item(terms, type, 0), tc_item(terms, tc_item(terms, type, 1), 1),
                      tc_item(terms, type, 2)};
    for (uint32_t i = 0; i < count; ++i) {
        if (remaining) {
            if (!*remaining) return TC_DECIDED_INTERRUPTED;
            --*remaining;
        }
        if (tc_binder_tag(terms, cursor) != TC_BINDER_LAMBDA || arity(terms, cursor) != 2)
            return TC_DECIDED_DECLINED;
        cursor = tc_item(terms, cursor, 1);
        arrow[2] = tc_expression(terms, arrow, 3);
        if (!arrow[2]) return TC_DECIDED_NO_MEMORY;
    }
    *body_type = arrow[2];
    return TC_DECIDED_ADMITTED;
}

static TcTerm weaken_sort(TcTerms *terms, TcBinder **binder, TcTerm sort, uint32_t amount) {
    if (!sort || !amount) return sort;
    if (!*binder) *binder = tc_binder_new(terms);
    return *binder ? tc_binder_shift(*binder, sort, amount) : 0;
}

TcDecision tc_function_scope(TcTerms *terms, TcBinder **binder, TcTerm type, TcTerm argument,
                             TcTerm *domain, TcTerm *range) {
    TcTerm abstraction;
    if (tc_telescope_field(terms, type, domain, &abstraction)) {
        *range = tc_item(terms, abstraction, 1);
        if (argument) {
            if (!*binder) *binder = tc_binder_new(terms);
            *range = *binder ? tc_binder_substitute(*binder, *range, argument) : 0;
        }
    } else {
        if (!arrow_sort(terms, type, domain, range) || tc_variadic_arrow(terms, type))
            return TC_DECIDED_DECLINED;
        if (!argument) *range = weaken_sort(terms, binder, *range, 1);
    }
    return *range ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
}

typedef struct {
    TcTerm value, sort, element, binder, head, telescope;
    uint32_t next, length;
    bool application, reusable;
} Formation;

/* A closed subtree is independent of its position in a proof. Propagate
 * dependence upward, including indices encoded by integer-headed forms.
 * A different requested sort always has to be checked afresh. */
static TcTerm finish_field(Formation *stack, size_t *depth, TcTerm *formed) {
    Formation *field = &stack[--*depth];
    if (field->reusable) formed[field->value] = field->sort;
    else if (*depth) stack[*depth - 1].reusable = false;
    return field->sort;
}

static TcDecision record_open_name(const TcTerms *terms, TcInferredScope *scope, TcTerm name, TcTerm sort) {
    if (tc_length(terms, name) != 2) return TC_DECIDED_DECLINED;
    TcTerm index = tc_item(terms, name, 1);
    if (tc_kind(terms, index) != TC_INTEGER || tc_value(terms, index) < 0)
        return TC_DECIDED_DECLINED;
    size_t at = 0;
    while (at < scope->count) {
        TcSortEntry entry = scope->entry[at];
        if (entry.name == name) return entry.sort == sort ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
        if (tc_value(terms, tc_item(terms, entry.name, 1)) > tc_value(terms, index)) break;
        ++at;
    }
    if (scope->count == scope->capacity) {
        if (scope->capacity > SIZE_MAX / 2 / sizeof(*scope->entry)) return TC_DECIDED_NO_MEMORY;
        size_t capacity = scope->capacity ? 2 * scope->capacity : 8;
        TcSortEntry *grown = realloc(scope->entry, capacity * sizeof(*grown));
        if (!grown) return TC_DECIDED_NO_MEMORY;
        scope->entry = grown;
        scope->capacity = capacity;
    }
    memmove(scope->entry + at + 1, scope->entry + at, (scope->count - at) * sizeof(*scope->entry));
    scope->entry[at] = (TcSortEntry){name, sort};
    ++scope->count;
    return TC_DECIDED_ADMITTED;
}

/* A missing expected sort asks the occurrence for its declared sort. */
static bool formed_sort(const TcTerms *terms, Formation *frame, TcTerm found) {
    if (!found) return false;
    if (!frame->sort) frame->sort = found;
    return tc_sort_value(terms, frame->sort) == tc_sort_value(terms, found);
}

/* A local name denotes its particular opening. A free name denotes an
 * object-language atom, compared by its spelling across symbol kinds. */
typedef struct { TcTerm local, atom; } Absent;

/* Check the fields as well as the result sort. A binder retains its domain
 * until its body has been checked. An application learns the function's
 * type first, then instantiates its codomain at each checked argument. */
static TcDecision inspect_formation(TcTerms *terms, const ProgramView *program, TcTerm value,
                                    TcTerm sort, TcOpenScope scope, TcInferredScope *infer,
                                    Absent absent, uint64_t *remaining) {
    if (!sort || !value || !tc_ground(terms, value)) return TC_DECIDED_INTERRUPTED;
    size_t capacity = 16, depth = 1;
    Formation *stack = malloc(capacity * sizeof(*stack));
    if (!stack) return TC_DECIDED_NO_MEMORY;
    stack[0] = (Formation){.value = value, .sort = sort};
    TcDecision status = TC_DECIDED_ADMITTED;
    TcBinder *substitute = NULL;
    TcTerm result = 0;
    TcTerm *formed = !scope.count && !infer && !absent.local && !absent.atom && program->formed ?
        program->formed->sort : NULL;
    while (depth) {
        Formation *frame = &stack[depth - 1];
        if (!frame->next) {
            if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
            --*remaining;
            if (formed && frame->value < program->formed->count && frame->sort &&
                (tc_kind(terms, frame->sort) == TC_SYMBOL || tc_kind(terms, frame->sort) == TC_STRING) &&
                !tc_has_binding(terms, frame->value) && tc_binder_tag(terms, frame->value) == TC_SYNTAX) {
                if (formed[frame->value] == frame->sort) {
                    result = frame->sort;
                    --depth;
                    continue;
                }
                frame->reusable = true;
            }
            frame->length = arity(terms, frame->value);
            frame->head = frame->length ? tc_item(terms, frame->value, 0) : frame->value;
            frame->next = 1;
            if (absent.local && absent.local == frame->value) {
                status = TC_DECIDED_DECLINED;
                break;
            }
            TcBinderTag binding = tc_binder_tag(terms, frame->value);
            if (binding == TC_BINDER_NAME) {
                if (infer) {
                    if (!frame->sort) frame->sort = opened_sort(infer->entry, infer->count, frame->value);
                    if (!frame->sort) { status = TC_DECIDED_INTERRUPTED; break; }
                    status = record_open_name(terms, infer, frame->value, frame->sort);
                    if (status != TC_DECIDED_ADMITTED) break;
                } else if (!formed_sort(terms, frame, opened_sort(scope.name, scope.count, frame->value))) {
                    status = TC_DECIDED_DECLINED;
                    break;
                }
                result = finish_field(stack, &depth, formed);
                continue;
            }
            if (binding == TC_BINDER_INDEX) {
                if (frame->length != 2) { status = TC_DECIDED_DECLINED; break; }
                TcTerm index = tc_item(terms, frame->value, 1);
                if (tc_kind(terms, index) != TC_INTEGER || tc_value(terms, index) < 0) {
                    status = TC_DECIDED_DECLINED;
                    break;
                }
                uint64_t rank = (uint64_t)tc_value(terms, index);
                uint64_t skip = rank;
                TcTerm known = 0;
                for (size_t i = depth - 1; i; --i) {
                    if (!stack[i - 1].binder) continue;
                    if (!skip) { known = stack[i - 1].binder; break; }
                    --skip;
                }
                if (known && rank < UINT32_MAX) {
                    known = weaken_sort(terms, &substitute, known, (uint32_t)rank + 1);
                    if (!known) { status = TC_DECIDED_NO_MEMORY; break; }
                }
                if (!formed_sort(terms, frame, known)) { status = TC_DECIDED_DECLINED; break; }
                result = finish_field(stack, &depth, formed);
                continue;
            }
            if (tc_form_head(terms, frame->value, "@bind")) {
                frame->reusable = false;
                status = tc_block_type(terms, frame->sort, frame->value, &frame->element, remaining);
                if (status != TC_DECIDED_ADMITTED) break;
                frame->next = 2;
            } else if (binding == TC_BINDER_LAMBDA) {
                if (frame->length != 2) { status = TC_DECIDED_DECLINED; break; }
                if (!frame->sort) { status = TC_DECIDED_INTERRUPTED; break; }
                status = tc_function_scope(terms, &substitute, frame->sort, 0, &frame->binder, &frame->element);
                if (status != TC_DECIDED_ADMITTED) break;
            } else if (binding == TC_BINDER_APPLY) {
                if (frame->length < 2) { status = TC_DECIDED_DECLINED; break; }
                frame->application = true;
            } else {
                const TcConstructor *constructor = tc_constructor(program, frame->head);
                if (constructor && constructor->dependent) {
                    if (constructor_fields(terms, frame->value) != constructor->fields) {
                        status = TC_DECIDED_DECLINED;
                        break;
                    }
                    frame->telescope = constructor->type;
                } else {
                    TcTerm known = tc_formation_sort(terms, program, frame->value, scope.name, scope.count);
                    if (!known) { status = TC_DECIDED_INTERRUPTED; break; }
                    if (!formed_sort(terms, frame, known)) { status = TC_DECIDED_DECLINED; break; }
                    if (free_sort(terms, frame->value, frame->head)) {
                        frame->reusable = false;
                        if (absent.atom) {
                            size_t length, expected;
                            const char *name = tc_bytes(terms, tc_item(terms, frame->value, 1), &length);
                            const char *forbidden = tc_bytes(terms, absent.atom, &expected);
                            if (length == expected && !memcmp(name, forbidden, length)) {
                                status = TC_DECIDED_DECLINED;
                                break;
                            }
                        }
                        result = finish_field(stack, &depth, formed);
                        continue;
                    }
                    frame->element = tc_element_sort(terms, program, frame->head);
                    if (!frame->element) {
                        uint32_t fields = frame->length ? frame->length - 1 : 0;
                        for (size_t i = 0; i < program->ports; ++i) {
                            TcContextPort field = program->port[i];
                            if (field.equational && field.head == frame->head &&
                                field.port != UINT32_MAX && field.port >= fields) status = TC_DECIDED_DECLINED;
                        }
                        if (status != TC_DECIDED_ADMITTED) break;
                    }
                }
            }
        }
        if (frame->application && frame->next == 2) frame->element = result;
        if (frame->next >= frame->length) {
            if ((frame->telescope && !formed_sort(terms, frame, tc_telescope_result(terms, frame->telescope))) ||
                (frame->application && !formed_sort(terms, frame, frame->element))) {
                status = TC_DECIDED_DECLINED;
                break;
            }
            result = finish_field(stack, &depth, formed);
            continue;
        }
        uint32_t item = frame->next++;
        TcTerm child = tc_item(terms, frame->value, item), child_sort = frame->element;
        if (frame->application) {
            if (item == 1) child_sort = 0;
            else status = tc_function_scope(terms, &substitute, frame->element, child, &child_sort, &frame->element);
            if (status != TC_DECIDED_ADMITTED) break;
        } else if (frame->telescope) {
            status = telescope_apply(terms, &substitute, &frame->telescope, child, &child_sort);
            if (status != TC_DECIDED_ADMITTED) break;
        } else if (!child_sort) {
            const TcContextPort *field = tc_port(program, frame->head, item - 1, true);
            if (!field || !field->sort) { status = TC_DECIDED_INTERRUPTED; break; }
            if (field->body && (tc_variadic_arrow(terms, field->sort)
                                ? !tc_form_head(terms, child, "@bind")
                                : tc_binder_tag(terms, child) != TC_BINDER_LAMBDA)) {
                status = TC_DECIDED_DECLINED;
                break;
            }
            child_sort = field->sort;
        }
        if (depth == capacity) {
            if (capacity > SIZE_MAX / 2 / sizeof(*stack)) { status = TC_DECIDED_NO_MEMORY; break; }
            capacity *= 2;
            Formation *grown = realloc(stack, capacity * sizeof(*grown));
            if (!grown) { status = TC_DECIDED_NO_MEMORY; break; }
            stack = grown;
        }
        stack[depth++] = (Formation){.value = child, .sort = child_sort};
    }
    tc_binder_free(substitute);
    free(stack);
    return status;
}

TcDecision tc_formed_in(TcTerms *terms, const ProgramView *program, TcTerm value,
                        TcTerm sort, TcOpenScope scope, uint64_t *remaining) {
    return inspect_formation(terms, program, value, sort, scope, NULL, (Absent){0}, remaining);
}

TcDecision tc_infer_formation(TcTerms *terms, const ProgramView *program, TcTerm value,
                              TcTerm sort, TcInferredScope *scope, uint64_t *remaining) {
    return inspect_formation(terms, program, value, sort, (TcOpenScope){0}, scope, (Absent){0}, remaining);
}

/* A requested proof uses the support of both endpoints. Names supplied by
 * the caller must have the same formation sort at every occurrence. */
TcDecision tc_goal_scope(TcTerms *terms, const ProgramView *program, TcGoal goal,
                         TcInferredScope *opened, uint64_t *remaining) {
    TcDecision status = tc_infer_formation(terms, program, goal.source, goal.sort, opened, remaining);
    if (status == TC_DECIDED_ADMITTED && goal.target)
        status = tc_infer_formation(terms, program, goal.target, goal.target_sort ? goal.target_sort : goal.sort,
                                   opened, remaining);
    return status;
}

TcDecision tc_fresh_in(TcTerms *terms, const ProgramView *program, TcTerm name, bool literal, TcTerm value,
                        TcTerm sort, TcOpenScope scope, uint64_t *remaining) {
    Absent absent = {0};
    if (!literal && opened_sort(scope.name, scope.count, name)) {
        absent.local = name;
    } else {
        absent.atom = literal ? name : tc_free_name(terms, name);
        if (!absent.atom) return TC_DECIDED_DECLINED;
        TcKind kind = tc_kind(terms, absent.atom);
        if (kind != TC_SYMBOL && kind != TC_STRING) return TC_DECIDED_DECLINED;
    }
    return inspect_formation(terms, program, value, sort, scope, NULL, absent, remaining);
}

TcDecision tc_formed_at(TcTerms *terms, const ProgramView *program, TcTerm value,
                        TcTerm sort, uint64_t *remaining) {
    return tc_formed_in(terms, program, value, sort, (TcOpenScope){0}, remaining);
}

static TcDecision telescope_prefix(TcTerms *terms, const ProgramView *program, TcTerm type,
                                     const TcTerm *arguments, uint32_t count, TcInferredScope *scope,
                                     TcTerm *next, uint64_t *remaining) {
    TcBinder *binder = NULL;
    TcTerm omitted = 0;
    TcDecision status = TC_DECIDED_ADMITTED;
    for (uint32_t i = 0; i < count && status == TC_DECIDED_ADMITTED; ++i) {
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
        --*remaining;
        TcTerm value = arguments[i], domain;
        if (!value && !omitted) omitted = tc_unknown(terms, 0);
        if (!value && !omitted) { status = TC_DECIDED_NO_MEMORY; break; }
        status = telescope_apply(terms, &binder, &type, value ? value : omitted, &domain);
        if (status == TC_DECIDED_ADMITTED && program && value && (!omitted || tc_ground(terms, domain)))
            status = tc_infer_formation(terms, program, value, domain, scope, remaining);
    }
    tc_binder_free(binder);
    if (status != TC_DECIDED_ADMITTED) return status;
    if (!next) return tc_telescope_result(terms, type) ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
    TcTerm domain, abstraction;
    if (!tc_telescope_field(terms, type, &domain, &abstraction)) return TC_DECIDED_DECLINED;
    *next = omitted && !tc_ground(terms, domain) ? 0 : domain;
    return TC_DECIDED_ADMITTED;
}

TcDecision tc_telescope_domain(TcTerms *terms, TcTerm type, const TcTerm *prefix,
                               uint32_t count, TcTerm *sort, uint64_t *remaining) {
    return telescope_prefix(terms, NULL, type, prefix, count, NULL, sort, remaining);
}

TcDecision tc_telescope_formed(TcTerms *terms, const ProgramView *program, TcTerm type,
                              const TcTerm *arguments, uint32_t count, TcInferredScope *scope,
                              uint64_t *remaining) {
    return telescope_prefix(terms, program, type, arguments, count, scope, NULL, remaining);
}

typedef struct TemplateScope {
    const struct TemplateScope *outer;
    TcTerm sort;
    TcTerm argument; /* present when this binder is being applied */
} TemplateScope;

typedef struct {
    TcTerm variable, sort;
    uint32_t arguments, port; /* zero port is the result */
} TemplateSort;

typedef struct {
    TcTerms *terms;
    const ProgramView *program;
    TcBinder *binder;
    TemplateSort *sort;
    size_t count, capacity;
    TcDecision status;
} TemplateCheck;

static TcTerm variable_sort(const TemplateCheck *check, TcTerm variable, uint32_t arguments, uint32_t port) {
    for (size_t i = 0; i < check->count; ++i)
        if (check->sort[i].variable == variable && check->sort[i].arguments == arguments &&
            check->sort[i].port == port) return check->sort[i].sort;
    return 0;
}

static void constrain_sort(TemplateCheck *check, TcTerm variable, uint32_t arguments, uint32_t port, TcTerm sort) {
    if (!sort || check->status != TC_DECIDED_ADMITTED) return;
    TcTerm known = variable_sort(check, variable, arguments, port);
    if (known) {
        if (tc_sort_value(check->terms, known) != tc_sort_value(check->terms, sort))
            check->status = TC_DECIDED_DECLINED;
        return;
    }
    if (check->count == check->capacity) {
        if (check->capacity > SIZE_MAX / 2 / sizeof(*check->sort)) {
            check->status = TC_DECIDED_NO_MEMORY;
            return;
        }
        size_t capacity = check->capacity ? 2 * check->capacity : 8;
        TemplateSort *grown = realloc(check->sort, capacity * sizeof(*grown));
        if (!grown) { check->status = TC_DECIDED_NO_MEMORY; return; }
        check->sort = grown;
        check->capacity = capacity;
    }
    check->sort[check->count++] = (TemplateSort){variable, sort, arguments, port};
}

static bool template_binder(TemplateCheck *check) {
    if (!check->binder) check->binder = tc_binder_new(check->terms);
    if (check->binder) return true;
    check->status = TC_DECIDED_NO_MEMORY;
    return false;
}

/* Apply the known arguments without evaluating a term or dropping any of
 * its written application sites. Rigid binders stay in their lexical order. */
static TcTerm scope_instance(TemplateCheck *check, TcTerm term, const TemplateScope *scope) {
    uint32_t index = 0;
    for (; term && scope; scope = scope->outer) {
        if (scope->argument) {
            term = template_binder(check) ? tc_binder_substitute_at(check->binder, term, index, scope->argument) : 0;
            if (!term) check->status = TC_DECIDED_NO_MEMORY;
        } else {
            ++index;
        }
    }
    return term;
}

static TcTerm template_weaken(TemplateCheck *check, TcTerm term, uint32_t amount) {
    if (!term || !amount) return term;
    TcTerm weakened = template_binder(check) ? tc_binder_shift(check->binder, term, amount) : 0;
    if (!weakened) check->status = TC_DECIDED_NO_MEMORY;
    return weakened;
}

static void compare_sorts(TemplateCheck *check, TcTerm left, TcTerm right, const TemplateScope *scope) {
    if (!left || !right || left == right || check->status != TC_DECIDED_ADMITTED) return;
    left = scope_instance(check, left, scope);
    right = scope_instance(check, right, scope);
    if (check->status == TC_DECIDED_ADMITTED && tc_sort_value(check->terms, left) != tc_sort_value(check->terms, right))
        check->status = TC_DECIDED_DECLINED;
}

static TcTerm template_sort(TemplateCheck *check, TcTerm term, const TemplateScope *scope) {
    const TcTerms *terms = check->terms;
    if (tc_kind(terms, term) == TC_LOCAL) return variable_sort(check, term, 0, 0);
    if (tc_binder_tag(terms, term) == TC_BINDER_INDEX) {
        uint64_t index = (uint64_t)tc_value(terms, tc_item(terms, term, 1));
        for (uint64_t left = index; scope && left; --left) scope = scope->outer;
        if (!scope || !scope->sort || index >= UINT32_MAX) return 0;
        return template_weaken(check, scope->sort, (uint32_t)index + 1);
    }
    return tc_formation_sort(check->terms, check->program, term, NULL, 0);
}

static void check_template(TemplateCheck *check, TcTerm term, TcTerm sort, const TemplateScope *scope);

static void check_telescope_template(TemplateCheck *check, const TcConstructor *constructor, TcTerm term,
                                     TcTerm sort, const TemplateScope *scope) {
    TcTerms *terms = check->terms;
    if (constructor_fields(terms, term) != constructor->fields) {
        check->status = TC_DECIDED_DECLINED;
        return;
    }
    TcBinder *substitute = NULL;
    TcTerm telescope = constructor->type;
    for (uint32_t i = 0; i < constructor->fields && check->status == TC_DECIDED_ADMITTED; ++i) {
        TcTerm value = tc_item(terms, term, i + 1), domain;
        check->status = telescope_apply(terms, &substitute, &telescope, value, &domain);
        if (check->status == TC_DECIDED_ADMITTED) check_template(check, value, domain, scope);
    }
    tc_binder_free(substitute);
    compare_sorts(check, tc_telescope_result(terms, telescope), sort, scope);
}

static void check_lambda_application(TemplateCheck *check, TcTerm application, uint32_t i, TcTerm function,
                                      TcTerm sort, const TemplateScope *scope, const TemplateScope *body_scope) {
    if (check->status != TC_DECIDED_ADMITTED) return;
    uint32_t binders = i - 2;
    if (i == arity(check->terms, application) || tc_binder_tag(check->terms, function) != TC_BINDER_LAMBDA) {
        check_template(check, function, i == arity(check->terms, application) ? template_weaken(check, sort, binders) : 0,
                       body_scope);
        return;
    }
    TcTerm argument = tc_item(check->terms, application, i);
    TemplateScope binder = {.outer = body_scope,
        .sort = template_weaken(check, template_sort(check, argument, scope), binders),
        .argument = template_weaken(check, argument, binders)};
    check_lambda_application(check, application, i + 1, tc_item(check->terms, function, 1), sort, scope, &binder);
}

static TcTerm substitute_scope(TemplateCheck *check, TcTerm sort, const TcBinderImage *image, uint32_t count) {
    if (!sort || !template_binder(check)) return 0;
    TcTerm result;
    TcDecision status = tc_binder_substitute_scope(check->binder, sort, image, count, &result);
    if (status == TC_DECIDED_NO_MEMORY) check->status = status;
    return result;
}

/* In a pattern occurrence a variable is applied to distinct rigid binders.
 * Read its port sorts in that argument context. Every later use substitutes
 * the whole argument tuple, since a port's sort can mention another port. */
static void check_contextual_application(TemplateCheck *check, TcTerm term, TcTerm sort,
                                         const TemplateScope *scope) {
    TcTerms *terms = check->terms;
    TcTerm variable = tc_item(terms, term, 1);
    uint32_t count = arity(terms, term) - 2;
    if (!count) { check_template(check, variable, sort, scope); return; }
    TcBinderImage small[16];
    TcBinderImage *image = count <= 8 ? small : calloc(count, 2 * sizeof(*image));
    if (!image) { check->status = TC_DECIDED_NO_MEMORY; return; }
    TcBinderImage *inverse = image + count;
    bool pattern = true;
    for (uint32_t i = 0; i < count; ++i) {
        TcTerm argument = tc_item(terms, term, i + 2);
        image[i] = (TcBinderImage){count - 1 - i, argument};
        if (!pattern) continue;
        TcTerm candidate = scope_instance(check, argument, scope);
        pattern = tc_binder_tag(terms, candidate) == TC_BINDER_INDEX;
        if (!pattern) continue;
        uint32_t index = (uint32_t)tc_value(terms, tc_item(terms, candidate, 1));
        for (uint32_t j = 0; j < i; ++j) pattern &= inverse[j].index != index;
        if (pattern) {
            TcTerm rank = tc_integer(terms, count - 1 - i);
            TcTerm bound = rank ? tc_binding_form(terms, TC_BINDER_INDEX, &rank, 1) : 0;
            if (!bound) { check->status = TC_DECIDED_NO_MEMORY; break; }
            inverse[i] = (TcBinderImage){index, bound};
        }
    }
    for (uint32_t i = 0; i <= count && check->status == TC_DECIDED_ADMITTED; ++i) {
        uint32_t port = i == count ? 0 : i + 1;
        TcTerm observed = port ? template_sort(check, image[i].value, scope) : sort;
        TcTerm abstract = variable_sort(check, variable, count, port);
        if (!abstract && pattern && observed) {
            TcTerm instance = scope_instance(check, observed, scope);
            abstract = substitute_scope(check, instance, inverse, count);
            constrain_sort(check, variable, count, port, abstract);
        }
        TcTerm expected = substitute_scope(check, abstract, image, count);
        if (port) check_template(check, image[i].value, expected, scope);
        else compare_sorts(check, observed, expected, scope);
    }
    if (image != small) free(image);
}

static void check_template(TemplateCheck *check, TcTerm term, TcTerm sort, const TemplateScope *scope) {
    if (check->status != TC_DECIDED_ADMITTED) return;
    const TcTerms *terms = check->terms;
    if (tc_kind(terms, term) == TC_LOCAL) {
        TcTerm instance = scope_instance(check, sort, scope);
        constrain_sort(check, term, 0, 0, substitute_scope(check, instance, NULL, 0));
        return;
    }
    uint32_t fields = arity(terms, term);
    TcBinderTag binding = tc_binder_tag(terms, term);
    if (tc_form_head(terms, term, "@bind")) {
        TcTerm inside;
        if (sort) {
            check->status = tc_block_type(check->terms, sort, term, &inside, NULL);
            if (check->status == TC_DECIDED_ADMITTED)
                check_template(check, tc_item(terms, term, 2), inside, scope);
        }
        return;
    }
    if (tc_variadic_arrow(terms, sort) && binding == TC_BINDER_LAMBDA) {
        check->status = TC_DECIDED_DECLINED;
        return;
    }
    if (binding == TC_BINDER_APPLY) {
        TcTerm function = tc_item(terms, term, 1);
        TcTerm type = template_sort(check, function, scope);
        if (!type && tc_kind(terms, function) == TC_LOCAL) {
            check_contextual_application(check, term, sort, scope);
            return;
        }
        for (uint32_t i = 2; i < fields && check->status == TC_DECIDED_ADMITTED; ++i) {
            TcTerm argument = tc_item(terms, term, i), domain = 0;
            if (type) {
                check->status = tc_function_scope(check->terms, &check->binder, type, argument, &domain, &type);
                if (check->status != TC_DECIDED_ADMITTED) return;
            }
            check_template(check, argument, domain, scope);
        }
        compare_sorts(check, sort, type, scope);
        check_lambda_application(check, term, 2, function, sort, scope, scope);
        return;
    }
    if (binding == TC_SYNTAX) {
        const TcConstructor *constructor = tc_constructor(check->program, fields ? tc_item(terms, term, 0) : term);
        if (constructor && constructor->dependent) {
            check_telescope_template(check, constructor, term, sort, scope);
            return;
        }
    }
    TcTerm known = template_sort(check, term, scope);
    compare_sorts(check, sort, known, scope);
    if (check->status != TC_DECIDED_ADMITTED) return;
    if (binding == TC_BINDER_LAMBDA) {
        TcTerm domain = 0, range = 0;
        TcDecision status = tc_function_scope(check->terms, &check->binder, sort, 0, &domain, &range);
        if (status == TC_DECIDED_NO_MEMORY) { check->status = status; return; }
        TemplateScope binder = {.outer = scope, .sort = domain};
        check_template(check, tc_item(terms, term, 1), range, &binder);
        return;
    }
    if (binding != TC_SYNTAX || !fields || tc_free_name(terms, term)) return;
    TcTerm head = tc_item(terms, term, 0);
    TcTerm element = tc_element_sort(terms, check->program, head);
    const TcCollectionLaw *law = tc_collection_law(check->program->collection, check->program->collections, head);
    for (uint32_t i = 1; i < fields && check->status == TC_DECIDED_ADMITTED; ++i) {
        TcTerm child = tc_item(terms, term, i);
        if ((law || tc_builtin_collection_kind(terms, head)) && arity(terms, child) == 2 &&
            tc_form_head(terms, child, "@rest")) {
            check_template(check, tc_item(terms, child, 1), law ? law->rest : (element ? head : 0), scope);
        } else {
            const TcContextPort *port = element ? NULL : tc_port(check->program, head, i - 1, true);
            check_template(check, child, port ? port->sort : element, scope);
        }
    }
}

static void check_premise_template(TemplateCheck *check, TcTerm goal, const TemplateScope *scope);

static void check_scope_template(TemplateCheck *check, TcTerm sorts, uint32_t i, TcTerm body,
                                 const TemplateScope *scope) {
    if (i >= arity(check->terms, sorts)) {
        check_premise_template(check, body, scope);
        return;
    }
    TemplateScope binder = {.outer = scope, .sort = tc_item(check->terms, sorts, i)};
    check_scope_template(check, sorts, i + 1, tc_item(check->terms, body, 1), &binder);
}

static void check_premise_template(TemplateCheck *check, TcTerm goal, const TemplateScope *scope) {
    if (check->status != TC_DECIDED_ADMITTED) return;
    const TcTerms *terms = check->terms;
    TcTerm annotation = tc_item(terms, goal, 1);
    if (tc_form_head(terms, goal, "scope")) {
        check_scope_template(check, annotation, 1, tc_item(terms, goal, 2), scope);
    } else if (tc_form_head(terms, goal, "each")) {
        check_template(check, tc_item(terms, goal, 2), annotation, scope);
        TemplateScope member = {.outer = scope, .sort = tc_item(terms, annotation, 1)};
        check_premise_template(check, tc_item(terms, tc_item(terms, goal, 3), 1), &member);
    } else if (tc_transition_premise(terms, goal, NULL)) {
        TcTerm source, target;
        if (tc_decode_endpoint_sorts(terms, annotation, &source, &target)) {
            check_template(check, tc_item(terms, goal, 2), source, scope);
            check_template(check, tc_item(terms, goal, 3), target, scope);
        }
    } else if (tc_form_head(terms, goal, "relation")) {
        TcTerm sorts = tc_item(terms, goal, 2);
        for (uint32_t i = 3; i < arity(terms, goal); ++i)
            check_template(check, tc_item(terms, goal, i), tc_item(terms, sorts, i - 2), scope);
    } else if (tc_form_head(terms, goal, "fresh") || tc_form_head(terms, goal, "fresh-literal")) {
        check_template(check, tc_item(terms, goal, 3), annotation, scope);
    }
}

/* A contextual variable uses the same argument telescope in every occurrence.
 * Check declarations before beta reduction can erase an ill-sorted argument.
 * An additional pass propagates sorts learned from later template sites. */
static TcDecision check_contextual_template(TcTerms *terms, const ProgramView *program, const TcStoredRule *rule) {
    if (rule->takes != 1 || rule->makes != 1 || rule->tells || rule->check_count) return TC_DECIDED_DECLINED;
    TemplateCheck check = {.terms = terms, .program = program, .status = TC_DECIDED_ADMITTED};
    const TcTerm *pattern = program->term + rule->terms;
    size_t previous;
    do {
        previous = check.count;
        check_template(&check, pattern[0], rule->sort, NULL);
        check_template(&check, pattern[rule->takes + rule->reads + 2 * rule->tells], rule->target_sort, NULL);
        for (uint32_t i = 0; i < rule->reads; ++i)
            check_premise_template(&check, pattern[rule->takes + i], NULL);
    } while (check.status == TC_DECIDED_ADMITTED && check.count != previous);
    tc_binder_free(check.binder);
    free(check.sort);
    return check.status;
}

TcDecision tc_check_contextual_templates(TcTerms *terms, const ProgramView *program, uint32_t *bad_rule) {
    for (uint32_t i = 0; i < program->rules; ++i) {
        const TcStoredRule *rule = &program->rule[i];
        if (!rule->contextual || !rule->sort) continue;
        TcDecision status = check_contextual_template(terms, program, rule);
        if (status != TC_DECIDED_ADMITTED) { *bad_rule = i; return status; }
    }
    return TC_DECIDED_ADMITTED;
}
