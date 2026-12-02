/* Lower an isolated, pure unary transition judgment to destructive tcalc
 * rules. The argument is the occurrence to consume and the result is the
 * occurrence to publish. rulec checks the signature and patterns first. */
#include "rulec.h"
#include <inttypes.h>

static bool tcalc_identifier(const char *name) {
    if (!isalpha((unsigned char)name[0]) && name[0] != '_') return false;
    for (const unsigned char *p = (const unsigned char *)name + 1; *p; p++) {
        if (!isalnum(*p) && *p != '_' && *p != '-' && *p != '.') return false;
    }
    return true;
}

static bool tcalc_data(const Pat *p) {
    if (p->var >= 0) return true;
    if (p->var != -1) return false;
    const Ctor *c = &ctors[p->ctor];
    if (c->defined || c->lit != LIT_NONE || !tcalc_identifier(c->name)) return false;
    for (int i = 0; i < p->n; i++) {
        if (!tcalc_data(p->k[i])) return false;
    }
    return true;
}

static void tcalc_term(FILE *out, const Pat *p) {
    if (p->var >= 0) {
        fprintf(out, "$v%d", p->var);
        return;
    }
    if (p->n) fputc('(', out);
    fputs(ctors[p->ctor].name, out);
    for (int i = 0; i < p->n; i++) {
        fputc(' ', out);
        tcalc_term(out, p->k[i]);
    }
    if (p->n) fputc(')', out);
}

void emit_tcalc_step(const char *judgment, const char *path) {
    int head = map_get(&ctor_map, judgment);
    if (head < 0 || !ctors[head].defined || ctors[head].arity != 1 ||
        ctors[head].asort[0] != ctors[head].sort || ctors[head].nondet)
        die("--emit-tcalc-step: %s must be a unary, single-valued judgment from a sort to itself", judgment);
    for (int i = 0; i < nrules; i++) {
        const Rule *r = &rules[i];
        if (r->head != head || r->np != 0 || r->lhs->k[0]->var != -1 ||
            !tcalc_identifier(r->label) || !tcalc_data(r->lhs->k[0]) || !tcalc_data(r->rhs))
            die("--emit-tcalc-step: %s requires a constructor-rooted transition with a data result and no premises",
                r->label);
    }

    FILE *out = fopen(path, "w");
    if (!out) die("cannot write %s", path);
    fputs("(tcalc 0.1)\n(step one)\n(store multiset)\n", out);
    for (int i = 0; i < nrules; i++) {
        const Rule *r = &rules[i];
        fprintf(out, "(rule %s (take ", r->label);
        tcalc_term(out, r->lhs->k[0]);
        fputs(") (make ", out);
        tcalc_term(out, r->rhs);
        fputs("))\n", out);
    }
    if (fclose(out) != 0) die("cannot finish writing %s", path);
}

static bool is_data(const Pat *p, const char *name, int arity) {
    return p->var == -1 && p->n == arity && !strcmp(ctors[p->ctor].name, name);
}

static Pat *const *fields(const Pat *p, const char *name, int arity) {
    if (!is_data(p, name, arity)) die("Transform catalogue: expected %s", name);
    return p->k;
}

static uint64_t digits(const char *text, const char **end) {
    if (!isdigit((unsigned char)*text) ||
        (*text == '0' && isdigit((unsigned char)text[1])))
        die("Transform catalogue: expected a canonical number");
    uint64_t value = 0;
    do {
        unsigned digit = (unsigned)(*text++ - '0');
        if (value > (UINT64_MAX - digit) / 10)
            die("Transform catalogue: number outside the rule-file width");
        value = 10 * value + digit;
    } while (isdigit((unsigned char)*text));
    if (end) *end = text;
    else if (*text) die("Transform catalogue: invalid number");
    return value;
}

static uint64_t number(const Pat *p) {
    if (p->var != -1 || p->n || strncmp(ctors[p->ctor].name, "n_", 2))
        die("Transform catalogue: expected a number");
    return digits(ctors[p->ctor].name + 2, NULL);
}

static unsigned hex_digit(unsigned char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    die("Transform catalogue: malformed word");
    return 0;
}

static char *word(const char *encoded) {
    size_t len = strlen(encoded);
    if (len % 2) die("Transform catalogue: malformed word");
    char *bytes = xmalloc(len / 2 + 1);
    for (size_t i = 0; i < len; i += 2) {
        unsigned value = 16 * hex_digit((unsigned char)encoded[i]) + hex_digit((unsigned char)encoded[i + 1]);
        if (!value) die("Transform catalogue: a zero byte has no rule-file spelling");
        bytes[i / 2] = (char)value;
    }
    bytes[len / 2] = 0;
    return bytes;
}

typedef enum { RULE_TEXT, NATIVE_MATCH, NATIVE_MAKE } TemplateTarget;

static void catalogue_template(FILE *out, const Pat *p, TemplateTarget target) {
    static const struct { const char *name, *prefix, *builder; } numeric[] = {
        {"int_", "", NULL}, {"neg_", "-", NULL}, {"local_", "$", NULL},
        {"fresh_", "#", "TC_BINDER_BUILD_FRESH"}, {"var_", "?", NULL},
        {"name_", "@", "TC_BINDER_NAME"}, {"bound_", "^", "TC_BINDER_INDEX"}
    };
    if (p->var != -1) die("Transform catalogue: expected a template");
    const char *tag = ctors[p->ctor].name;
    for (size_t i = 0; i < sizeof numeric / sizeof numeric[0]; i++) {
        size_t len = strlen(numeric[i].name);
        if (strncmp(tag, numeric[i].name, len)) continue;
        if (p->n) die("Transform catalogue: a scalar must have no arguments");
        uint64_t value = digits(tag + len, NULL);
        if ((i == 0 && value > INT64_MAX) ||
            (i == 1 && (!value || value > (uint64_t)INT64_MAX + 1)) ||
            (i > 1 && value > UINT32_MAX))
            die("Transform catalogue: term operand outside the rule-file width");
        if (target == RULE_TEXT) {
            fprintf(out, "%s%" PRIu64, numeric[i].prefix, value);
        } else if (numeric[i].builder) {
            if (i == 3 && target != NATIVE_MAKE)
                die("Transform native target: a fresh name must be a product");
            fprintf(out, "tc_binder_term(t, %s, (TcTerm[]){tc_integer(t, %" PRIu64 ")}, 1)", numeric[i].builder, value);
        } else if (i == 2) {
            fprintf(out, "tc_local(t, %" PRIu64 ")", value);
        } else if (i == 4) {
            die("Transform native target: a closed template has no frame variable");
        } else if (i == 1 && value == (uint64_t)INT64_MAX + 1) {
            fputs("tc_integer(t, INT64_MIN)", out);
        } else {
            fprintf(out, "tc_integer(t, %sINT64_C(%" PRIu64 "))", numeric[i].prefix, value);
        }
        return;
    }
    if (!strncmp(tag, "bytes_", 6)) {
        if (p->n) die("Transform catalogue: a string must have no arguments");
        char *bytes = word(tag + 6);
        if (target == RULE_TEXT) {
            fputc('"', out);
            for (const char *c = bytes; *c; c++) {
                if (*c == '\\' || *c == '"') fputc('\\', out);
                fputc(*c, out);
            }
            fputc('"', out);
        } else {
            fputs("tc_string(t, ", out);
            fput_cstring(out, bytes);
            fprintf(out, ", %zu)", strlen(bytes));
        }
        free(bytes);
        return;
    }
    if (is_data(p, "TcLambda", 1)) {
        if (target == NATIVE_MATCH)
            die("Transform native target: matching under a binder needs a scoped plan");
        fputs(target == RULE_TEXT ? "(lam " : "tc_binder_term(t, TC_BINDER_LAMBDA, (TcTerm[]){", out);
        catalogue_template(out, p->k[0], target);
        fputs(target == RULE_TEXT ? ")" : "}, 1)", out);
        return;
    }
    const char *spelling = NULL;
    if ((*tag != 'a' && *tag != 'h') || digits(tag + 1, &spelling) != (uint64_t)p->n ||
        *spelling != '_')
        die("Transform catalogue: invalid application %s", tag);
    char *decoded = *tag == 'h' ? word(spelling + 1) : NULL;
    const char *head = decoded ? decoded : spelling + 1;
    if (!tcalc_identifier(head) && strcmp(head, "@apply"))
        die("Transform catalogue: %s has no constructor spelling in the rule file", head);
    if (target == RULE_TEXT) {
        if (p->n) fputc('(', out);
        fputs(head, out);
        for (int i = 0; i < p->n; i++) {
            fputc(' ', out);
            catalogue_template(out, p->k[i], target);
        }
        if (p->n) fputc(')', out);
    } else if (!strcmp(head, "@apply")) {
        if (target != NATIVE_MAKE || p->n < 2)
            die("Transform native target: application requires a function and an argument in a product");
        fputs("tc_binder_term(t, TC_BINDER_BUILD_APPLY, (TcTerm[]){", out);
        for (int i = 0; i < p->n; i++) {
            if (i) fputs(", ", out);
            catalogue_template(out, p->k[i], target);
        }
        fprintf(out, "}, %d)", p->n);
    } else {
        if (p->n) fputs("tc_expression(t, (TcTerm[]){", out);
        fputs("tc_symbol(t, ", out);
        fput_cstring(out, head);
        fprintf(out, ", %zu)", strlen(head));
        for (int i = 0; i < p->n; i++) {
            fputs(", ", out);
            catalogue_template(out, p->k[i], target);
        }
        if (p->n) fprintf(out, "}, %d)", p->n + 1);
    }
    free(decoded);
}

static void catalogue_term(FILE *out, const Pat *p) {
    catalogue_template(out, p, RULE_TEXT);
}

static void placement(FILE *out, const Pat *p) {
    Pat *const *data = fields(p, "TcAt", 2);
    uint64_t space = number(data[0]);
    if (space > UINT32_MAX) die("Transform catalogue: space outside the rule-file width");
    fprintf(out, " %" PRIu64 " ", space);
    catalogue_term(out, data[1]);
}

static void pair(FILE *out, const Pat *p) {
    Pat *const *data = fields(p, "TcOperands", 2);
    fputc(' ', out);
    catalogue_term(out, data[0]);
    fputc(' ', out);
    catalogue_term(out, data[1]);
}

static void emit_placed(FILE *out, const Pat *ps, const char *clause) {
    while (!is_data(ps, "TcPlacementsEnd", 0)) {
        Pat *const *entry = fields(ps, "TcPlacementEntry", 2);
        fprintf(out, "\n  (%s", clause);
        placement(out, entry[0]);
        fputc(')', out);
        ps = entry[1];
    }
}

static void emit_pairs(FILE *out, const Pat *ps, const char *clause) {
    while (!is_data(ps, "TcPairsEnd", 0)) {
        Pat *const *entry = fields(ps, "TcPairEntry", 2);
        fprintf(out, "\n  (%s", clause);
        pair(out, entry[0]);
        fputc(')', out);
        ps = entry[1];
    }
}

static void emit_guard(FILE *out, const Pat *guard) {
    static const struct { const char *constructor, *clause; } comparisons[] = {
        {"TcGuardEq", "eq"}, {"TcGuardDiff", "diff"}, {"TcGuardLt", "lt"}, {"TcGuardLe", "le"}
    };
    for (size_t i = 0; i < sizeof comparisons / sizeof comparisons[0]; ++i) {
        if (!is_data(guard, comparisons[i].constructor, 1)) continue;
        fputs(comparisons[i].clause, out);
        pair(out, guard->k[0]);
        return;
    }
    if (is_data(guard, "TcGuardAny", 1) || is_data(guard, "TcGuardNone", 1)) {
        fputs(is_data(guard, "TcGuardAny", 1) ? "any" : "none", out);
        placement(out, guard->k[0]);
    } else if (is_data(guard, "TcGuardCount", 2)) {
        Pat *const *p = fields(guard->k[0], "TcAt", 2);
        if (number(p[0]) > UINT32_MAX) die("Transform catalogue: space outside the rule-file width");
        fprintf(out, "count %" PRIu64 " %" PRIu64 " ", number(p[0]), number(guard->k[1]));
        catalogue_term(out, p[1]);
    } else {
        die("Transform catalogue: this guard has no rule-file spelling");
    }
}

static void catalogue_row(FILE *out, const Rule *row) {
    if (row->nv || row->np || !tcalc_identifier(row->label) || !is_data(row->lhs, "TcRuleEntry", 0))
        die("Transform catalogue: malformed entry %s", row->label);
    if (is_data(row->rhs, "TcLinearRuleV1", 3)) {
        Pat *const *r = row->rhs->k;
        uint64_t locals = number(r[0]);
        if (locals > UINT32_MAX) die("Transform catalogue: local count outside the rule-file width");
        fprintf(out, "(rule %s (locals %" PRIu64 ") (fresh 0)\n  (take 0 ", row->label, locals);
        catalogue_term(out, r[1]);
        fputs(")\n  (make 0 ", out);
        catalogue_term(out, r[2]);
        fputs("))\n", out);
        return;
    }
    Pat *const *r = fields(row->rhs, "TcCatalogueRuleV1", 9);
    if (!is_data(r[8], "TcAfterTells", 0))
        die("Transform catalogue: %s uses a guard cut the rule file cannot express", row->label);
    if (number(r[0]) > UINT32_MAX || number(r[1]) > UINT32_MAX)
        die("Transform catalogue: %s has a local or fresh count outside the rule-file width", row->label);
    fprintf(out, "(rule %s (locals %" PRIu64 ") (fresh %" PRIu64 ")", row->label, number(r[0]), number(r[1]));
    emit_placed(out, r[2], "take");
    emit_placed(out, r[3], "read");
    const Pat *makes = r[4];
    while (!is_data(makes, "TcProductsEnd", 0)) {
        Pat *const *entry = fields(makes, "TcProductEntry", 2);
        Pat *const *m = fields(entry[0], "TcProductAt", 3);
        if (number(m[2]) || number(m[0]) > UINT32_MAX)
            die("Transform catalogue: %s has a product the rule file cannot express", row->label);
        fprintf(out, "\n  (make %" PRIu64 " ", number(m[0]));
        catalogue_term(out, m[1]);
        fputc(')', out);
        makes = entry[1];
    }
    emit_pairs(out, r[5], "tell");
    emit_pairs(out, r[6], "apart");
    const Pat *guards = r[7];
    while (!is_data(guards, "TcGuardsEnd", 0)) {
        Pat *const *entry = fields(guards, "TcGuardEntry", 2);
        fputs("\n  (check ", out);
        emit_guard(out, entry[0]);
        fputc(')', out);
        guards = entry[1];
    }
    fputs(")\n", out);
}

static void check_labels(void) {
    Map names = {0};
    for (int i = 0; i < nrules; i++) {
        if (map_get(&names, rules[i].label) >= 0)
            die("Transform catalogue: duplicate name %s", rules[i].label);
        map_put(&names, rules[i].label, i);
    }
    free(names.keys);
    free(names.vals);
}

static void write_catalogue(const char *path, char *data, size_t size) {
    FILE *out = fopen(path, "w");
    if (!out) die("cannot write %s", path);
    bool written = fwrite(data, 1, size, out) == size;
    free(data);
    if (fclose(out) != 0 || !written) die("cannot finish writing %s", path);
}

void emit_tcalc_catalogue(const char *path) {
    check_labels();
    char *data = NULL;
    size_t size = 0;
    FILE *buffer = open_memstream(&data, &size);
    if (!buffer) die("Transform catalogue: out of memory");
    fprintf(buffer, "(tcalc-rules 1 %d)\n", nrules);
    for (int i = 0; i < nrules; i++) {
        fputc('\n', buffer);
        catalogue_row(buffer, &rules[i]);
    }
    if (fclose(buffer) != 0) die("Transform catalogue: could not render the rules");
    write_catalogue(path, data, size);
}

static void native_place(FILE *o, uint64_t space, const Pat *t, TemplateTarget target) {
    if (space > UINT32_MAX) die("Transform native target: space out of range");
    fprintf(o, "tc_compiled_placement(s, %" PRIu64 ", ", space);
    catalogue_template(o, t, target);
    fputc(')', o);
}

static unsigned native_places(FILE *o, const Pat *ps, const char *kind, const char *empty,
                              const char *cons, const char *entry, bool makes) {
    unsigned count = 0;
    if (is_data(ps, empty, 0)) return 0;
    fprintf(o, ".%s = (TcTerm[]){", kind);
    while (!is_data(ps, empty, 0)) {
        Pat *const *row = fields(ps, cons, 2);
        Pat *const *port = fields(row[0], entry, makes ? 3 : 2);
        if (makes && number(port[2])) die("Transform native target: a stored schema needs a scoped plan");
        if (count) fputs(", ", o);
        native_place(o, number(port[0]), port[1], makes ? NATIVE_MAKE : NATIVE_MATCH);
        ++count;
        ps = row[1];
    }
    fputs("}, ", o);
    return count;
}

static unsigned native_checks(FILE *o, const Pat *checks) {
    if (is_data(checks, "TcGuardsEnd", 0)) return 0;
    unsigned count = 0;
    fputs(".check = (TcCheck[]){", o);
    while (!is_data(checks, "TcGuardsEnd", 0)) {
        Pat *const *row = fields(checks, "TcGuardEntry", 2);
        const Pat *check = row[0];
        if (count) fputs(", ", o);
        if (is_data(check, "TcGuardDiff", 1) || is_data(check, "TcGuardEq", 1)) {
            const char *kind = is_data(check, "TcGuardEq", 1) ? "TC_CHECK_EQUAL" : "TC_CHECK_DIFFERENT";
            Pat *const *pair = fields(check->k[0], "TcOperands", 2);
            fprintf(o, "{%s, ", kind);
            catalogue_template(o, pair[0], NATIVE_MATCH);
            fputs(", ", o);
            catalogue_template(o, pair[1], NATIVE_MATCH);
            fputs(", 0}", o);
        } else if (is_data(check, "TcGuardNone", 1)) {
            Pat *const *port = fields(check->k[0], "TcAt", 2);
            fputs("{TC_CHECK_ABSENT, ", o);
            native_place(o, number(port[0]), port[1], NATIVE_MATCH);
            fputs(", 0, 0}", o);
        } else {
            die("Transform native target: unsupported guard");
        }
        ++count;
        checks = row[1];
    }
    fputs("}, ", o);
    return count;
}

static void native_row(FILE *o, const Rule *row) {
    if (row->nv || row->np || !is_data(row->lhs, "TcRuleEntry", 0))
        die("Transform native target: invalid catalogue entry %s", row->label);
    bool linear = is_data(row->rhs, "TcLinearRuleV1", 3);
    Pat *const *r = fields(row->rhs, linear ? "TcLinearRuleV1" : "TcCatalogueRuleV1", linear ? 3 : 9);
    uint64_t locals = number(r[0]), fresh = linear ? 0 : number(r[1]);
    if (locals > UINT32_MAX || fresh > UINT32_MAX)
        die("Transform native target: excessive slot count");
    fputs("    if (!tc_compiled_rule(s, &(TcRule){.name = ", o);
    fput_cstring(o, row->label);
    fprintf(o, ", .locals = %" PRIu64 ", .quantified_guards = true, ", locals);
    bool before = false;
    if (linear) {
        fputs(".takes = 1, .take = (TcTerm[]){", o);
        native_place(o, 0, r[1], NATIVE_MATCH);
        fputs("}, .makes = 1, .make = (TcTerm[]){", o);
        native_place(o, 0, r[2], NATIVE_MAKE);
        fputs("}, ", o);
    } else {
        if (!is_data(r[5], "TcPairsEnd", 0) || !is_data(r[6], "TcPairsEnd", 0))
            die("Transform native target: persistent equation updates need a symbolic plan");
        unsigned take = native_places(o, r[2], "take", "TcPlacementsEnd", "TcPlacementEntry", "TcAt", false);
        unsigned read = native_places(o, r[3], "read", "TcPlacementsEnd", "TcPlacementEntry", "TcAt", false);
        unsigned make = native_places(o, r[4], "make", "TcProductsEnd", "TcProductEntry", "TcProductAt", true);
        unsigned checks = native_checks(o, r[7]);
        fprintf(o, ".takes = %u, .reads = %u, .makes = %u, .checks = %u, ", take, read, make, checks);
        before = is_data(r[8], "TcBeforeTells", 0);
        if (!before) (void)fields(r[8], "TcAfterTells", 0);
    }
    fprintf(o, "}, %s, %" PRIu64 ")) return false;\n", before ? "TC_ASK_BEFORE_TELLS" : "TC_ASK_AFTER_TELLS", fresh);
}

void emit_tcalc_native(const char *entry, const char *path) {
    if (!tcalc_identifier(entry) || strpbrk(entry, "-."))
        die("Transform native target: invalid C entry name");
    check_labels();
    char *data = NULL;
    size_t size = 0;
    FILE *o = open_memstream(&data, &size);
    if (!o) die("Transform native target: out of memory");
    fprintf(o, "#include \"tcalc_compiled.h\"\n\nbool %s(TcCompiled *s) {\n"
               "    TcTerms *t = tc_compiled_terms(s);\n", entry);
    for (int i = 0; i < nrules; i++) native_row(o, &rules[i]);
    fputs("    return tc_compiled_seal(s);\n}\n", o);
    if (fclose(o) != 0) die("Transform native target: could not render the program");
    write_catalogue(path, data, size);
}
