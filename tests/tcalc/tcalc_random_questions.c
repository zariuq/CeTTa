/* tcalc_random_questions SEED EVENTS THEORY OTHER EXTRA QUESTIONS [fresh]
 *
 * Puts the questions of a file, one per line, to a theory. First each is asked alone: a new term table,
 * the theory read once, one question with one limit of work. Then all of them are asked in a random order
 * and repeatedly in one long session: THEORY and OTHER are two programs on one table, numbers of terms
 * are collected and given out again between questions, and half way the declarations of EXTRA are added to
 * THEORY. Every answer must be the one that was given alone. The amount of work may be another one, and a
 * search may then reach its limit in one of the two only. What it has listed before is then in the other answer.
 *
 * Prints the answers given alone (two cores can be compared by them) and a line HISTORY for every answer
 * of the session that is another one. With "fresh" the session is left out.
 *
 * A question is a goal in the notation of a program, or
 *   (state T)         the successors of a state that is one atom, and each rule at each place
 *   (normal T)        the normal form under the value laws, as a value and as a made term
 *   (formed SORT T)   the sort check                                                              */
#define _GNU_SOURCE
#include "tcalc_collection.h"
#include "tcalc_context.h"
#include "tcalc_formation.h"
#include "tcalc_pool.h"
#include "tcalc_syntax.h"

#include <assert.h>
#include <stdlib.h>
#include <string.h>

enum { CUTS = 4, LIMIT = 6000 };

typedef struct { TcTerms *terms; TcProgram *program; } Theory;

static uint64_t state;
static uint64_t draw(uint64_t below) {
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return below ? state % below : 0;
}

static char *read_file(const char *path) {
    FILE *in = fopen(path, "rb");
    if (!in) { perror(path); exit(2); }
    char *text = NULL;
    size_t size = 0;
    FILE *out = open_memstream(&text, &size);
    for (int c; (c = fgetc(in)) != EOF;) fputc(c, out);
    fclose(in);
    fclose(out);
    return text;
}

static char *joined(const char *a, const char *b) {
    char *text = NULL;
    if (asprintf(&text, "%s\n%s\n", a, b) < 0) exit(1);
    return text;
}

static TcProgram *read_program(TcTerms *terms, const char *text, TcDeclarations *d, FILE *out) {
    TcSyntaxError error = {0};
    memset(d, 0, sizeof *d);
    TcProgram *program = tc_read_program(terms, text, strlen(text), d, &error);
    if (!program && out) fprintf(out, "not read: %zu:%zu: %s\n", error.line, error.column, error.message);
    return program;
}

/* The core compares terms in another way, at another charge, from the first binder that a table ever holds.
 * With a binder in every table the amounts of work can be compared. */
static TcTerms *new_table(void) {
    TcTerms *terms = tc_terms_new();
    TcDeclarations d;
    tc_program_free(read_program(terms, "(native-binder lam) (put (x. x))", &d, NULL));
    free(d.region);
    return terms;
}

static const char *verdict(TcDecision status) {
    switch (status) {
    case TC_DECIDED_ADMITTED: return "yes";
    case TC_DECIDED_DECLINED: return "no";
    case TC_DECIDED_INTERRUPTED: return "unfinished";
    default: return "failed";
    }
}

/* Every rule at every place of a term, down to a depth. */
static void contract_all(const Theory *t, const TcInterpretation *how, TcTerm root, TcTerm part, uint32_t *port,
                         size_t depth, FILE *out) {
    for (uint32_t rule = 0; rule < tc_program_rules(t->program); ++rule) {
        TcTerm result = 0;
        uint64_t remaining = how->budget;
        TcDecision status = tc_contract_at(t->program, rule, how, root, port, depth, &result, &remaining);
        if (status == TC_DECIDED_DECLINED) continue; /* a line that is missing says so */
        fprintf(out, " at");
        for (size_t i = 0; i < depth; ++i) fprintf(out, ".%u", port[i]);
        fprintf(out, " rule %u: %s %llu ", rule, verdict(status), (unsigned long long)(how->budget - remaining));
        if (result) tc_print(t->terms, result, out);
        fputc('\n', out);
    }
    if (depth == 2 || tc_kind(t->terms, part) != TC_EXPRESSION) return;
    for (uint32_t i = 1; i < tc_length(t->terms, part); ++i) {
        port[depth] = i - 1;
        contract_all(t, how, root, tc_item(t->terms, part, i), port, depth + 1, out);
    }
}

static uint64_t answer_state(const Theory *t, const TcInterpretation *how, TcTerm atom, FILE *out) {
    TcOutcomes *moves = tc_successors(t->program, how, &atom, 1);
    if (!moves) { fputs("no answer\n", out); return 0; }
    fprintf(out, "(states %zu finished %d work %llu)\n", tc_outcomes_count(moves), tc_outcomes_finished(moves),
            (unsigned long long)tc_outcomes_states(moves));
    for (size_t i = 0; i < tc_outcomes_count(moves); ++i) {
        size_t count;
        const TcTerm *item = tc_outcome_atoms(moves, i, &count);
        for (size_t j = 0; j < count; ++j) { fputc(' ', out); tc_print(t->terms, item[j], out); }
        fputc('\n', out);
    }
    tc_outcomes_free(moves);
    uint32_t port[2];
    contract_all(t, how, atom, atom, port, 0, out);
    return 40;
}

/* As the command line answers the goal of a program. */
static uint64_t answer_goal(const Theory *t, const TcDeclarations *d, TcInterpretation how, FILE *out) {
    uint64_t remaining = how.budget;
    TcGoal goal = d->goal;
    how.presentations = d->presentations;
    bool canonical = !goal.step && !goal.target && !d->proof_claim, checking = goal.witness || d->proof_claim;
    ProgramView program = tc_program_view(t->program);
    program.proof_assumptions = d->proof_assumptions;
    program.proof_rank = d->proof_rank;
    program.proof_occurrences = d->proof_occurrences;
    program.proof_selections = d->proof_selections;
    program.proof_constructors = d->proof_constructors;
    if (!checking) program.proof_suggestions = d->proof_suggestions;
    program.binding_free = !tc_program_has_binding(t->program) && !tc_has_binding(t->terms, goal.source) &&
        !tc_has_binding(t->terms, goal.target) && !tc_has_binding(t->terms, goal.witness) &&
        !tc_has_binding(t->terms, d->proof_claim) && !tc_has_binding(t->terms, program.proof_suggestions) &&
        !tc_has_binding(t->terms, program.proof_assumptions);
    TcDecision status;
    if (d->proof_claim) {
        TcTerm reading = 0;
        status = tc_check_proof_claim(t->terms, &program, &how, d->proof_claim, &remaining,
                                      d->check_proof ? NULL : &reading, d->shared_proof_reading);
        if (status == TC_DECIDED_ADMITTED && !d->check_proof) tc_print(t->terms, reading, out);
    } else status = tc_prove_in_view(t->terms, &program, &how, goal, &remaining, out);
    tc_print_goal_status(out, goal, program.proof_assumptions != 0, canonical, verdict(status),
                         how.budget - remaining);
    return how.budget - remaining;
}

/* The question is read as a program of its own on the table of the theory. */
static uint64_t answer(const Theory *t, const char *source, const char *question, uint64_t budget, FILE *out) {
    TcInterpretation how = {.step = TC_STEP_ONE, .ask = TC_ASK_AFTER_TELLS, .store = TC_STORE_MULTISET,
                            .matches = TC_MATCHES_SYMMETRIC, .backend = TC_BACKEND_C, .observe = TC_OBSERVE_OUTCOMES,
                            .budget = budget};
    bool of_term = !strncmp(question, "(state ", 7) || !strncmp(question, "(normal ", 8) ||
                   !strncmp(question, "(formed ", 8);
    TcDeclarations d;
    uint64_t used = 0;
    if (of_term) {
        char *text = joined("(native-binder lam)", question);
        TcProgram *asked = read_program(t->terms, text, &d, out);
        free(text);
        if (!asked) return 0;
        size_t count;
        TcTerm form = tc_program_atoms(asked, &count)[0];
        TcTerm term = tc_item(t->terms, form, tc_length(t->terms, form) - 1);
        ProgramView view = tc_program_view(t->program);
        if (question[1] == 's') used = answer_state(t, &how, term, out);
        else if (question[1] == 'n') {
            for (int splice = 0; splice < 2; ++splice) {
                TcTerm value = 0;
                uint64_t remaining = budget;
                TcDecision status = tc_normalize_value(t->terms, term, splice, &view, &value, &remaining);
                fprintf(out, "(normal %s %llu ", verdict(status), (unsigned long long)(budget - remaining));
                if (status == TC_DECIDED_ADMITTED) tc_print(t->terms, value, out);
                fputs(")\n", out);
                used = budget - remaining;
            }
        } else {
            uint64_t remaining = budget;
            TcDecision status = tc_formed_at(t->terms, &view, term, tc_item(t->terms, form, 1), &remaining);
            used = budget - remaining;
            fprintf(out, "(formed %s %llu)\n", verdict(status), (unsigned long long)used);
        }
        tc_program_free(asked);
        free(d.region);
        return used;
    }
    char *text = joined(source, question);
    TcProgram *asked = read_program(t->terms, text, &d, out);
    free(text);
    if (!asked) return 0;
    if (d.goal.sort || d.proof_claim) used = answer_goal(t, &d, how, out);
    else fputs("not a goal\n", out);
    tc_program_free(asked);
    tc_judgments_free(d.judgments);
    free(d.region);
    return used;
}

/* An answer without its amounts of work. Members of a collection are met in the order of their numbers, and a
 * session has given out other numbers than a new table. */
static char *without_work(const char *text) {
    static const char *const words[] = {"work ", "yes ", "no ", "unfinished "};
    char *copy = strdup(text), *to = copy;
    if (!copy) exit(1);
    for (const char *from = text; *from;) {
        size_t length = 0;
        for (size_t i = 0; i < sizeof words / sizeof *words && !length; ++i)
            if (!strncmp(from, words[i], strlen(words[i]))) length = strlen(words[i]);
        if (!length) { *to++ = *from++; continue; }
        memmove(to, from, length);
        to += length;
        from += length;
        while (*from >= '0' && *from <= '9') ++from;
    }
    *to = 0;
    return copy;
}

static bool is_open(const char *line) { return strstr(line, "unfinished") || strstr(line, "finished 0"); }

/* The lines of an answer. Those about a rule at a place come last, and each of them ends after its verdict. */
typedef struct { char **line; size_t count, rules; bool open; } Lines;

static Lines lines_of(char *text) {
    Lines l = {.line = calloc(strlen(text) + 1, sizeof *l.line)};
    if (!l.line) exit(1);
    for (char *c = strtok(text, "\n"); c; c = strtok(NULL, "\n")) l.line[l.count++] = c;
    while (l.rules < l.count && strncmp(l.line[l.rules], " at", 3)) l.open |= is_open(l.line[l.rules++]);
    return l;
}

static bool has_line(Lines l, const char *line) {
    for (size_t i = 0; i < l.rules; ++i) if (!strcmp(l.line[i], line)) return true;
    return false;
}

/* What is said in an open answer before its limit is said in the other one. */
static bool within(Lines open, Lines other) {
    for (size_t i = 0; i < open.rules; ++i)
        if (!is_open(open.line[i]) && !has_line(other, open.line[i])) return false;
    return true;
}

static const char *about_same_rule(Lines l, const char *line) {
    size_t length = strcspn(line, ":");
    for (size_t i = l.rules; i < l.count; ++i) if (!strncmp(l.line[i], line, length + 1)) return l.line[i];
    return "";
}

static bool rules_agree(Lines a, Lines b) {
    for (size_t i = a.rules; i < a.count; ++i) {
        const char *other = about_same_rule(b, a.line[i]);
        if (strcmp(a.line[i], other) && !is_open(a.line[i]) && !is_open(other)) return false;
    }
    return true;
}

/* Two answers to a question with the same limit. They may differ in what one of them has left open. */
static bool agree(char *here, char *there) {
    Lines a = lines_of(here), b = lines_of(there);
    bool same = a.open || b.open ? (!a.open || b.open || within(a, b)) && (!b.open || a.open || within(b, a)) :
                a.rules == b.rules && within(a, b) && within(b, a);
    same = same && rules_agree(a, b) && rules_agree(b, a);
    free(a.line);
    free(b.line);
    return same;
}

static char *alone(const char *source, const char *question, uint64_t budget, uint64_t *used) {
    char *text = NULL;
    size_t size = 0;
    FILE *out = open_memstream(&text, &size);
    TcDeclarations d;
    Theory t = {.terms = new_table()};
    t.program = read_program(t.terms, source, &d, out);
    *used = t.program ? answer(&t, source, question, budget, out) : 0;
    if (t.program) { tc_program_free(t.program); tc_judgments_free(d.judgments); free(d.region); }
    tc_terms_free(t.terms);
    fclose(out);
    return text;
}

int main(int argc, char **argv) {
    if (argc < 7) return 2;
    state = strtoull(argv[1], NULL, 10) * UINT64_C(0x9e3779b97f4a7c15) + 1;
    size_t events = strtoull(argv[2], NULL, 10);
    char *source[3] = {read_file(argv[3]), read_file(argv[4]), NULL}, *extra = read_file(argv[5]);
    source[2] = joined(source[0], extra);
    char *questions = read_file(argv[6]);
    size_t count = 0;
    for (char *c = questions; *c; ++c) count += *c == '\n';
    char **question = calloc(count + 1, sizeof *question);
    count = 0;
    for (char *line = strtok(questions, "\n"); line; line = strtok(NULL, "\n")) question[count++] = line;
    TcDeclarations d;
    for (int k = 0; k < 3; ++k) {   /* a theory that is not read is no test */
        TcTerms *terms = tc_terms_new();
        TcProgram *program = read_program(terms, source[k], &d, stdout);
        if (!program) { printf("theory %d is not read\n", k); return 3; }
        tc_program_free(program);
        tc_judgments_free(d.judgments);
        free(d.region);
        tc_terms_free(terms);
    }
    char *(*reply)[CUTS] = calloc(3 * count, sizeof *reply);
    uint64_t (*budget)[CUTS] = calloc(3 * count, sizeof *budget);
    for (size_t k = 0; k < 3; ++k)
        for (size_t q = 0; q < count; ++q) {
            uint64_t used = 0, ignored;
            for (int cut = 0; cut < CUTS; ++cut) {
                budget[k * count + q][cut] = cut ? draw(used + 1) : LIMIT;
                reply[k * count + q][cut] = alone(source[k], question[q], budget[k * count + q][cut],
                                                  cut ? &ignored : &used);
                printf("theory %zu question %zu limit %llu: %s\n%s", k, q,
                       (unsigned long long)budget[k * count + q][cut], question[q], reply[k * count + q][cut]);
            }
        }
    if (argc > 7) return 0;

    Theory t = {.terms = new_table()}, other = {.terms = t.terms};
    t.program = read_program(t.terms, source[0], &d, stdout);
    tc_judgments_free(d.judgments);
    free(d.region);
    other.program = read_program(t.terms, source[1], &d, stdout);
    tc_judgments_free(d.judgments);
    free(d.region);
    TcProgram *more = read_program(t.terms, source[2], &d, stdout);
    tc_judgments_free(d.judgments);
    free(d.region);
    size_t pinned = tc_terms_extent(t.terms), compared = 0, different = 0, limits = 0, collected = 0;
    size_t first = 0;
    for (size_t event = 0; event < events && count; ++event) {
        if (event == events / 2) {
            ProgramView view = tc_program_view(more);
            for (size_t i = 0; i < view.constructors; ++i)
                assert(tc_program_add_constructor(t.program, view.constructor[i]) == TC_DECIDED_ADMITTED);
            for (size_t i = 0; i < view.ports; ++i)
                assert(tc_program_add_context_port(t.program, view.port[i]) == TC_DECIDED_ADMITTED);
            for (size_t i = 0; i < view.collections; ++i)
                assert(tc_program_add_collection_law(t.program, view.collection[i]) == TC_DECIDED_ADMITTED);
            first = 2;
        }
        if (!draw(6)) { assert(tc_terms_collect(t.terms, pinned, NULL, 0)); ++collected; }
        size_t k = draw(3) ? first : 1, q = draw(count);
        int cut = draw(2) ? 0 : (int)draw(CUTS);
        char *text = NULL;
        size_t size = 0;
        FILE *out = open_memstream(&text, &size);
        answer(k == 1 ? &other : &t, source[k], question[q], budget[k * count + q][cut], out);
        fclose(out);
        ++compared;
        char *here = without_work(text), *there = without_work(reply[k * count + q][cut]);
        bool same = !strcmp(here, there), limited = !same && agree(here, there);
        free(here);
        free(there);
        if (limited) ++limits;
        else if (!same) {
            ++different;
            printf("HISTORY event %zu theory %zu question %zu limit %llu: %s\n alone:\n%s session:\n%s", event, k, q,
                   (unsigned long long)budget[k * count + q][cut], question[q], reply[k * count + q][cut], text);
        }
        free(text);
    }
    printf("session: %zu answers compared, %zu different, %zu at the limit in one of the two, %zu collections of the table\n",
           compared, different, limits, collected);
    tc_program_free(more);
    tc_program_free(other.program);
    tc_program_free(t.program);
    tc_terms_free(t.terms);
    for (size_t i = 0; i < 3 * count; ++i) for (int cut = 0; cut < CUTS; ++cut) free(reply[i][cut]);
    free(reply);
    free(budget);
    free(question);
    free(questions);
    free(extra);
    for (int k = 0; k < 3; ++k) free(source[k]);
    return different ? 1 : 0;
}
