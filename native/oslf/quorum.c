/* A family is a finite sort of quorums, a finite sort of voters, and
 * membership edges between them. Each pair needs f+1 different common
 * voters to have an honest one left after at most f voters equivocate. */
#define _POSIX_C_SOURCE 200809L
#include "evidence.h"
#include "evidence_io.h"
#include "internal.h"
#include "language.h"
#include <stdlib.h>

typedef struct {
    Oslf *language;
    size_t groups, voters, links, faults;
    const char **group, **voter;
    struct Edge { size_t group, voter; } *edge;
    size_t *member; /* declaration number plus one, zero for non-members */
    size_t minimum, left, right;
} Family;

typedef struct { size_t voter, first, second, gap; } Witness;

static const char *endpoint(Oslf *o, CeTree *term) {
    if (!ce_tree_label(&o->grammar, term, "PConst") &&
        !(ce_tree_label(&o->grammar, term, "PCall") && !term->children[1]->len)) return NULL;
    CeText spelling = term->children[0]->spelling, name;
    size_t offset = 0;
    if (!ce_quoted_value(&o->arena, spelling, &offset, &name, &o->error) ||
        offset != spelling.len || memchr(name.data, 0, name.len)) return NULL;
    return (char *)name.data;
}

static size_t index_of(const char **items, size_t count, const char *name) {
    size_t index = 0;
    while (index < count && !same(items[index], name)) ++index;
    return index;
}

static size_t member(const Family *family, size_t group, size_t voter) {
    return family->member[group * family->voters + voter];
}

static bool family_read(Family *family, Oslf *o, size_t faults) {
    Theory *theory = &o->guest;
    if (theory->nsorts != 2 || !theory->nrules || theory->nequations ||
        theory->rules[0].nforms || same(theory->rules[0].from, theory->rules[0].to))
        return ce_error(&o->error, 0, "expected two finite sorts and membership steps from one to the other");
    family->language = o;
    family->faults = faults;
    family->links = theory->nrules;
    family->group = ce_alloc(&o->arena, theory->nterms * sizeof(*family->group));
    family->voter = ce_alloc(&o->arena, theory->nterms * sizeof(*family->voter));
    for (size_t i = 0; i < theory->nterms; ++i) {
        const Constructor *c = &theory->terms[i];
        if (c->arity || c->element)
            return ce_error(&o->error, 0, "membership domains require nullary constructors");
        if (same(c->sort, theory->rules[0].from)) family->group[family->groups++] = c->name;
        else family->voter[family->voters++] = c->name;
    }
    if (!family->groups || !family->voters || faults > family->voters ||
        family->groups > SIZE_MAX / sizeof(size_t) / family->voters)
        return ce_error(&o->error, 0, "invalid family size or fault allowance");
    family->member = ce_alloc(&o->arena, family->groups * family->voters * sizeof(size_t));
    family->edge = ce_alloc(&o->arena, family->links * sizeof(*family->edge));
    for (size_t i = 0; i < family->links; ++i) {
        const Rule *r = &theory->rules[i];
        CeTree *target = r->declaration->children[r->declaration->len-1];
        size_t g = index_of(family->group, family->groups, endpoint(o, r->source));
        size_t v = index_of(family->voter, family->voters, endpoint(o, target));
        if (r->conditional || r->context || r->equation || g == family->groups || v == family->voters)
            return ce_error(&o->error, r->declaration->offset, "expected a direct ground membership step");
        family->edge[i] = (struct Edge){ g, v };
        /* Two derivations of one membership give one voter. */
        if (!member(family, g, v)) family->member[g * family->voters + v] = i + 1;
    }
    family->minimum = family->voters + 1;
    for (size_t i = 0; i < family->groups; ++i) for (size_t j = i; j < family->groups; ++j) {
        size_t count = 0;
        for (size_t v = 0; v < family->voters; ++v)
            count += member(family, i, v) && member(family, j, v);
        if (count < family->minimum) {
            family->minimum = count;
            family->left = i;
            family->right = j;
        }
    }
    return true;
}

static void names(FILE *out, const char **items, size_t count) {
    fputc('[', out);
    for (size_t i = 0; i < count; ++i) {
        if (i) fputc(',', out);
        oslf_json(out, items[i]);
    }
    fputc(']', out);
}

static void family_header(FILE *out, const Family *family) {
    const Theory *t = &family->language->guest;
    fputs("{\"format\":\"oslf-quorum/1\",\"theory\":", out);
    oslf_json(out, t->name);
    fputs(",\"quorums\":", out);
    names(out, family->group, family->groups);
    fputs(",\"voters\":", out);
    names(out, family->voter, family->voters);
    fputs(",\"membership\":[", out);
    for (size_t i = 0; i < family->links; ++i) {
        const struct Edge *e = &family->edge[i];
        fprintf(out, "%s[%zu,%zu,", i ? "," : "", e->group, e->voter);
        oslf_json(out, t->rules[i].name);
        fputc(']', out);
    }
    fprintf(out, "],\"faults\":%zu,\"required_shared_voters\":%zu,"
                 "\"assumption\":\"each nonfaulty voter supports at most one competing decision\","
                 "\"claim\":\"all quorum pairs intersect in more voters than the fault allowance\","
                 "\"answer\":\"%s\",\"minimum_intersection\":%zu,"
                 "\"minimum_pair\":[%zu,%zu],"
                 "\"witness_fields\":[\"voter\",\"left_edge\",\"right_edge\",\"voter_gap\"],"
                 "\"witnesses\":",
            family->faults, family->faults + 1,
            family->minimum > family->faults ? "established" : "refuted",
            family->minimum, family->left, family->right);
}

/* Read choices only. Relay checks their membership, strict order and count. */
static bool read_witnesses(const Family *f, OslfEvidence *source, Witness *row, size_t *count) {
    if (!evidence_char(source, '[')) return false;
    *count = 0;
    while (!evidence_char(source, ']')) {
        if (*count == f->voters || (*count && !evidence_char(source, ','))) return false;
        Witness *w = &row[(*count)++];
        if (!evidence_char(source, '[') || !evidence_nat(source, &w->voter) ||
            !evidence_char(source, ',') || !evidence_nat(source, &w->first) ||
            !evidence_char(source, ',') || !evidence_nat(source, &w->second) ||
            !evidence_char(source, ',') || !evidence_nat(source, &w->gap) ||
            !evidence_char(source, ']') || w->voter >= f->voters ||
            w->first >= f->links || w->second >= f->links || w->gap >= f->voters) return false;
    }
    return true;
}

static size_t choose(const Family *f, size_t i, size_t j, Witness *row) {
    size_t n = 0;
    for (size_t v = 0; v < f->voters && n <= f->faults; ++v) {
        size_t first = member(f, i, v), second = member(f, j, v);
        if (first && second) {
            size_t lower = n ? row[n-1].voter + 1 : 0;
            row[n++] = (Witness){ v, first-1, second-1, v-lower };
        }
    }
    return n;
}

static void emit_json(FILE *out, const Family *f, Witness *row) {
    family_header(out, f);
    fputc('[', out);
    for (size_t i = 0; i < f->groups; ++i) {
        if (i) fputc(',', out);
        fputc('[', out);
        for (size_t j = 0; j < f->groups; ++j) {
            if (j) fputc(',', out);
            fputc('[', out);
            size_t n = choose(f, i, j, row);
            for (size_t k = 0; k < n; ++k)
                fprintf(out, "%s[%zu,%zu,%zu,%zu]", k ? "," : "", row[k].voter,
                        row[k].first, row[k].second, row[k].gap);
            fputc(']', out);
        }
        fputc(']', out);
    }
    fputs("]}\n", out);
}

/* The constructors come exclusively from the module. The evidence cannot
 * introduce a voter, a pair, an edge or a proof of strict inequality.
 * The ordinal is the voter index in the declaration, starting at zero. */
static void relay_signature(FILE *out, const Family *f) {
    fputs("(: Voter (Inductive 0 (Sort 0) (Constructors", out);
    for (size_t v = 0; v < f->voters; ++v) fprintf(out, " (v%zu Voter)", v);
    fputs(")))\n(: Quorum (Inductive 0 (Sort 0) (Constructors", out);
    for (size_t i = 0; i < f->groups; ++i) fprintf(out, " (q%zu Quorum)", i);
    fputs(")))\n(: Member (Inductive 0 (Pi q Quorum (Pi v Voter (Sort 0))) (Constructors\n", out);
    for (size_t i = 0; i < f->links; ++i)
        fprintf(out, "  (m%zu (Member q%zu v%zu))\n", i, f->edge[i].group, f->edge[i].voter);
    fputs(")))\n(: ordinal (Definition (Pi v Voter Nat)\n"
          "   (fn v (IndG Voter (Params) (fn w Nat) (Cases", out);
    for (size_t i = 0; i < f->voters; ++i) fprintf(out, " (Case v%zu %zu)", i, i);
    fputs(") (Indices) v))))\n", out);
    fputs((const char *)quorum_logic, out);
}

static void relay_cell(FILE *out, size_t i, size_t j, const Witness *row, size_t n) {
    size_t before = 0;
    fprintf(out, "      (Case q%zu ", j);
    for (size_t k = 0; k < n; ++k) {
        size_t v = row[k].voter;
        fprintf(out, "(addCover q%zu q%zu %zu v%zu %zu (byGap %zu %zu) m%zu m%zu ",
                i, j, before, v, n-k-1, before, row[k].gap, row[k].first, row[k].second);
        before = v + 1;
    }
    fprintf(out, "(endCover q%zu q%zu %zu)", i, j, before);
    for (size_t k = 0; k <= n; ++k) fputc(')', out);
    fputc('\n', out);
}

/* The two eliminations force coverage of every ordered pair. A partial
 * list has a perfectly good type with its own length and fails the required
 * type. Empty intersections therefore produce an ordinary negative check. */
static bool relay(FILE *out, const Family *f, Witness *row, OslfEvidence *proof) {
    if (proof && !evidence_char(proof, '[')) return false;
    relay_signature(out, f);
    fprintf(out, "(: faultAllowance (Definition Nat %zu))\n", f->faults);
    fputs("(: Shared (Definition (Pi x Quorum (Pi y Quorum (Sort 0)))\n"
          "   (fn x (fn y (Covered x y zero (succ (Ref faultAllowance)))))))\n"
          "!(car-atom (type:check (App (Ref excludeConflict (Ref faultAllowance))\n"
          "  (fn x (IndG Quorum (Params) (fn a (Pi y Quorum (Ref Shared a y))) (Cases\n", out);
    for (size_t i = 0; i < f->groups; ++i) {
        if (proof && ((i && !evidence_char(proof, ',')) || !evidence_char(proof, '['))) return false;
        fprintf(out, "    (Case q%zu (fn y (IndG Quorum (Params) (fn b (Ref Shared q%zu b)) (Cases\n", i, i);
        for (size_t j = 0; j < f->groups; ++j) {
            size_t n = 0;
            if (proof) {
                if ((j && !evidence_char(proof, ',')) || !read_witnesses(f, proof, row, &n)) return false;
            } else n = choose(f, i, j, row);
            relay_cell(out, i, j, row, n);
        }
        if (proof && !evidence_char(proof, ']')) return false;
        fputs("    ) (Indices) y)))\n", out);
    }
    if (proof && (!evidence_char(proof, ']') || !evidence_char(proof, '}') || !evidence_end(proof))) return false;
    fputs("  ) (Indices) x))) (Ref Agreement (Ref faultAllowance))))\n", out);
    return true;
}

static bool emit_proof(FILE *out, const Family *f, Witness *row, const char *proof, size_t bytes) {
    if (!proof) return relay(out, f, row, NULL);
    OslfEvidence source = { proof, proof + bytes };
    char *text = NULL;
    size_t length = 0;
    FILE *buffer = open_memstream(&text, &length);
    if (!buffer) return false;
    family_header(buffer, f);
    bool ok = !fclose(buffer) && evidence_prefix(&source, text, length);
    free(text);
    if (!ok) return false;
    /* Publish the proof only after its complete matrix was parsed. */
    text = NULL;
    length = 0;
    buffer = open_memstream(&text, &length);
    if (!buffer) return false;
    ok = relay(buffer, f, row, &source);
    if (fclose(buffer)) ok = false;
    if (ok) ok = fwrite(text, 1, length, out) == length;
    free(text);
    return ok;
}

int cetta_oslf_quorum(const char *file, size_t faults, bool to_relay,
                      const char *proof, size_t bytes, FILE *out, FILE *err) {
    if (!file || !out || !err || (proof && !to_relay) || (!proof && bytes) || bytes > PTRDIFF_MAX) return 2;
    Family family = {0};
    Oslf language = {0};
    CettaGslt *presentation = oslf_read_language(file,(CettaGsltReading){0},err);
    if (!presentation) return 2;
    language.guest = presentation->theory;
    language.grammar = presentation->grammar;
    int status = 0;
    if (!family_read(&family, &language, faults)) {
        fprintf(err, "oslf: %s\n", language.error.message);
        status = 2;
    } else {
        Witness *row = ce_alloc(&language.arena, family.voters * sizeof(*row));
        if (!to_relay) emit_json(out, &family, row);
        else if (!emit_proof(out, &family, row, proof, bytes)) {
            fputs("oslf: invalid quorum evidence for this family and fault allowance\n", err);
            status = 2;
        }
    }
    ce_arena_free(&language.arena);
    cetta_gslt_close(presentation);
    return evidence_status(out, status);
}
