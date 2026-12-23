#include "tcalc_calls.h"
#include "tcalc_premises.h"
#include "../tcalc_solver_internal.h"

#include <stdlib.h>
#include <string.h>

typedef struct {
  size_t request, rule, next;
  struct producer_source *subscriber;
  tr_state *world;
  tr_term *locals;
  tc_call_binding *bindings;
  size_t nbindings, binding_cap;
  uint32_t first_name, prefix;
  size_t *parents;
  size_t nparents, parent_cap;
  tc_call_scope_use *scope_uses, waiting_scope;
  size_t nscope_uses, scope_use_cap;
  tr_occ *reads;
  size_t nreads;
  tc_call_member_read *member_reads;
  size_t nmember_reads;
  tr_term *computations;
  tc_call_computation *computation_uses;
  size_t ncomputations;
  tc_call_absence *absences;
  size_t nabsences, absence_cap;
  /* At an EACH goal: the members (a tuple), the member asked next, and the member local's own
   * variable, put back when the goal ends. */
  tr_term each_list, each_collection;
  uint32_t each_at;
  tr_term each_saved;
} frame;

typedef struct {
  uint32_t judgment;
  tr_term input;
  uint64_t hash;
  uint32_t names;
  uint32_t *visible;
  size_t nvisible;
  /* The assumptions in scope: part of what the call is (owned by the report). */
  const tc_assumption *ctx;
  size_t nctx;
  size_t *answers;
  uint32_t *requirements;
  size_t nanswers, answer_cap;
  frame *waiters;
  size_t nwaiters, waiter_cap;
  size_t depth;
} request;

typedef struct {
  size_t height;
  bool held;
} answer_level;

typedef enum { ENTER_RULE, CONTINUE_RULE, RECEIVE_ANSWER, ADVANCE_PRODUCER, TRY_VALUE, TRY_PARAMETER } work_kind;

typedef struct {
  work_kind kind;
  frame caller;
  size_t start;
  size_t answer;
  tr_term variable;
  bool apply_to_context;
  tr_term *tried;
  size_t ntried, tried_cap;
  void *cursor;
} work_item;

typedef struct {
  frame caller;
  tr_term pattern;
  tr_term collection, members;
  tr_occ after;
  void *cursor;
  bool active;
} read_choice;

typedef struct run {
  const tr_state *snapshot;
  const tr_firing_ext *authority;
  const tc_call_reader *reader;
  const tc_call_rule *rules;
  const tc_call_provider *providers;
  size_t nproviders;
  size_t nrules, work;
  uint32_t root_level, next_name;
  tc_query_candidates candidates;
  tc_candidate_at candidate_at;
  void *candidate_data;
  tr_term target;
  bool undecided, cut;
  size_t limit;
  bool boundary;
  answer_level *levels;
  struct producer_source *sources;
  request *requests;
  size_t nrequests, request_cap;
  size_t *request_index;
  size_t request_index_cap;
  work_item *pending;
  size_t npending, pending_cap, now;
  work_item *proposals;
  size_t nproposals, proposal_cap, next_proposal, frontier;
  read_choice reading;
  tc_call_report result;
  size_t evidence_cap, context_cap, derivation_cap;
  /* An absence opens its own table over the caller's entry world. */
  struct run *parent, *probe;
  frame waiting;
  size_t root, tested;
} run;

static void *resize(void *p, size_t count, size_t size) {
  if (count > SIZE_MAX / size) abort();
  void *q = realloc(p, count * size);
  if (!q) abort();
  return q;
}

#define PUSH(array, count, cap, value) do { \
  if ((count) == (cap)) { \
    if ((cap) > SIZE_MAX / 2) abort(); \
    (cap) = (cap) ? (cap) * 2 : 8; \
    (array) = resize((array), (cap), sizeof *(array)); \
  } \
  (array)[(count)++] = (value); \
} while (0)

static bool pay(run *r) {
  if (!r->work) { r->cut = true; return false; }
  --r->work;
  return true;
}

/* A local below a later sibling sees a path, not an interval. Raise
 * the variable over exactly the names on its lexical path. The frame
 * still owns one variable, shared by every use and by receipt replay.
 * An ordinary initial path is represented directly by its level. */
static tr_term local_at(const tc_call_rule *rule, const frame *f, uint32_t slot) {
  if (slot >= rule->locals) return TR_NONE;
  tr_term value = f->locals[slot];
  uint32_t scope = rule->local_depths ? rule->local_depths[slot] : 0;
  if (scope <= f->prefix) return value;
  tr_ctx *ctx = tr_state_ctx(f->world);
  if (tr_term_kind(ctx, value) != TR_VAR) return value;
  uint32_t count = 0;
  for (uint32_t i = scope; i; i = rule->fresh_parents[i-1]) ++count;
  if (count == UINT32_MAX) return TR_NONE;
  tr_term small[8];
  tr_term *args = count <= 8 ? small : resize(NULL, count, sizeof *args);
  uint32_t at = count;
  for (uint32_t i = scope; i; i = rule->fresh_parents[i-1])
    args[--at] = tr_name(ctx, f->first_name + i - 1);
  tr_term applied = tr_apply(ctx, value, args, count);
  if (args != small) free(args);
  return applied;
}

/* Rename a template's locals to fresh frame variables. Substitution, beta
 * reduction and binding levels remain the reference step's responsibility. */
static tr_term open_term(const run *r, const frame *f, tr_term t) {
  if (t == TR_NONE) return TR_NONE;
  tr_ctx *ctx = tr_state_ctx(f->world);
  uint32_t names;
  if (tr_term_closed_scope(ctx, t, &names))
    return names <= tr_names(r->snapshot) ? t : TR_NONE;
  const tc_call_rule *rule = &r->rules[f->rule];
  switch (tr_term_kind(ctx, t)) {
  case TR_VAR: return TR_NONE;
  case TR_NAME: return tr_term_index(ctx, t) < tr_names(r->snapshot) ? t : TR_NONE;
  case TR_LOCAL: return local_at(rule, f, tr_term_index(ctx, t));
  case TR_FRESH: {
    uint32_t i = tr_term_index(ctx, t);
    return i < rule->fresh ? tr_name(ctx, f->first_name + i) : TR_NONE;
  }
  case TR_LAM: {
    tr_term child = open_term(r, f, tr_term_arg(ctx, t, 0));
    return child == TR_NONE ? TR_NONE : tr_lam(ctx, child);
  }
  case TR_APP: {
    uint32_t arity = tr_term_arity(ctx, t);
    if (!arity) return t;
    tr_term small[8];
    tr_term *args = arity <= 8 ? small : resize(NULL, arity, sizeof *args);
    bool ok = true;
    for (uint32_t i = 0; i < arity; ++i) {
      args[i] = open_term(r, f, tr_term_arg(ctx, t, i));
      if (args[i] == TR_NONE) { ok = false; break; }
    }
    tr_term out = ok ? tr_app(ctx, tr_term_symbol(ctx, t), args) : TR_NONE;
    if (args != small) free(args);
    return out;
  }
  default: return t;
  }
}

static void frame_free(frame *f) {
  tr_state_free(f->world);
  free(f->locals);
  free(f->bindings);
  free(f->parents);
  free(f->scope_uses);
  free(f->reads);
  free(f->member_reads);
  free(f->computations);
  free(f->computation_uses);
  free(f->absences);
}

static bool admit(run *r, frame *f, const tr_firing *step, const tr_firing_ext *ext,
                  tr_result *receipt) {
  tr_firing_ext policy = ext ? *ext : (tr_firing_ext){0};
  if (r->authority) {
    policy.rights = r->authority->rights;
    policy.rights_env = r->authority->rights_env;
  }
  tr_verdict verdict = tr_fire_ext(f->world, step, &policy, receipt);
  if (verdict == TR_NO_VERDICT) r->undecided = true;
  if (verdict == TR_BUDGET_EXHAUSTED) r->cut = true;
  return verdict == TR_ADMITTED;
}

static bool equalize(run *r, frame *f, tr_term lhs, tr_term rhs) {
  if (lhs == TR_NONE || rhs == TR_NONE) { r->undecided = true; return false; }
  tr_eq eq = {lhs, rhs};
  tr_firing step = {.tells = &eq, .ntells = 1};
  return admit(r, f, &step, NULL, NULL);
}

static bool resolve_operand(run *r, const tr_state *state, tr_term *term) {
  tr_ctx *ctx = tr_state_ctx(state);
  if (*term != TR_NONE && *term <= tr_ctx_terms(ctx)) {
    if (!tr_term_is_rigid(ctx, *term) || tr_state_pair_eta(state) || tr_state_has_theory(state)) {
      tr_term value = TR_NONE;
      tr_verdict verdict = tr_resolve_checked(state, *term, &value);
      if (verdict == TR_BUDGET_EXHAUSTED) { r->cut = true; return false; }
      if (verdict != TR_ADMITTED) { r->undecided = true; return false; }
      *term = value;
    }
    if (*term != TR_NONE) return true;
  }
  r->undecided = true;
  return false;
}

/* A call key contains written-out values. Never table a partial resolution. */
static bool resolve_value(run *r, const tr_state *state, tr_term *term, uint32_t *names) {
  if (!resolve_operand(r, state, term)) return false;
  if (tr_term_closed_scope(tr_state_ctx(state), *term, names) && *names <= tr_names(state)) return true;
  r->undecided = true;
  return false;
}

static frame frame_copy(const run *r, const frame *waiting) {
  const tc_call_rule *rule = &r->rules[waiting->rule];
  frame f = *waiting;
  f.world = tr_state_fork_frame(waiting->world);
  f.locals = resize(NULL, (size_t)rule->locals + 1, sizeof *f.locals);
  memcpy(f.locals, waiting->locals, rule->locals * sizeof *f.locals);
  if (f.nbindings) {
    f.bindings = resize(NULL, f.binding_cap, sizeof *f.bindings);
    memcpy(f.bindings, waiting->bindings, f.nbindings * sizeof *f.bindings);
  }
  f.parents = resize(NULL, waiting->parent_cap, sizeof *f.parents);
  memcpy(f.parents, waiting->parents, f.nparents * sizeof *f.parents);
  if (f.nscope_uses) {
    f.scope_uses = resize(NULL, f.scope_use_cap, sizeof *f.scope_uses);
    memcpy(f.scope_uses, waiting->scope_uses, f.nscope_uses * sizeof *f.scope_uses);
  }
  f.reads = resize(NULL, rule->ngoals + 1, sizeof *f.reads);
  memcpy(f.reads, waiting->reads, f.nreads * sizeof *f.reads);
  if (f.nmember_reads) {
    f.member_reads = resize(NULL, rule->ngoals + 1, sizeof *f.member_reads);
    memcpy(f.member_reads, waiting->member_reads, f.nmember_reads * sizeof *f.member_reads);
  }
  f.computations = resize(NULL, rule->ngoals + 1, sizeof *f.computations);
  memcpy(f.computations, waiting->computations, f.ncomputations * sizeof *f.computations);
  if (f.ncomputations) {
    f.computation_uses = resize(NULL, rule->ngoals + 1, sizeof *f.computation_uses);
    memcpy(f.computation_uses, waiting->computation_uses, f.ncomputations * sizeof *f.computation_uses);
  }
  if (f.nabsences) {
    f.absences = resize(NULL, f.absence_cap, sizeof *f.absences);
    memcpy(f.absences, waiting->absences, f.nabsences * sizeof *f.absences);
  }
  return f;
}

static void wake_producer(run *r, const frame *waiting, size_t answer);

static void enqueue(run *r, const frame *waiting, size_t evidence) {
  if (r->limit && r->levels[evidence - 1].held) { r->boundary = true; return; }
  if (waiting->subscriber) { wake_producer(r, waiting, evidence); return; }
  work_item next = {.kind = RECEIVE_ANSWER, .caller = frame_copy(r, waiting), .answer = evidence};
  PUSH(r->pending, r->npending, r->pending_cap, next);
}

static bool same_context(const tc_assumption *a, size_t na, const tc_assumption *b, size_t nb) {
  if (na != nb) return false;
  for (size_t i = 0; i < na; ++i)
    if (a[i].family != b[i].family || a[i].judgment != b[i].judgment ||
        a[i].input != b[i].input || a[i].output != b[i].output) return false;
  return true;
}

static uint64_t mix_request_key(uint64_t key) {
  key = (key ^ (key >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
  key = (key ^ (key >> 27)) * UINT64_C(0x94d049bb133111eb);
  return key ^ (key >> 31);
}

static uint64_t request_hash(uint32_t judgment, tr_term input,
                             const tc_assumption *ctx, size_t nctx) {
  uint64_t key = ((uint64_t)judgment << 32) | input;
  for (size_t i = 0; i < nctx; ++i) {
    uint64_t kind = ((uint64_t)ctx[i].family << 32) | ctx[i].judgment;
    uint64_t terms = ((uint64_t)ctx[i].input << 32) | ctx[i].output;
    key = mix_request_key(key ^ kind);
    key = mix_request_key(key ^ terms);
  }
  return mix_request_key(key ^ nctx);
}

static bool same_request(const request *q, uint32_t judgment, tr_term input,
                          const tc_assumption *ctx, size_t nctx) {
  return q->judgment == judgment && q->input == input && same_context(q->ctx, q->nctx, ctx, nctx);
}

/* Preserve the request arena's order and identifiers when growing the index.
 * The index stores one-based arena positions. A hash hit still compares the
 * exact written input and all assumptions. */
enum { REQUEST_LINEAR_LIMIT = 8 };

static void grow_request_index(run *r) {
  if (r->request_index_cap > SIZE_MAX / 2) abort();
  size_t cap = r->request_index_cap ? r->request_index_cap * 2 : REQUEST_LINEAR_LIMIT * 4;
  size_t *index = resize(NULL, cap, sizeof *index);
  memset(index, 0, cap * sizeof *index);
  size_t mask = cap - 1;
  for (size_t id = 0; id < r->nrequests; ++id) {
    request *q = &r->requests[id];
    if (!r->request_index_cap) q->hash = request_hash(q->judgment, q->input, q->ctx, q->nctx);
    size_t slot = (size_t)q->hash & mask;
    while (index[slot]) slot = (slot + 1) & mask;
    index[slot] = id + 1;
  }
  free(r->request_index);
  r->request_index = index;
  r->request_index_cap = cap;
}

/* A context is a set of assumptions (TCalcSpec/Contexts.lean: derivability depends only on which
 * assumptions are in scope, SDerivable.congr): kept in the order of its terms, each assumption once,
 * so that one call in one context is one request (w11 FC-7). */
static int assumption_cmp(const tr_ctx *ctx, const tc_assumption *a, const tc_assumption *b) {
  if (a->family != b->family) return a->family < b->family ? -1 : 1;
  if (a->judgment != b->judgment) return a->judgment < b->judgment ? -1 : 1;
  int inputs = tc_term_cmp(ctx, a->input, b->input);
  return inputs ? inputs : tc_term_cmp(ctx, a->output, b->output);
}

/* Put an assumption in its place in a context of n assumptions, which has room for one more. */
static size_t assume(const tr_ctx *ctx, tc_assumption *c, size_t n, tc_assumption a) {
  size_t low = 0, high = n;
  /* the last place first: a derivation mostly goes on to larger terms */
  while (low < high) {
    size_t middle = high == n ? n - 1 : low + (high - low) / 2;
    int order = assumption_cmp(ctx, &a, &c[middle]);
    if (!order) return n;
    if (order < 0) high = middle; else low = middle + 1;
  }
  memmove(c + low + 1, c + low, (n - low) * sizeof *c);
  c[low] = a;
  return n + 1;
}

static size_t canon_context(const tr_ctx *ctx, tc_assumption *c, size_t n) {
  size_t kept = 0;
  for (size_t i = 0; i < n; ++i) kept = assume(ctx, c, kept, c[i]);
  return kept;
}

/* The names a context needs; false if one of its terms is open. */
static bool context_names(tr_ctx *ctx, const tc_assumption *c, size_t n, uint32_t *names) {
  if (n && !c) return false;
  for (size_t i = 0; i < n; ++i) {
    uint32_t a, b;
    if (!tr_term_closed_scope(ctx, c[i].input, &a) || !tr_term_closed_scope(ctx, c[i].output, &b)) return false;
    if (a > *names) *names = a;
    if (b > *names) *names = b;
  }
  return true;
}

typedef struct { uint32_t *items; size_t len, cap; } name_set;

static bool remember_name(uint32_t name, void *data) {
  name_set *set = data;
  PUSH(set->items, set->len, set->cap, name);
  return true;
}

static int name_cmp(const void *a, const void *b) {
  uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
  return x < y ? -1 : x > y;
}

static void record_visible(const run *r, request *q) {
  uint32_t base = tr_names(r->snapshot);
  if (q->names <= base) return;
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  name_set set = {0};
  tr_term_visit_names(ctx, q->input, base, remember_name, &set);
  for (size_t i = 0; i < q->nctx; ++i) {
    tr_term_visit_names(ctx, q->ctx[i].input, base, remember_name, &set);
    tr_term_visit_names(ctx, q->ctx[i].output, base, remember_name, &set);
  }
  if (set.len > 1) qsort(set.items, set.len, sizeof *set.items, name_cmp);
  size_t kept = 0;
  for (size_t i = 0; i < set.len; ++i)
    if (!kept || set.items[i] != set.items[kept - 1]) set.items[kept++] = set.items[i];
  q->visible = set.items;
  q->nvisible = kept;
}

typedef struct {
  const request *request;
  uint32_t first, fresh;
} name_scope;

static bool name_visible(uint32_t name, void *data) {
  const name_scope *scope = data;
  if (name >= scope->first && name - scope->first < scope->fresh) return true;
  const request *q = scope->request;
  size_t lo = 0, hi = q->nvisible;
  while (lo < hi) {
    size_t i = lo + (hi - lo) / 2;
    if (q->visible[i] < name) lo = i + 1;
    else hi = i;
  }
  return lo < q->nvisible && q->visible[lo] == name;
}

static bool term_visible(const run *r, const frame *f, tr_term term, bool include_fresh) {
  name_scope scope = {&r->requests[f->request], f->first_name,
    include_fresh ? r->rules[f->rule].fresh : 0};
  return tr_term_visit_names(tr_state_ctx(f->world), term, tr_names(r->snapshot), name_visible, &scope);
}

/* Use active equality to match an assumption. Keep the written binder
 * shape in the table key because a rule can observe it. */
static bool assume_matches(run *r, const tr_state *state, tr_state **comparison, tr_term a, tr_term b) {
  if (a == b) return true;
  if (!tr_state_eta(state) && !tr_state_pair_eta(state) && !tr_state_has_theory(state) &&
      !tr_state_bubble_count(state)) return false;
  if (!*comparison) *comparison = tr_state_fork_frame(state);
  tr_guard guard = {.kind = TR_G_EQUAL, .a = a, .b = b};
  tr_firing compare = {.guards = &guard, .nguards = 1};
  tr_verdict verdict = tr_admits(*comparison, &compare, NULL);
  if (verdict == TR_BUDGET_EXHAUSTED) r->cut = true;
  if (verdict == TR_NO_VERDICT) r->undecided = true;
  return verdict == TR_ADMITTED;
}

static size_t proof_height(const run *r, const tc_call_evidence *proof) {
  size_t height = 0;
  for (size_t i = 0; i < proof->nparents; ++i) {
    size_t h = r->levels[proof->parents[i] - 1].height;
    if (height < h) height = h;
  }
  return height + 1;
}

/* Ownership of the proof arrays passes to the report on success. */
static bool record_answer(run *r, request *q, tc_call_evidence proof) {
  size_t capacity = r->evidence_cap;
  PUSH(r->result.evidence, r->result.nevidence, r->evidence_cap, proof);
  size_t answer = r->result.nevidence;
  if (r->candidates.derivations && r->evidence_cap != capacity)
    r->result.representative = resize(r->result.representative, r->evidence_cap, sizeof(size_t));
  if (r->limit) {
    if (r->evidence_cap != capacity)
      r->levels = resize(r->levels, r->evidence_cap, sizeof *r->levels);
    size_t height = proof_height(r, &proof);
    r->levels[answer - 1] = (answer_level){height, height >= r->limit};
  }
  uint32_t key = 0;
  bool contextual = r->candidates.formation.requirements && (q->nvisible || proof.nfresh);
  if (contextual || r->candidates.formation.formed) {
    size_t work = r->work;
    bool local = q->nvisible && q != &r->requests[r->root];
    tr_verdict status = contextual
      ? r->candidates.formation.requirements(r->result.evidence, answer, q->visible, local ? q->nvisible : 0,
                                    &work, r->candidates.formation.data, &key)
      : r->candidates.formation.formed(&proof, &work, r->candidates.formation.data);
    if (work > r->work || status == TR_BUDGET_EXHAUSTED) {
      r->work = 0;
      r->cut = true;
      --r->result.nevidence;
      return false;
    }
    r->work = work;
    if (status != TR_ADMITTED && !(local && status == TR_NO_VERDICT && key)) {
      if (status != TR_REFUSED) r->undecided = true;
      --r->result.nevidence;
      return false;
    }
  }
  if (r->candidates.derivations) {
    r->result.representative[answer - 1] = answer;
    if (q == &r->requests[r->root])
      PUSH(r->result.answers, r->result.nanswers, r->derivation_cap, answer);
  }
  for (size_t i = 0; i < q->nanswers; ++i)
    if (r->result.evidence[q->answers[i] - 1].output == proof.output &&
        (!q->requirements || q->requirements[i] == key)) {
      if (r->result.representative) r->result.representative[answer - 1] = q->answers[i];
      return true;
    }
  size_t previous = q->answer_cap;
  PUSH(q->answers, q->nanswers, q->answer_cap, answer);
  if (q->nvisible && r->candidates.formation.requirements) {
    if (q->answer_cap != previous)
      q->requirements = resize(q->requirements, q->answer_cap, sizeof *q->requirements);
    q->requirements[q->nanswers - 1] = key;
  }
  for (size_t i = 0; i < q->nwaiters; ++i) enqueue(r, &q->waiters[i], answer);
  return true;
}

/* Open a question once. A boundary question already has its callers
 * when a shallower route brings it within the observed height. */
static void open_request(run *r, size_t id, const tr_state *state) {
  request *at = &r->requests[id];
  const tc_assumption *own = at->ctx;
  size_t nctx = at->nctx;
  uint32_t judgment = at->judgment;
  tr_term input = at->input;
  tr_state *comparison = NULL;
  for (size_t i = 0; i < nctx && !r->cut; ++i) {
    if (own[i].judgment != judgment || !assume_matches(r, state, &comparison, own[i].input, input)) continue;
    bool seen = false;
    for (size_t k = 0; k < at->nanswers && !seen; ++k)
      seen = r->result.evidence[at->answers[k] - 1].output == own[i].output;
    if (seen && !r->candidates.derivations) continue;
    tc_call_evidence proof = {.rule = TC_CALL_ASSUMED, .input = input, .output = own[i].output,
      .assumed = true, .context = own, .ncontext = nctx, .judgment = judgment, .family = own[i].family,
      .assumption = i + 1};
    record_answer(r, at, proof);
  }
  tr_state_free(comparison);
  for (size_t i = 0; i < r->nrules; ++i) {
    const tc_call_rule *rule = &r->rules[i];
    if (rule->judgment != judgment) continue;
    work_item entry = {.kind = ENTER_RULE, .caller = {.request = id, .rule = i}};
    PUSH(r->pending, r->npending, r->pending_cap, entry);
  }
}

/* A call is its judgment, its input and the assumptions in scope: an answer
 * found under one context is not one under another (Contexts.lean,
 * ScopedControls.unkeyed_memo_unsound). Depth determines when a
 * question opens. It is never part of the key. */
static size_t request_at(run *r, const tr_state *state, uint32_t judgment, tr_term input, uint32_t names,
                         const tc_assumption *ctx, size_t nctx, size_t depth) {
  uint64_t hash = 0;
  size_t slot = 0;
  if (r->request_index_cap) {
    hash = request_hash(judgment, input, ctx, nctx);
    size_t mask = r->request_index_cap - 1;
    slot = (size_t)hash & mask;
    while (r->request_index[slot]) {
      size_t id = r->request_index[slot] - 1;
      const request *q = &r->requests[id];
      if (q->hash == hash && same_request(q, judgment, input, ctx, nctx)) return id;
      slot = (slot + 1) & mask;
    }
  } else {
    for (size_t id = 0; id < r->nrequests; ++id)
      if (same_request(&r->requests[id], judgment, input, ctx, nctx)) return id;
  }
  tc_assumption *own = NULL;
  if (nctx) {
    own = resize(NULL, nctx, sizeof *own);
    memcpy(own, ctx, nctx * sizeof *own);
    PUSH(r->result.contexts, r->result.ncontexts, r->context_cap, own);
  }
  size_t id = r->nrequests;
  request q = {.judgment = judgment, .input = input, .hash = hash, .names = names, .ctx = own, .nctx = nctx, .depth = depth};
  record_visible(r, &q);
  PUSH(r->requests, r->nrequests, r->request_cap, q);
  if (r->request_index_cap && r->nrequests <= r->request_index_cap / 2) {
    r->request_index[slot] = id + 1;
  } else if (r->nrequests > REQUEST_LINEAR_LIMIT) {
    grow_request_index(r);
  }
  if (r->limit && depth >= r->limit) r->boundary = true;
  else open_request(r, id, state);
  return id;
}

/* A proof of height h has children of height < h. Bound both directions:
 * expanding an unseen question consumes an edge from the root, and
 * sending a new answer to a parent adds an edge above its proof.
 *
 * A shared question can later be reached by a shorter route. A shared
 * answer can later have a shorter proof. At a quiet frontier relax these
 * two bounds on the existing edges. Only crossing the boundary starts
 * work, once per question or answer. All alternative proofs are retained
 * for the independent choice at each citation. */
static bool refine_frontier(run *r) {
  bool changed = false;
  r->boundary = false;
  for (size_t i = 0; i < r->result.nevidence; ++i) {
    if (!pay(r)) return false;
    size_t height = proof_height(r, &r->result.evidence[i]);
    answer_level *best = &r->levels[r->result.representative[i] - 1];
    if (height < best->height) {
      best->height = height;
      changed = true;
    }
  }
  for (size_t i = 0; i < r->nrequests; ++i) {
    request *q = &r->requests[i];
    if (!q->nwaiters) continue;
    size_t before = q->depth;
    for (size_t j = 0; j < q->nwaiters; ++j) {
      if (!pay(r)) return false;
      size_t depth = 1 + r->requests[q->waiters[j].request].depth;
      if (depth < q->depth) q->depth = depth;
    }
    if (q->depth >= r->limit) r->boundary = true;
    if (q->depth < before) {
      changed = true;
      if (before >= r->limit) open_request(r, i, q->waiters[0].world);
    }
    for (size_t j = 0; j < q->nanswers; ++j) {
      if (!pay(r)) return false;
      size_t id = q->answers[j];
      answer_level *level = &r->levels[id - 1];
      if (!level->held) continue;
      if (level->height >= r->limit) { r->boundary = true; continue; }
      level->held = false;
      for (size_t n = 0; n < q->nwaiters; ++n) enqueue(r, &q->waiters[n], id);
      changed = true;
    }
  }
  if (!changed && r->boundary) r->undecided = true;
  return changed;
}

static tr_verdict resolved_local(const run *r, const frame *f, uint32_t i, tr_term *out) {
  tr_term value;
  uint32_t names;
  tr_verdict status = tr_resolve_checked(f->world, f->locals[i], &value);
  if (status != TR_ADMITTED) return status;
  if (!value || !tr_term_closed_scope(tr_state_ctx(f->world), value, &names) ||
      names > tr_names(f->world) || !term_visible(r, f, value, true)) return TR_NO_VERDICT;
  *out = value;
  return TR_ADMITTED;
}

static bool parameters_formed(run *r, const frame *f) {
  const tc_call_rule *rule = &r->rules[f->rule];
  if (!rule->check_parameters) return true;
  const request *q = &r->requests[f->request];
  uint32_t n = rule->parameters;
  if (!n || n > rule->locals) { r->undecided = true; return false; }
  tr_term *values = resize(NULL, n, sizeof *values);
  tr_verdict result = TR_ADMITTED;
  for (uint32_t i = 0; i < n && result == TR_ADMITTED; ++i)
    result = resolved_local(r, f, i, &values[i]);
  if (result == TR_ADMITTED) {
    size_t work = r->work;
    result = rule->check_parameters(rule->parameter_data, f->rule, q->ctx, q->nctx, values, n, &work);
    if (work > r->work) result = TR_NO_VERDICT;
    else r->work = work;
  }
  free(values);
  if (result == TR_BUDGET_EXHAUSTED) r->cut = true;
  if (result == TR_NO_VERDICT) r->undecided = true;
  return result == TR_ADMITTED;
}

static void publish(run *r, frame *f, tr_term output) {
  request *q = &r->requests[f->request];
  uint32_t names;
  if (!tr_term_closed_scope(tr_state_ctx(f->world), output, &names)) { r->undecided = true; return; }
  if (names > q->names || !term_visible(r, f, output, false) || !parameters_formed(r, f)) return;

  tc_call_evidence proof = {.rule = f->rule, .input = q->input, .output = output,
    .parents = f->parents, .nparents = f->nparents, .reads = f->reads, .nreads = f->nreads,
    .computations = f->computations, .ncomputations = f->ncomputations, .context = q->ctx, .ncontext = q->nctx,
    .judgment = q->judgment, .first_name = f->first_name, .nfresh = r->rules[f->rule].fresh,
    .scope_uses = f->scope_uses, .nscope_uses = f->nscope_uses, .computation_uses = f->computation_uses,
    .absences = f->absences, .nabsences = f->nabsences,
    .member_reads = f->member_reads, .nmember_reads = f->nmember_reads,
    .bindings = f->bindings, .nbindings = f->nbindings};
  if (!record_answer(r, q, proof)) return;
  f->bindings = NULL;
  f->parents = NULL;
  f->scope_uses = NULL;
  f->reads = NULL;
  f->member_reads = NULL;
  f->computations = NULL;
  f->computation_uses = NULL;
  f->absences = NULL;
}

static void close_producer(const tc_call_producer *producer, void *cursor) {
  if (cursor && producer->close) producer->close(cursor);
}

static bool producer_rule(const tc_call_rule *rule) {
  return rule->producer && rule->producer->next && rule->producer->close &&
         (!rule->producer->ncalls || rule->producer->calls) &&
         !rule->locals && !rule->parameters && !rule->check_parameters && !rule->fresh && !rule->input && !rule->output &&
         !rule->ngoals && !rule->admission && !rule->ntakes && !rule->nmap_makes;
}

#include "../tcalc_subqueries.inc"

/* Run the provider of the operation `name` on the input: its value, with the computation's witness
 * recorded in the frame. False when it gives none. */
static bool provide(run *r, frame *f, const char *name, tr_term input, tr_term *out) {
  const tc_call_provider *provider = NULL;
  for (size_t i = 0; i < r->nproviders; ++i) {
    if (!r->providers[i].name || !name || strcmp(r->providers[i].name, name)) continue;
    if (provider) { r->undecided = true; return false; }
    provider = &r->providers[i];
  }
  uint32_t names;
  tr_ctx *ctx = tr_state_ctx(f->world);
  if (!provider || !provider->run) { r->undecided = true; return false; }
  if (!resolve_value(r, f->world, &input, &names)) return false;
  if (!term_visible(r, f, input, true)) {
    r->undecided = true;
    return false;
  }
  tr_term value = TR_NONE, witness = TR_NONE;
  size_t remaining = r->work;
  tr_verdict verdict = provider->run(f->world, input, &value, &witness, &remaining, r->authority, provider->data);
  if (remaining > r->work) { r->undecided = true; return false; }
  r->work = remaining;
  if (verdict == TR_NO_VERDICT) r->undecided = true;
  if (verdict == TR_BUDGET_EXHAUSTED) r->cut = true;
  if (verdict != TR_ADMITTED) return false;
  if (!tr_term_closed_scope(ctx, value, &names) || !term_visible(r, f, value, true) ||
      !tr_term_closed_scope(ctx, witness, &names) || !term_visible(r, f, witness, true)) {
    r->undecided = true;
    return false;
  }
  if (!f->computation_uses)
    f->computation_uses = resize(NULL, r->rules[f->rule].ngoals + 1, sizeof *f->computation_uses);
  f->computation_uses[f->ncomputations] = (tc_call_computation){
    f->next, (size_t)(provider - r->providers), input, value};
  f->computations[f->ncomputations++] = witness;
  *out = value;
  return true;
}

static bool compute(run *r, frame *f, const tc_call_goal *g) {
  tr_term value = TR_NONE;
  return provide(r, f, g->as.compute.name, open_term(r, f, g->as.compute.input), &value) &&
         equalize(r, f, open_term(r, f, g->as.compute.output), value);
}

/* The members of the collection as a tuple (TCalcSpec.Sets.members): a variadic term's arguments
 * and a spine's elements walked here, a set's canonical members from the "set-of" provider.
 * TR_NONE when it has no members of the carrier's shape (the goal is refused), or when the run
 * cannot decide them (undecided is set). */
static tr_term carrier_members(run *r, frame *f, const tc_carrier *c, tr_term coll) {
  tr_ctx *ctx = tr_state_ctx(f->world);
  /* a set's canonical term, walked as the variadic term it is */
  const tc_carrier canonical = {TC_CARRIER_ARGS, "set", NULL};
  if (c->kind == TC_CARRIER_SET) {
    tr_term value = TR_NONE;
    if (!provide(r, f, "set-of", tr_app(ctx, tr_symbol(ctx, "arguments", 1), &coll), &value)) return TR_NONE;
    /* the provider gives (arguments S), S the canonical set: a value of another shape is the provider's
     * fault, not the carrier's, and the run has no verdict */
    if (tr_term_kind(ctx, value) != TR_APP || tr_term_arity(ctx, value) != 1 ||
        strcmp(tr_symbol_name(ctx, tr_term_symbol(ctx, value)), "arguments")) {
      r->undecided = true;
      return TR_NONE;
    }
    coll = tr_term_arg(ctx, value, 0);
    if (tr_term_kind(ctx, coll) != TR_APP || strcmp(tr_symbol_name(ctx, tr_term_symbol(ctx, coll)), "set")) {
      r->undecided = true;
      return TR_NONE;
    }
    c = &canonical;
  }
  if (c->kind == TC_CARRIER_ARGS) {
    if (!c->head) { r->undecided = true; return TR_NONE; }
    if (tr_term_kind(ctx, coll) != TR_APP || strcmp(tr_symbol_name(ctx, tr_term_symbol(ctx, coll)), c->head))
      return TR_NONE;
    uint32_t n = tr_term_arity(ctx, coll);
    tr_term *ms = resize(NULL, (size_t)n + 1, sizeof *ms);
    for (uint32_t i = 0; i < n; ++i) ms[i] = tr_term_arg(ctx, coll, i);
    tr_term out = tr_app(ctx, tr_symbol(ctx, "arguments", n), ms);
    free(ms);
    return out;
  }
  if (c->kind != TC_CARRIER_SPINE || !c->head || !c->nil) { r->undecided = true; return TR_NONE; }
  /* a spine is walked a unit of work per element, so a long spine that ends wrong is bounded too */
  tr_term *ms = NULL;
  size_t n = 0, cap = 0;
  for (;;) {
    if (!pay(r)) { free(ms); return TR_NONE; }
    bool app = tr_term_kind(ctx, coll) == TR_APP;
    const char *h = app ? tr_symbol_name(ctx, tr_term_symbol(ctx, coll)) : NULL;
    uint32_t arity = app ? tr_term_arity(ctx, coll) : 0;
    if (app && arity == 0 && !strcmp(h, c->nil)) break;
    if (!app || arity != 2 || strcmp(h, c->head) || n == UINT32_MAX) { free(ms); return TR_NONE; }
    PUSH(ms, n, cap, tr_term_arg(ctx, coll, 0));
    coll = tr_term_arg(ctx, coll, 1);
  }
  tr_term out = tr_app(ctx, tr_symbol(ctx, "arguments", (uint32_t)n), ms);
  free(ms);
  return out;
}

/* Ask `judgment` of the input in the caller's context changed by the scope, (with ...) and
 * (reset ...); the frame waits for the answers. */
/* A negative edge must descend to a call-closed part of the program.
 * Traverse positive and negative dependencies to detect an edge on a cycle. */
static bool descends(run *r, uint32_t from, uint32_t to) {
  uint32_t *seen = NULL;
  size_t count = 0, cap = 0;
  PUSH(seen, count, cap, to);
  bool acyclic = true;
  for (size_t j = 0; j < count && acyclic; ++j) {
    uint32_t at = seen[j];
    if (at == from || !pay(r)) { acyclic = false; break; }
    for (size_t i = 0; i < r->nrules; ++i) {
      const tc_call_rule *rule = &r->rules[i];
      if (rule->judgment != at) continue;
      if (rule->producer) {
        const tc_call_producer *p = rule->producer;
        if (p->ncalls && !p->calls) { acyclic = false; break; }
        for (size_t k = 0; k < p->ncalls; ++k) {
          size_t known = 0;
          while (known < count && seen[known] != p->calls[k]) ++known;
          if (known == count) PUSH(seen, count, cap, p->calls[k]);
        }
      }
      if (!rule->goals) continue;
      for (size_t k = 0; k < rule->ngoals; ++k) {
        const tc_call_goal *g = &rule->goals[k];
        uint32_t next;
        switch (g->kind) {
        case TC_CALL_PREMISE:
        case TC_CALL_ABSENT: next = g->as.call.judgment; break;
        case TC_CALL_EACH: next = g->as.each.judgment; break;
        default: continue;
        }
        size_t known = 0;
        while (known < count && seen[known] != next) ++known;
        if (known == count) PUSH(seen, count, cap, next);
      }
    }
  }
  free(seen);
  return acyclic;
}

/* All parts of a request are scoped operands, including the values
 * placed in local assumptions. Solve against a checked operand when
 * available, then re-open the original template before comparison. */
static bool premise_operand(run *r, frame *f, tr_term pattern, tr_term cited,
                            tr_term *missing, tr_term *value, uint32_t *names) {
  tr_ctx *ctx = tr_state_ctx(f->world);
  *value = open_term(r, f, pattern);
  if (!resolve_operand(r, f->world, value)) return false;
  if (!tr_term_closed_scope(ctx, *value, names)) {
    if (!cited) {
      if (missing) *missing = *value;
      r->undecided = true;
      return false;
    }
    if (!term_visible(r, f, cited, true) || !equalize(r, f, *value, cited)) return false;
    *value = open_term(r, f, pattern);
    if (!resolve_value(r, f->world, value, names)) return false;
  }
  if (*names > tr_names(f->world) || !term_visible(r, f, *value, true)) {
    r->undecided = true;
    return false;
  }
  return true;
}

/* A context is a set. Its order cannot identify the declarations in a
 * rule. Only a sole surviving fact of the right family is unambiguous. */
static const tc_assumption *cited_fact(run *r, const tc_call_evidence *child,
                                      const tc_scope *changes, size_t i, size_t count) {
  if (!child) return NULL;
  const tc_assumption *pattern = &changes[i].with;
  for (size_t j = i + 1; j < count; ++j) {
    if (changes[j].kind != TC_SCOPE_RESET) continue;
    if (changes[j].nfamilies && !changes[j].families) return NULL;
    for (size_t k = 0; k < changes[j].nfamilies; ++k)
      if (!pay(r) || changes[j].families[k] == pattern->family) return NULL;
  }
  const tc_assumption *found = NULL;
  for (size_t j = 0; j < child->ncontext; ++j) {
    if (!pay(r)) return NULL;
    const tc_assumption *a = &child->context[j];
    if (a->family != pattern->family || a->judgment != pattern->judgment) continue;
    if (found && !same_context(found, 1, a, 1)) return NULL;
    found = a;
  }
  return found;
}

static bool open_premise(run *r, frame *f, uint32_t judgment, tr_term input_template,
                         const tc_call_evidence *citation, tr_term *missing,
                         const tc_scope *scopes, size_t nscope, request *child,
                         tc_assumption **declarations, size_t *ndecls) {
  tr_ctx *ctx = tr_state_ctx(f->world);
  tr_term input;
  uint32_t names;
  if (!premise_operand(r, f, input_template, citation ? citation->input : TR_NONE,
                       missing, &input, &names)) return false;
  if (names < tr_names(r->snapshot)) names = tr_names(r->snapshot);
  /* The context the premise runs in: the caller's, changed by (with ...) and (reset ...). */
  const request *caller = &r->requests[f->request];
  if ((nscope && !scopes) || nscope >= SIZE_MAX - caller->nctx) { r->undecided = true; return false; }
  size_t nctx = caller->nctx, cap = caller->nctx + nscope + 1;
  tc_assumption *scope = resize(NULL, cap, sizeof *scope);
  if (nctx) memcpy(scope, caller->ctx, nctx * sizeof *scope);
  tc_assumption *declared = NULL;
  size_t count = 0;
  bool open = false;
  for (size_t s = 0; s < nscope && !open; ++s) {
    const tc_scope *change = &scopes[s];
    if (change->kind == TC_SCOPE_WITH) {
      tc_assumption a = change->with;
      const tc_assumption *fact = cited_fact(r, citation, scopes, s, nscope);
      uint32_t an, bn;
      if (!premise_operand(r, f, change->with.input, fact ? fact->input : TR_NONE, missing, &a.input, &an) ||
          !premise_operand(r, f, change->with.output, fact ? fact->output : TR_NONE, missing, &a.output, &bn)) {
        /* Preserve the distinction between an unresolved local and a
         * definite mismatch with the cited scope. */
        free(scope);
        free(declared);
        return false;
      }
      if (declarations) {
        if (!declared) declared = resize(NULL, nscope, sizeof *declared);
        declared[count++] = a;
      }
      nctx = assume(ctx, scope, nctx, a);
    } else if (change->kind == TC_SCOPE_RESET) {
      if (change->nfamilies && !change->families) { open = true; break; }
      size_t kept = 0;
      for (size_t i = 0; i < nctx; ++i) {
        bool cleared = false;
        for (size_t k = 0; k < change->nfamilies && !cleared; ++k) cleared = scope[i].family == change->families[k];
        if (!cleared) scope[kept++] = scope[i];
      }
      nctx = kept;
    } else {
      /* a change of no kind changes nothing that can be read (w11 FC-6) */
      open = true;
    }
  }
  if (open || !context_names(ctx, scope, nctx, &names)) {
    free(scope);
    free(declared);
    r->undecided = true;
    return false;
  }
  *child = (request){.judgment = judgment, .input = input, .names = names, .ctx = scope, .nctx = nctx};
  if (declarations) *declarations = declared;
  if (ndecls) *ndecls = count;
  return true;
}

/* Select one unresolved local of this operand. Traversal is iterative
 * and charged, including edges of a shared subterm. */
static tr_term missing_variable(run *r, const frame *f, tr_term operand) {
  tr_ctx *ctx = tr_state_ctx(f->world);
  tr_term *todo = NULL, found = TR_NONE;
  size_t count = 0, capacity = 0;
  PUSH(todo, count, capacity, operand);
  while (count && pay(r)) {
    tr_term t = todo[--count];
    if (tr_term_kind(ctx, t) == TR_VAR) {
      uint32_t v = tr_term_index(ctx, t);
      if (v >= tr_vars(r->snapshot) && v < tr_vars(f->world) && !tr_bound(f->world, v)) {
        found = t;
        break;
      }
    } else if (!tr_term_is_rigid(ctx, t)) {
      for (uint32_t i = tr_term_arity(ctx, t); i && pay(r); --i)
        PUSH(todo, count, capacity, tr_term_arg(ctx, t, i - 1));
    }
  }
  free(todo);
  return found;
}

static bool match_conclusion(run *r, frame *f) {
  const tc_call_rule *rule = &r->rules[f->rule];
  return equalize(r, f, open_term(r, f, rule->input), r->requests[f->request].input);
}

/* A closed abstraction may describe a value in the request's scope.
 * The argument vector is exactly the visible incoming names. Neither
 * the names of sibling frames nor those opened by this rule occur. */
static tr_term apply_to_context(run *r, const frame *f, tr_term value) {
  const request *q = &r->requests[f->request];
  tr_ctx *ctx = tr_state_ctx(f->world);
  for (size_t i = 0; i < q->nvisible; ++i) {
    if (!pay(r) || tr_term_kind(ctx, value) != TR_LAM) return TR_NONE;
    tr_term argument = tr_name(ctx, q->visible[i]);
    value = tr_beta_reduce(ctx, value, &argument, 1);
    if (!value) return TR_NONE;
  }
  return value;
}

/* A finite suggestion is visited before the grammar stream. A gap at
 * a single index consumes one turn, with later indices still pending. */
static bool candidate(run *r, size_t index, size_t hints, tr_term *value) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  if (index < hints) {
    *value = tr_term_arg(ctx, r->candidates.values, (uint32_t)index);
    return true;
  }
  if (!r->candidate_at || index == SIZE_MAX ||
      (r->candidates.rank && index - hints >= r->candidates.rank)) return false;
  size_t work = r->work;
  tr_verdict supplied = r->candidate_at(index - hints, &work, value, r->candidate_data);
  if (work > r->work || supplied == TR_BUDGET_EXHAUSTED) {
    r->cut = true;
    r->work = 0;
    return false;
  }
  r->work = work;
  if (supplied == TR_REFUSED) { *value = TR_NONE; return true; }
  uint32_t names;
  if (supplied != TR_ADMITTED || !*value || *value > tr_ctx_terms(ctx) ||
      !tr_term_closed_scope(ctx, *value, &names) || names) return false;
  for (uint32_t i = 0; i < hints; ++i) {
    if (!pay(r)) return false;
    if (tr_term_arg(ctx, r->candidates.values, i) == *value) {
      *value = TR_NONE;
      break;
    }
  }
  return true;
}

/* Keep the search for arguments separate from the consequences of
 * existing answers. After each finite wave of ordinary work, advance
 * one stream, then put its continuation behind the other streams. */
static void propose_later(run *r, work_item choice) {
  if (r->candidate_at) {
    if (r->next_proposal == r->nproposals) r->frontier = r->npending;
    PUSH(r->proposals, r->nproposals, r->proposal_cap, choice);
  } else PUSH(r->pending, r->npending, r->pending_cap, choice);
}

/* Preserve the entire suspended frame. A turn tries one alternative
 * and returns to the ordinary queue at the same premise. */
static void try_value(run *r, work_item item) {
  tr_ctx *ctx = tr_state_ctx(item.caller.world);
  size_t hints = r->candidates.values ? tr_term_arity(ctx, r->candidates.values) : 0;
  if (r->target && !r->candidates.rank) {
    const request *q = &r->requests[r->root];
    for (size_t j = 0; j < q->nanswers; ++j)
      if (r->result.evidence[q->answers[j] - 1].output == r->target) {
        free(item.tried);
        frame_free(&item.caller);
        return;
      }
  }
  tr_term value = TR_NONE;
  if (!candidate(r, item.answer, hints, &value)) {
    free(item.tried);
    r->undecided = true;
    frame_free(&item.caller);
    return;
  }
  if (!value) {
    ++item.answer;
    propose_later(r, item);
    return;
  }
  if (!item.apply_to_context && tr_term_kind(ctx, value) == TR_LAM &&
      r->requests[item.caller.request].nvisible) {
    item.apply_to_context = true;
  } else {
    if (item.apply_to_context) value = apply_to_context(r, &item.caller, value);
    item.apply_to_context = false;
    ++item.answer;
  }
  /* Different grammar spellings and applications of abstractions
   * can propose the same operand. One choice per value in this
   * stream retains distinct inference and premise occurrences. */
  if (value && r->candidates.derivations) {
    for (size_t j = 0; j < item.ntried; ++j) {
      if (!pay(r) || item.tried[j] == value) { value = TR_NONE; break; }
    }
    if (value) PUSH(item.tried, item.ntried, item.tried_cap, value);
  }
  frame branch;
  if (item.answer < hints || r->candidate_at) {
    if (!value) { propose_later(r, item); return; }
    branch = frame_copy(r, &item.caller);
    propose_later(r, item);
  } else {
    free(item.tried);
    branch = item.caller;
  }
  uint32_t local = tr_term_index(ctx, item.variable) - tr_vars(r->snapshot);
  if (value && local < r->rules[branch.rule].locals && branch.locals[local] == item.variable &&
      equalize(r, &branch, item.variable, value)) {
    tc_call_binding binding = {local, value};
    PUSH(branch.bindings, branch.nbindings, branch.binding_cap, binding);
    if (item.kind == TRY_PARAMETER) {
      if (local + 1 < r->rules[branch.rule].parameters) {
        work_item more = {.kind = TRY_PARAMETER, .caller = branch, .variable = branch.locals[local + 1]};
        propose_later(r, more);
        return;
      }
      if (!match_conclusion(r, &branch)) { frame_free(&branch); return; }
    }
    work_item resume = {.kind = CONTINUE_RULE, .caller = branch};
    PUSH(r->pending, r->npending, r->pending_cap, resume);
  } else frame_free(&branch);
}

/* A missing operand can resume this very goal from an offered value. */
static bool supply_operand(run *r, frame *f, tr_term missing) {
  if (!missing || r->cut || (!r->candidates.values && !r->candidate_at) || r->rules[f->rule].admission) return false;
  tr_term variable = missing_variable(r, f, missing);
  if (!variable) return false;
  r->undecided = true;
  work_item choice = {.kind = TRY_VALUE, .caller = *f, .variable = variable};
  propose_later(r, choice);
  return true;
}

/* A guard may use a variable through an earlier binding. Its status
 * must depend on the resolved operand, independently of whether a caller
 * supplied a term stream. A failed search is never a proof of absence. */
static bool ground_operand(run *r, frame *f, tr_term operand, tr_term *missing) {
  if (!operand) return true;
  uint32_t names;
  if (resolve_value(r, f->world, &operand, &names))
    return names <= tr_names(f->world) && term_visible(r, f, operand, true);
  if (!r->cut && missing) *missing = operand;
  return false;
}

static bool check_guard(run *r, frame *f, const tc_call_goal *g, tr_term *missing) {
  tr_guard guard = g->as.test.guard;
  if (r->reader && guard.kind != TR_G_EQUAL && guard.kind != TR_G_DIFFERENT &&
      guard.kind != TR_G_LESS && guard.kind != TR_G_LE && guard.kind != TR_G_KIND) {
    r->undecided = true;
    return false;
  }
  if (guard.a) guard.a = open_term(r, f, guard.a);
  if (guard.b) guard.b = open_term(r, f, guard.b);
  if ((g->as.test.guard.a && !guard.a) || (g->as.test.guard.b && !guard.b)) {
    r->undecided = true;
    return false;
  }
  if (!ground_operand(r, f, guard.a, missing) || !ground_operand(r, f, guard.b, missing)) return false;
  tr_firing check = {.guards = &guard, .nguards = 1};
  tr_firing_ext ext = {.guards = &g->as.test.ext};
  return admit(r, f, &check, &ext, NULL);
}

/* Rigid operands are interned in one context after resolving their
 * bindings. Binder names have already been abstracted. The comparison
 * needs no search through the equations of the presented language. */
static bool apart(run *r, frame *f, tr_eq pair, tr_term *missing) {
  tr_term left, right;
  uint32_t names;
  return premise_operand(r, f, pair.left, TR_NONE, missing, &left, &names) &&
         premise_operand(r, f, pair.right, TR_NONE, missing, &right, &names) &&
         left != right;
}

static bool ask(run *r, frame *f, uint32_t judgment, tr_term input_template, const tc_scope *scopes,
                size_t nscope, bool absent) {
  request child;
  tc_assumption *declared = NULL;
  size_t ndecls = 0;
  tr_term missing = TR_NONE;
  if (!open_premise(r, f, judgment, input_template, NULL, &missing, scopes, nscope, &child,
                    absent ? NULL : &declared, &ndecls)) {
    return !absent && supply_operand(r, f, missing);
  }
  if (absent) {
    if (!descends(r, r->requests[f->request].judgment, judgment)) {
      free((void *)child.ctx);
      if (!r->cut) r->undecided = true;
      return false;
    }
    run *probe = resize(NULL, 1, sizeof *probe);
    *probe = (run){.parent = r, .snapshot = r->snapshot, .authority = r->authority, .reader = r->reader,
      .rules = r->rules, .nrules = r->nrules, .providers = r->providers, .nproviders = r->nproviders,
      .work = r->work, .root_level = r->root_level, .next_name = r->next_name, .waiting = *f,
      .candidates.formation = r->candidates.formation};
    probe->root = request_at(probe, f->world, judgment, child.input, child.names, child.ctx, child.nctx, 0);
    free((void *)child.ctx);
    r->probe = probe;
    return true;
  }
  size_t depth = r->limit ? r->requests[f->request].depth + 1 : 0;
  size_t child_id = request_at(r, f->world, judgment, child.input, child.names, child.ctx, child.nctx, depth);
  free((void *)child.ctx);
  if (declared) PUSH(r->result.contexts, r->result.ncontexts, r->context_cap, declared);
  f->waiting_scope = (tc_call_scope_use){.parent = f->nparents, .declarations = declared, .ndecls = ndecls};
  request *q = &r->requests[child_id];
  for (size_t i = 0; i < q->nanswers; ++i) enqueue(r, f, q->answers[i]);
  PUSH(q->waiters, q->nwaiters, q->waiter_cap, *f);
  return true;
}

static bool forward(run *r, frame *f) {
  const tc_call_rule *rule = &r->rules[f->rule];
  if (rule->ngoals && !rule->goals) { r->undecided = true; return false; }
  tr_ctx *ctx = tr_state_ctx(f->world);
  for (; f->next < rule->ngoals; ++f->next) {
    const tc_call_goal *g = &rule->goals[f->next];
    if (!pay(r)) return false;
    switch (g->kind) {
    case TC_CALL_PREMISE:
    case TC_CALL_ABSENT:
      return ask(r, f, g->as.call.judgment, g->as.call.input, g->as.call.scope, g->as.call.nscope,
                 g->kind == TC_CALL_ABSENT);
    case TC_CALL_EACH: {
      uint32_t m = g->as.each.member;
      if (m >= rule->locals) { r->undecided = true; return false; }
      if (f->each_list == TR_NONE) {
        tr_term coll = open_term(r, f, g->as.each.collection);
        uint32_t names;
        if (!resolve_value(r, f->world, &coll, &names))
          return supply_operand(r, f, coll);
        if (!term_visible(r, f, coll, true)) { r->undecided = true; return false; }
        tr_term list = carrier_members(r, f, &g->as.each.carrier, coll);
        if (list == TR_NONE) return false;
        f->each_collection = coll;
        f->each_list = list;
        f->each_at = 0;
        f->each_saved = f->locals[m];
      }
      if (f->each_at == tr_term_arity(ctx, f->each_list)) {
        /* the member local is the goal's own: unbound again after it */
        f->locals[m] = f->each_saved;
        f->each_list = TR_NONE;
        break;
      }
      f->locals[m] = tr_term_arg(ctx, f->each_list, f->each_at);
      return ask(r, f, g->as.each.judgment, g->as.each.input, g->as.each.scope, g->as.each.nscope, false);
    }
    case TC_CALL_EQUATION: {
      tr_term a = open_term(r, f, g->as.equation.left);
      tr_term b = open_term(r, f, g->as.equation.right);
      bool earlier = r->undecided;
      r->undecided = false;
      bool solved = equalize(r, f, a, b);
      bool pending = r->undecided;
      r->undecided |= earlier;
      if (!solved && pending && !r->cut) {
        tr_term missing = TR_NONE;
        if (!ground_operand(r, f, a, &missing) || !ground_operand(r, f, b, &missing))
          return supply_operand(r, f, missing);
      }
      if (!solved) return false;
      break;
    }
    case TC_CALL_APART: {
      tr_term missing = TR_NONE;
      if (!apart(r, f, g->as.equation, &missing)) return supply_operand(r, f, missing);
      break;
    }
    case TC_CALL_GUARD: {
      tr_term missing = TR_NONE;
      if (!check_guard(r, f, g, &missing)) return supply_operand(r, f, missing);
      break;
    }
    case TC_CALL_READ_MEMBER:
    case TC_CALL_READ: {
      bool member = g->kind == TC_CALL_READ_MEMBER;
      tr_term pattern = open_term(r, f, member ? g->as.member.pattern : g->as.read.pattern);
      if (pattern == TR_NONE) { r->undecided = true; return false; }
      read_choice choice = {.caller = *f, .pattern = pattern, .active = true};
      if (member) {
        uint32_t names;
        choice.collection = open_term(r, f, g->as.member.collection);
        if (!resolve_value(r, f->world, &choice.collection, &names))
          return supply_operand(r, f, choice.collection);
        if (!term_visible(r, f, choice.collection, true)) { r->undecided = true; return false; }
        choice.members = carrier_members(r, f, &g->as.member.carrier, choice.collection);
        if (choice.members == TR_NONE) return false;
        /* Set normalization can add evidence to the path. */
        choice.caller = *f;
      } else if (r->reader) {
        tr_verdict opened = r->reader->open(r->reader->view, g->as.read.space, pattern, &choice.cursor);
        if (opened != TR_ADMITTED) {
          r->cut |= opened == TR_BUDGET_EXHAUSTED;
          r->undecided |= opened == TR_NO_VERDICT;
          return false;
        }
      }
      r->reading = choice;
      return true;
    }
    case TC_CALL_TERM_KIND: {
      tr_term term = open_term(r, f, g->as.shape.term);
      uint32_t names;
      if (!resolve_value(r, f->world, &term, &names))
        return supply_operand(r, f, term);
      if (tr_term_kind(ctx, term) != g->as.shape.kind) return false;
      break;
    }
    case TC_CALL_COMPUTE:
      if (!compute(r, f, g)) return false;
      break;
    case TC_CALL_EMPTY: {
      const request *at = &r->requests[f->request];
      if (g->as.empty.nfamilies && !g->as.empty.families) { r->undecided = true; return false; }
      for (size_t i = 0; i < at->nctx; ++i)
        for (size_t k = 0; k < g->as.empty.nfamilies; ++k)
          if (at->ctx[i].family == g->as.empty.families[k]) return false;
      break;
    }
    default:
      r->undecided = true;
      return false;
    }
  }
  tr_term output = open_term(r, f, rule->output);
  uint32_t names;
  if (!resolve_value(r, f->world, &output, &names))
    return !r->cut && supply_operand(r, f, output);
  if ((r->candidate_at || r->candidates.values) && rule->check_parameters) {
    for (uint32_t i = 0; i < rule->parameters; ++i) {
      tr_term value = f->locals[i];
      if (!resolve_value(r, f->world, &value, &names))
        return !r->cut && supply_operand(r, f, value);
    }
  }
  publish(r, f, output);
  return false;
}

static void close_read(run *r) {
  if (r->reader && !r->reading.members) r->reader->close(r->reading.cursor);
  frame_free(&r->reading.caller);
  r->reading = (read_choice){0};
}

/* Distinct free constructors cannot unify under substitution. The
 * occurrence still takes its turn and source debit. When conversion can
 * change a root the complete solver must decide it. */
static bool read_heads_apart(const tr_state *world, tr_term pattern, tr_term label) {
  tr_ctx *ctx = tr_state_ctx(world);
  if (label > tr_ctx_terms(ctx) || tr_term_kind(ctx, pattern) != TR_APP ||
      tr_term_kind(ctx, label) != TR_APP || !tr_term_is_rigid(ctx, label)) return false;
  uint32_t head = tr_term_symbol(ctx, pattern);
  if (head == tr_term_symbol(ctx, label) || tr_state_has_theory(world) ||
      tr_state_pair_eta(world) || tr_state_eta(world) || tr_state_bubble_count(world) ||
      tr_state_backend(world) == TR_BACKEND_VERICORE) return false;
  const char *name = tr_symbol_name(ctx, head);
  const char *stored = tr_symbol_name(ctx, tr_term_symbol(ctx, label));
  return strcmp(name, "@apply") && strcmp(name, "@text") && strcmp(stored, "@text");
}

static void advance_read(run *r) {
  read_choice *choice = &r->reading;
  frame *caller = &choice->caller;
  tr_occ next = 0;
  tr_term label = TR_NONE;
  bool member = choice->members != TR_NONE;
  if (member) {
    tr_ctx *ctx = tr_state_ctx(caller->world);
    if (choice->after < tr_term_arity(ctx, choice->members)) {
      label = tr_term_arg(ctx, choice->members, (uint32_t)choice->after);
      next = choice->after + 1;
    }
  } else if (r->reader) {
    tr_verdict found = r->reader->next(choice->cursor, &next, &label);
    if (found != TR_ADMITTED || !next || label == TR_NONE) {
      r->cut |= found == TR_BUDGET_EXHAUSTED;
      r->undecided |= found == TR_NO_VERDICT || found == TR_ADMITTED;
      close_read(r);
      return;
    }
  } else next = tr_next_candidate(caller->world, choice->pattern, choice->after, NULL);
  if (!next || !pay(r)) {
    close_read(r);
    return;
  }
  choice->after = next;
  const tc_call_goal *goal = &r->rules[caller->rule].goals[caller->next];
  uint32_t space;
  if (!member && !r->reader && (!tr_occ_space(caller->world, next, &space) || space != goal->as.read.space)) return;
  if (!member && r->reader && read_heads_apart(caller->world, choice->pattern, label)) return;
  frame candidate = frame_copy(r, caller);
  tr_use selected = {choice->pattern, next};
  tr_firing read = {.reads = &selected, .nreads = 1};
  bool matched = member || r->reader ? equalize(r, &candidate, choice->pattern, label)
                                      : admit(r, &candidate, &read, NULL, NULL);
  if (matched) {
    if (member) {
      if (!candidate.member_reads)
        candidate.member_reads = resize(NULL, r->rules[candidate.rule].ngoals + 1, sizeof *candidate.member_reads);
      candidate.member_reads[candidate.nmember_reads++] = (tc_call_member_read){
        candidate.next, choice->collection, label, (uint32_t)(next - 1)};
    } else candidate.reads[candidate.nreads++] = next;
    ++candidate.next;
    work_item rest = {.kind = CONTINUE_RULE, .caller = candidate};
    PUSH(r->pending, r->npending, r->pending_cap, rest);
  } else frame_free(&candidate);
}

/* A replayed assumption can mention a name opened by its caller.
 * Recreate the very same visible levels as a new rule at this call. */
static bool open_scope(run *r, frame *f, const request *called, uint32_t first,
                       uint32_t top, uint32_t locals) {
  uint32_t base = tr_names(r->snapshot);
  f->world = tr_state_fork_frame(r->snapshot);
  tr_firing extend = {.locals = locals, .fresh = top - base};
  tr_result opened = {.locals = f->locals};
  f->first_name = first;
  if (!f->world || !admit(r, f, &extend, NULL, &opened)) return false;
  /* A numeric name may lie in the arena without belonging to this scope. */
  for (uint32_t i = base; i < top; ++i) tr_state_set_name_level(f->world, i, UINT32_MAX);
  for (size_t j = 0; j < called->nvisible; ++j) {
    uint32_t i = called->visible[j];
    tr_state_set_name_level(f->world, i, r->root_level + (i - base) + 1);
  }
  for (uint32_t i = first; i < top; ++i)
    tr_state_set_name_level(f->world, i, r->root_level + (i - base) + 1);
  return true;
}

static bool open_rule_frame(run *r, frame *f, uint32_t first, uint32_t top) {
  const tc_call_rule *rule = &r->rules[f->rule];
  if (rule->parameters > rule->locals) { r->undecided = true; return false; }
  f->prefix = rule->fresh;
  if (rule->fresh_parents) {
    for (uint32_t i = 0; i < rule->fresh; ++i) {
      if (rule->fresh_parents[i] > i) { r->undecided = true; return false; }
      if (rule->fresh_parents[i] != i && i < f->prefix) f->prefix = i;
    }
  }
  const request *called = &r->requests[f->request];
  uint32_t base = tr_names(r->snapshot);
  f->locals = resize(NULL, (size_t)rule->locals + 1, sizeof *f->locals);
  f->parent_cap = rule->ngoals + 1;
  f->parents = resize(NULL, f->parent_cap, sizeof *f->parents);
  f->reads = resize(NULL, rule->ngoals + 1, sizeof *f->reads);
  f->computations = resize(NULL, rule->ngoals + 1, sizeof *f->computations);
  if (open_scope(r, f, called, first, top, rule->locals)) {
    tr_ctx *ctx = tr_state_ctx(f->world);
    for (uint32_t i = 0; i < rule->locals; ++i) {
      uint32_t depth = rule->local_depths ? rule->local_depths[i] : 0;
      if (depth > rule->fresh) {
        r->undecided = true;
        return false;
      }
      uint32_t level = depth && depth <= f->prefix ? first - base + depth : called->names - base;
      tr_state_set_var_level(f->world, tr_term_index(ctx, f->locals[i]), r->root_level + level);
    }
    return true;
  }
  return false;
}

/* A closed instantiation can make a non-pattern head checkable, and a
 * formal can first occur in a test or the result. Schedule this search
 * beside ordinary matching. No rule is expanded into a product of cases. */
static void offer_instances(run *r, const frame *f) {
  const tc_call_rule *rule = &r->rules[f->rule];
  if (!rule->parameters || rule->admission || (rule->ngoals && !rule->goals))
    return;
  for (size_t i = 0; i < rule->ngoals; ++i)
    if (rule->goals[i].kind == TC_CALL_ABSENT) return;
  work_item start = {.kind = TRY_PARAMETER, .caller = frame_copy(r, f), .variable = f->locals[0]};
  propose_later(r, start);
  r->undecided = true;
}

static void enter(run *r, frame *f) {
  const tc_call_rule *rule = &r->rules[f->rule];
  uint32_t base = tr_names(r->snapshot);
  uint32_t first = r->next_name;
  uint32_t top = rule->fresh ? first + rule->fresh : r->requests[f->request].names;
  if (UINT32_MAX - first < rule->fresh ||
      (top > base && UINT32_MAX - r->root_level <= top - base)) {
    r->cut = true;
    return;
  }
  r->next_name += rule->fresh;
  if (open_rule_frame(r, f, first, top)) {
    bool earlier = r->undecided;
    r->undecided = false;
    bool matched = match_conclusion(r, f);
    bool pending = !matched && r->undecided && !r->cut;
    r->undecided |= earlier;
    if (pending && (r->candidate_at || r->candidates.values)) offer_instances(r, f);
    if (matched && forward(r, f)) return;
  }
  frame_free(f);
}

static void receive(run *r, frame *f, size_t answer) {
  const tc_call_goal *goal = &r->rules[f->rule].goals[f->next];
  tr_term returned = r->result.evidence[answer - 1].output;
  bool each = goal->kind == TC_CALL_EACH;
  if (equalize(r, f, open_term(r, f, each ? goal->as.each.output : goal->as.call.output), returned)) {
    PUSH(f->parents, f->nparents, f->parent_cap, answer);
    if (each)
      f->waiting_scope.iteration = (tc_call_member_read){f->next, f->each_collection,
        f->locals[goal->as.each.member], f->each_at};
    if (each || f->waiting_scope.ndecls)
      PUSH(f->scope_uses, f->nscope_uses, f->scope_use_cap, f->waiting_scope);
    if (each) ++f->each_at;
    else ++f->next;
    if (forward(r, f)) return;
  }
  frame_free(f);
}

/* Evidence may list the assumptions of a context in any order. */
static bool same_assumptions(const tr_ctx *ctx, const request *request_, const tc_call_evidence *node) {
  if (!node->ncontext) return !request_->nctx;
  if (!node->context || !request_->nctx) return false;
  if (same_context(request_->ctx, request_->nctx, node->context, node->ncontext)) return true;
  tc_assumption *expected = resize(NULL, request_->nctx, sizeof *expected);
  tc_assumption *actual = resize(NULL, node->ncontext, sizeof *actual);
  memcpy(expected, request_->ctx, request_->nctx * sizeof *expected);
  memcpy(actual, node->context, node->ncontext * sizeof *actual);
  bool same = same_context(expected, canon_context(ctx, expected, request_->nctx),
                           actual, canon_context(ctx, actual, node->ncontext));
  free(expected);
  free(actual);
  return same;
}

static bool replay_premise(run *r, frame *f, const tc_call_evidence *nodes, size_t at,
                            size_t *parent, const tc_call_goal *goal, const tc_replay_observer *observer) {
  const tc_call_evidence *node = &nodes[at];
  if (*parent == node->nparents) return false;
  size_t port = *parent;
  size_t cited = node->parents[(*parent)++];
  if (!cited || cited > at) return false;
  const tc_call_evidence *child = &nodes[cited - 1];
  bool each = goal->kind == TC_CALL_EACH;
  uint32_t judgment = each ? goal->as.each.judgment : goal->as.call.judgment;
  tr_term input = each ? goal->as.each.input : goal->as.call.input;
  tr_term output = each ? goal->as.each.output : goal->as.call.output;
  const tc_scope *scope = each ? goal->as.each.scope : goal->as.call.scope;
  size_t nscope = each ? goal->as.each.nscope : goal->as.call.nscope;
  if (child->judgment != judgment) return false;
  bool observing = observer && observer->premise;
  tc_assumption *withs = NULL;
  size_t nwiths = 0;
  request expected;
  if (!open_premise(r, f, judgment, input, child, NULL, scope, nscope, &expected,
                    observing ? &withs : NULL, &nwiths)) return false;
  bool matches = child->input == expected.input &&
                 same_assumptions(tr_state_ctx(r->snapshot), &expected, child) &&
                 equalize(r, f, open_term(r, f, output), child->output);
  if (matches && observing) {
    tc_premise_instance_view view = {.node = at, .port = port, .cited = cited,
      .first_fresh = f->first_name, .openings = goal->openings, .nopenings = goal->nopenings,
      .changes = scope, .nchanges = nscope, .withs = withs, .nwiths = nwiths};
    matches = observer->premise(observer->data, &view);
    if (!matches) r->undecided = true;
  }
  free((void *)expected.ctx);
  free(withs);
  return matches;
}

static bool replay_absence(run *r, frame *f, const tc_call_goal *g);

static bool replay_rule(run *r, frame *f, const tc_call_evidence *nodes, size_t at,
                        const tc_replay_observer *observer) {
  const tc_call_evidence *node = &nodes[at];
  const tc_call_rule *rule = &r->rules[f->rule];
  tr_ctx *ctx = tr_state_ctx(f->world);
  size_t parent = 0, read_at = 0, member_at = 0;
  if (node->nbindings > rule->locals) return false;
  for (size_t i = 0; i < node->nbindings; ++i) {
    if (!pay(r)) return false;
    tc_call_binding binding = node->bindings[i];
    uint32_t names;
    if (binding.local >= rule->locals || !tr_term_closed_scope(ctx, binding.value, &names) ||
        names > r->requests[f->request].names || !term_visible(r, f, binding.value, false))
      return false;
    for (size_t j = 0; j < i; ++j)
      if (!pay(r) || node->bindings[j].local == binding.local) return false;
    if (!equalize(r, f, f->locals[binding.local], binding.value)) return false;
  }
  if (!match_conclusion(r, f)) return false;
  for (; f->next < rule->ngoals; ++f->next) {
    if (!pay(r)) return false;
    const tc_call_goal *g = &rule->goals[f->next];
    switch (g->kind) {
    case TC_CALL_PREMISE:
      if (!replay_premise(r, f, nodes, at, &parent, g, observer)) return false;
      break;
    case TC_CALL_ABSENT:
      if (!replay_absence(r, f, g)) return false;
      break;
    case TC_CALL_EACH: {
      uint32_t local = g->as.each.member, names;
      tr_term collection = open_term(r, f, g->as.each.collection);
      if (local >= rule->locals || !resolve_value(r, f->world, &collection, &names) ||
          !term_visible(r, f, collection, true)) return false;
      tr_term members = carrier_members(r, f, &g->as.each.carrier, collection);
      if (!members) return false;
      tr_term saved = f->locals[local];
      for (uint32_t i = 0; i < tr_term_arity(ctx, members); ++i) {
        if (!pay(r)) return false;
        f->locals[local] = tr_term_arg(ctx, members, i);
        if (!replay_premise(r, f, nodes, at, &parent, g, observer)) return false;
      }
      f->locals[local] = saved;
      break;
    }
    case TC_CALL_EQUATION:
      if (!equalize(r, f, open_term(r, f, g->as.equation.left), open_term(r, f, g->as.equation.right)))
        return false;
      break;
    case TC_CALL_APART:
      if (!apart(r, f, g->as.equation, NULL)) return false;
      break;
    case TC_CALL_GUARD:
      if (!check_guard(r, f, g, NULL)) return false;
      break;
    case TC_CALL_TERM_KIND: {
      tr_term value = open_term(r, f, g->as.shape.term);
      uint32_t names;
      if (!resolve_value(r, f->world, &value, &names) || tr_term_kind(ctx, value) != g->as.shape.kind)
        return false;
      break;
    }
    case TC_CALL_EMPTY:
      if (g->as.empty.nfamilies && !g->as.empty.families) return false;
      for (size_t i = 0; i < node->ncontext; ++i)
        for (size_t j = 0; j < g->as.empty.nfamilies; ++j)
          if (node->context[i].family == g->as.empty.families[j]) return false;
      break;
    case TC_CALL_COMPUTE:
      if (!compute(r, f, g)) return false;
      break;
    case TC_CALL_READ: {
      if (read_at == node->nreads) return false;
      tr_occ occurrence = node->reads[read_at++];
      uint32_t space;
      tr_term pattern = open_term(r, f, g->as.read.pattern);
      if (!pattern || !tr_occ_space(f->world, occurrence, &space) || space != g->as.read.space) return false;
      tr_use use = {pattern, occurrence};
      tr_firing step = {.reads = &use, .nreads = 1};
      if (!admit(r, f, &step, NULL, NULL)) return false;
      break;
    }
    case TC_CALL_READ_MEMBER: {
      if (member_at == node->nmember_reads) return false;
      uint32_t position = node->member_reads[member_at++].position;
      tr_term collection = open_term(r, f, g->as.member.collection);
      uint32_t names;
      if (!resolve_value(r, f->world, &collection, &names) || !term_visible(r, f, collection, true)) return false;
      tr_term members = carrier_members(r, f, &g->as.member.carrier, collection);
      if (!members || position >= tr_term_arity(ctx, members) ||
          !equalize(r, f, open_term(r, f, g->as.member.pattern), tr_term_arg(ctx, members, position))) return false;
      break;
    }
    default:
      r->undecided = true;
      return false;
    }
  }
  tr_term output = open_term(r, f, rule->output);
  uint32_t names;
  return parent == node->nparents && read_at == node->nreads && member_at == node->nmember_reads &&
         resolve_value(r, f->world, &output, &names) && output == node->output && parameters_formed(r, f);
}

static bool observe_instance(const run *r, const frame *f, size_t node, const tc_replay_observer *observer) {
  if (!observer || !observer->observe) return true;
  uint32_t count = r->rules[f->rule].locals;
  tr_term *values = count ? calloc(count, sizeof *values) : NULL;
  if (count && !values) return false;
  for (uint32_t i = 0; i < count; ++i) resolved_local(r, f, i, &values[i]);
  bool ok = observer->observe(observer->data, node, f->rule, values, count);
  free(values);
  return ok;
}

/* A root operand may use exactly the names supplied by its caller.
 * Do not add the operand itself to the set when checking that fact. */
static bool root_visible(const run *r, request scope, tr_term input) {
  record_visible(r, &scope);
  name_scope names = {.request = &scope};
  bool valid = tr_term_visit_names(tr_state_ctx(r->snapshot), input, tr_names(r->snapshot),
                                   name_visible, &names);
  free(scope.visible);
  return valid;
}

static bool replay_root_scope(const run *r, const tc_call_evidence *root,
                              const tc_assumption *context, size_t count) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  uint32_t base = tr_names(r->snapshot), names, limit = base;
  if (!tr_term_closed_scope(ctx, root->input, &names)) return false;
  if (!count) return !root->ncontext && names <= base;
  if (!context_names(ctx, context, count, &limit) || names > limit) return false;
  request given = {.ctx = context, .nctx = count, .names = limit};
  return same_assumptions(ctx, &given, root) && root_visible(r, given, root->input);
}

tr_verdict tc_replay_derivation_under(const tr_state *snapshot, const tc_call_rule *rules, size_t nrules,
                                     const tc_call_evidence *nodes, size_t count,
                                     const tc_assumption *context, size_t ncontext,
                                     const tc_call_provider *providers, size_t nproviders,
                                     tc_check_computation computed, void *data, size_t *work,
                                     const tc_replay_observer *observer) {
  if (!snapshot || !work || !count || !nodes || (nrules && !rules) || (nproviders && !providers))
    return TR_REFUSED;
  tr_ctx *ctx = tr_state_ctx(snapshot);
  uint32_t base = tr_names(snapshot), names;
  request goal;
  run r = {.snapshot = snapshot, .rules = rules, .nrules = nrules, .providers = providers,
           .nproviders = nproviders, .work = *work, .requests = &goal};
  if (observer) r.candidates.formation = observer->formation;
  if (!replay_root_scope(&r, &nodes[count - 1], context, ncontext)) return TR_REFUSED;
  for (uint32_t i = 0; i < base; ++i) {
    uint32_t level = tr_state_name_level(snapshot, i);
    if (level > r.root_level) r.root_level = level;
  }
  tr_verdict verdict = TR_ADMITTED;
  for (size_t at = 0; at < count && verdict == TR_ADMITTED; ++at) {
    if (!pay(&r)) { verdict = TR_BUDGET_EXHAUSTED; break; }
    const tc_call_evidence *node = &nodes[at];
    uint32_t output_names;
    if ((node->nparents && !node->parents) || (node->nreads && !node->reads) ||
        (node->nmember_reads && !node->member_reads) ||
        (node->nbindings && (!node->bindings || node->assumed || node->produced)) ||
        !tr_term_closed_scope(ctx, node->input, &names) || !context_names(ctx, node->context, node->ncontext, &names) ||
        !tr_term_closed_scope(ctx, node->output, &output_names) || output_names > (names < base ? base : names)) {
      verdict = TR_REFUSED;
      break;
    }
    goal = (request){.input = node->input, .judgment = node->judgment, .ctx = node->context,
                     .nctx = node->ncontext, .names = names < base ? base : names};
    record_visible(&r, &goal);
    name_scope visible = {.request = &goal};
    verdict = TR_REFUSED;
    if (tr_term_visit_names(ctx, node->output, base, name_visible, &visible)) {
      if (node->assumed) {
        if (node->rule == TC_CALL_ASSUMED && node->assumption && node->assumption <= node->ncontext &&
            !node->nparents && !node->nreads && !node->nmember_reads && !node->nfresh) {
          const tc_assumption *fact = &node->context[node->assumption - 1];
          if (fact->judgment == node->judgment && fact->output == node->output) {
            if (fact->input == node->input) verdict = TR_ADMITTED;
            else if (goal.names - base > r.work || UINT32_MAX - r.root_level <= goal.names - base)
              verdict = TR_BUDGET_EXHAUSTED;
            else {
              r.work -= goal.names - base;
              frame f = {0};
              tr_state *comparison = NULL;
              if (open_scope(&r, &f, &goal, goal.names, goal.names, 0) &&
                  assume_matches(&r, f.world, &comparison, fact->input, node->input))
                verdict = TR_ADMITTED;
              tr_state_free(comparison);
              frame_free(&f);
            }
          }
        }
      } else if (node->rule < nrules) {
        const tc_call_rule *rule = &rules[node->rule];
        if (rule->judgment == node->judgment && !rule->admission && rule->fresh == node->nfresh) {
          if (rule->producer) {
            if (producer_rule(rule) && node->produced && !node->nreads && !node->nmember_reads &&
                !node->nfresh && !node->ncomputations && !node->nabsences &&
                producer_parents(&r, &goal, rule->producer, nodes, at))
                verdict = computed ? computed(node, &r.work, data) : TR_NO_VERDICT;
          } else if (!node->produced && (!rule->ngoals || rule->goals)) {
            uint32_t first = rule->fresh ? node->first_name : goal.names;
            if (first >= goal.names && UINT32_MAX - first >= rule->fresh) {
              uint32_t top = first + rule->fresh;
              if (top - base > r.work || UINT32_MAX - r.root_level <= top - base)
                verdict = TR_BUDGET_EXHAUSTED;
              else {
                r.work -= top - base;
                frame f = {.rule = node->rule};
                if (open_rule_frame(&r, &f, first, top) && replay_rule(&r, &f, nodes, at, observer))
                  verdict = observe_instance(&r, &f, at, observer) ? TR_ADMITTED : TR_NO_VERDICT;
                frame_free(&f);
              }
            }
          }
        }
      }
    }
    free(goal.visible);
    if (r.cut) verdict = TR_BUDGET_EXHAUSTED;
    else if (r.undecided) verdict = TR_NO_VERDICT;
  }
  *work = r.work;
  return verdict;
}

tr_verdict tc_replay_derivation_observing(const tr_state *snapshot, const tc_call_rule *rules, size_t nrules,
                                         const tc_call_evidence *nodes, size_t count,
                                         const tc_call_provider *providers, size_t nproviders,
                                         tc_check_computation computed, void *data, size_t *work,
                                         const tc_replay_observer *observer) {
  return tc_replay_derivation_under(snapshot, rules, nrules, nodes, count, NULL, 0,
                                     providers, nproviders, computed, data, work, observer);
}

tr_verdict tc_replay_derivation(const tr_state *snapshot, const tc_call_rule *rules, size_t nrules,
                               const tc_call_evidence *nodes, size_t count,
                               const tc_call_provider *providers, size_t nproviders,
                               tc_check_computation computed, void *data, size_t *work) {
  return tc_replay_derivation_observing(snapshot, rules, nrules, nodes, count, providers, nproviders,
                                       computed, data, work, NULL);
}

static tc_call_report finish_run(run *r) {
  if (!r->candidates.derivations) {
    r->result.answers = r->requests[r->root].answers;
    r->result.nanswers = r->requests[r->root].nanswers;
  }
  r->result.nrequests = r->nrequests;
  r->result.rules = r->rules;
  r->result.nrules = r->nrules;
  r->result.verdict = r->cut ? TR_BUDGET_EXHAUSTED : r->undecided ? TR_NO_VERDICT :
    r->result.nanswers ? TR_ADMITTED : TR_REFUSED;
  for (size_t i = 0; i < r->nrequests; ++i) {
    request *q = &r->requests[i];
    free(q->visible);
    free(q->requirements);
    if (i != r->root || r->candidates.derivations) free(q->answers);
    for (size_t j = 0; j < q->nwaiters; ++j) frame_free(&q->waiters[j]);
    free(q->waiters);
  }
  for (size_t i = r->now; i < r->npending; ++i) {
    work_item *item = &r->pending[i];
    free(item->tried);
    if (item->kind == ADVANCE_PRODUCER)
      close_producer(r->rules[item->caller.rule].producer, item->cursor);
    else if (item->kind != ENTER_RULE) frame_free(&item->caller);
  }
  if (r->reading.active) close_read(r);
  for (size_t i = r->next_proposal; i < r->nproposals; ++i) {
    free(r->proposals[i].tried);
    frame_free(&r->proposals[i].caller);
  }
  free(r->proposals);
  free_sources(r->sources);
  free(r->requests);
  free(r->request_index);
  free(r->levels);
  free(r->pending);
  return r->result;
}

static bool refutes_absence(run *probe) {
  const request *question = &probe->requests[probe->root];
  if (probe->tested == question->nanswers) return false;
  const tc_call_goal *goal = &probe->rules[probe->waiting.rule].goals[probe->waiting.next];
  if (goal->as.call.output == TR_NONE) return true;
  while (probe->tested < question->nanswers && pay(probe)) {
    tr_term reply = probe->result.evidence[question->answers[probe->tested++] - 1].output;
    frame candidate = frame_copy(probe, &probe->waiting);
    bool matched = equalize(probe, &candidate, open_term(probe, &candidate, goal->as.call.output), reply);
    frame_free(&candidate);
    if (matched) return true;
    if (probe->cut) break;
  }
  return false;
}

static void finish_probe(run *probe, bool found) {
  run *parent = probe->parent;
  parent->probe = NULL;
  parent->work = probe->work;
  parent->next_name = probe->next_name;
  request *question = &probe->requests[probe->root];
  frame caller = probe->waiting;
  if (!found && !probe->cut && !probe->undecided) {
    tc_assumption *context = NULL;
    if (question->nctx) {
      context = resize(NULL, question->nctx, sizeof *context);
      memcpy(context, question->ctx, question->nctx * sizeof *context);
      PUSH(parent->result.contexts, parent->result.ncontexts, parent->context_cap, context);
    }
    tc_call_absence proof = {caller.next, question->judgment, question->input, context, question->nctx};
    PUSH(caller.absences, caller.nabsences, caller.absence_cap, proof);
    ++caller.next;
    work_item next = {.kind = CONTINUE_RULE, .caller = caller};
    PUSH(parent->pending, parent->npending, parent->pending_cap, next);
  } else {
    if (!found) {
      parent->cut |= probe->cut;
      parent->undecided |= probe->undecided;
    }
    frame_free(&caller);
  }
  tc_call_report result = finish_run(probe);
  tc_call_report_free(&result);
  free(probe);
}

static bool drive_calls_from(run **position, bool test_absence, size_t *turns) {
  run *current = *position;
  for (;;) {
    if (turns) {
      if (!*turns) {
        *position = current;
        return false;
      }
      --*turns;
    }
    bool found = (current->parent || test_absence) && refutes_absence(current);
    if (!found && !current->cut && current->reading.active) {
      advance_read(current);
    } else if (!found && current->next_proposal < current->nproposals &&
               current->now >= current->frontier && !current->cut && pay(current)) {
      work_item step = current->proposals[current->next_proposal++];
      try_value(current, step);
      current->frontier = current->npending;
    } else if (!found && current->now < current->npending && !current->cut && pay(current)) {
      work_item step = current->pending[current->now++];
      switch (step.kind) {
      case ENTER_RULE:
        if (current->rules[step.caller.rule].producer) advance_producer(current, step);
        else enter(current, &step.caller);
        break;
      case ADVANCE_PRODUCER: advance_producer(current, step); break;
      case TRY_PARAMETER:
      case TRY_VALUE: try_value(current, step); break;
      case RECEIVE_ANSWER: receive(current, &step.caller, step.answer); break;
      case CONTINUE_RULE:
        if (!forward(current, &step.caller)) frame_free(&step.caller);
        break;
      }
      if (current->probe) current = current->probe;
    } else {
      if (!found && !current->cut && current->boundary && refine_frontier(current)) continue;
      if (!current->parent) {
        *position = NULL;
        return found;
      }
      run *parent = current->parent;
      finish_probe(current, found);
      current = parent;
    }
  }
}

static bool drive_calls(run *root, bool test_absence) {
  return drive_calls_from(&root, test_absence, NULL);
}

static bool replay_absence(run *r, frame *f, const tc_call_goal *g) {
  request child;
  if (!open_premise(r, f, g->as.call.judgment, g->as.call.input, NULL, NULL,
                    g->as.call.scope, g->as.call.nscope, &child, NULL, NULL)) return false;
  if (!descends(r, r->requests[f->request].judgment, child.judgment)) {
    free((void *)child.ctx);
    if (!r->cut) r->undecided = true;
    return false;
  }
  run probe = {.snapshot = r->snapshot, .authority = r->authority, .rules = r->rules,
    .nrules = r->nrules, .providers = r->providers, .nproviders = r->nproviders, .work = r->work,
    .root_level = r->root_level, .next_name = tr_names(f->world), .waiting = *f,
    .candidates.formation = r->candidates.formation};
  probe.root = request_at(&probe, f->world, child.judgment, child.input, child.names, child.ctx, child.nctx, 0);
  free((void *)child.ctx);
  bool found = drive_calls(&probe, true);
  r->work = probe.work;
  if (!found) {
    r->cut |= probe.cut;
    r->undecided |= probe.undecided;
  }
  tc_call_report result = finish_run(&probe);
  tc_call_report_free(&result);
  return !found && !probe.cut && !probe.undecided;
}

static bool start_run(run *r, const tr_state *entry, uint32_t judgment, tr_term input,
                      const tc_assumption *context, size_t ncontext) {
  /* a count with no array is no input (w11 FC-9a) */
  if (!r->snapshot || (r->nrules && !r->rules) ||
      (r->nproviders && !r->providers) || (ncontext && !context)) {
    r->result.verdict = TR_NO_VERDICT;
    return false;
  }
  const tr_state *snapshot = r->snapshot;
  uint32_t names = tr_names(entry);
  r->next_name = names;
  uint32_t needed;
  if (!resolve_value(r, entry, &input, &needed)) {
    r->result.verdict = r->cut ? TR_BUDGET_EXHAUSTED : TR_NO_VERDICT;
    return false;
  }
  for (uint32_t i = 0; i < tr_names(snapshot); ++i) {
    uint32_t level = tr_state_name_level(snapshot, i);
    if (level > r->root_level) r->root_level = level;
  }
  tc_assumption *root_ctx = ncontext ? resize(NULL, ncontext, sizeof *root_ctx) : NULL;
  for (size_t i = 0; i < ncontext; ++i) {
    root_ctx[i] = context[i];
    if (!resolve_value(r, entry, &root_ctx[i].input, &needed) ||
        !resolve_value(r, entry, &root_ctx[i].output, &needed)) {
      free(root_ctx);
      r->result.verdict = r->cut ? TR_BUDGET_EXHAUSTED : TR_NO_VERDICT;
      return false;
    }
  }
  if (ncontext) {
    request supplied = {.ctx = root_ctx, .nctx = ncontext, .names = names};
    if (names > tr_names(snapshot) && !root_visible(r, supplied, input)) {
      free(root_ctx);
      r->result.verdict = TR_REFUSED;
      return false;
    }
    tc_assumption *lexical = resize(NULL, ncontext, sizeof *lexical);
    memcpy(lexical, root_ctx, ncontext * sizeof *lexical);
    r->result.root_scope = lexical;
    r->result.nroot_scope = ncontext;
    PUSH(r->result.contexts, r->result.ncontexts, r->context_cap, lexical);
  }
  size_t nroot = canon_context(tr_state_ctx(snapshot), root_ctx, ncontext);
  r->limit = r->candidates.derivations ? r->candidates.rank : 0;
  r->root = request_at(r, entry, judgment, input, names, root_ctx, nroot, 0);
  free(root_ctx);
  return true;
}

static tc_call_report run_calls(const tr_state *snapshot, const tc_call_rule *rules,
                                 size_t nrules, uint32_t judgment, tr_term input,
                                 const tc_assumption *context, size_t ncontext, size_t work,
                                 const tr_firing_ext *authority,
                                 const tc_call_provider *providers, size_t nproviders,
                                 const tc_call_reader *reader, const tc_call_formation *formation) {
  run r = {.snapshot = snapshot, .authority = authority, .reader = reader, .rules = rules,
    .providers = providers, .nproviders = nproviders, .nrules = nrules, .work = work};
  if (formation) r.candidates.formation = *formation;
  if (!start_run(&r, snapshot, judgment, input, context, ncontext)) return r.result;
  drive_calls(&r, false);
  return finish_run(&r);
}

tc_call_report tc_run_calls(const tr_state *snapshot, const tc_call_rule *rules,
                            size_t nrules, uint32_t judgment, tr_term input, size_t work) {
  return run_calls(snapshot, rules, nrules, judgment, input, NULL, 0, work, NULL, NULL, 0, NULL, NULL);
}

tc_call_report tc_run_calls_in(const tr_state *snapshot, const tc_call_rule *rules,
                               size_t nrules, uint32_t judgment, tr_term input,
                               const tc_assumption *context, size_t ncontext, size_t work) {
  return run_calls(snapshot, rules, nrules, judgment, input, context, ncontext, work, NULL, NULL, 0, NULL, NULL);
}

tc_call_report tc_run_calls_with(const tr_state *snapshot, const tc_call_rule *rules,
                                 size_t nrules, uint32_t judgment, tr_term input,
                                 const tc_assumption *context, size_t ncontext, size_t work,
                                 const tc_call_provider *providers, size_t nproviders) {
  return run_calls(snapshot, rules, nrules, judgment, input, context, ncontext, work, NULL, providers,
                   nproviders, NULL, NULL);
}

tc_call_report tc_run_query(const tr_state *frame, const tc_call_rule *rules,
                            size_t nrules, uint32_t judgment, tr_term input, size_t work,
                            const tc_call_reader *reader, const tc_call_provider *providers,
                            size_t nproviders) {
  if (!reader || !reader->open || !reader->next || !reader->close)
    return (tc_call_report){.verdict = TR_NO_VERDICT};
  return run_calls(frame, rules, nrules, judgment, input, NULL, 0, work, NULL, providers, nproviders, reader, NULL);
}

struct tc_query_cursor {
  run root;
  run *position;
  tc_call_reader reader;
  bool (*current)(void *view);
  tc_query_status status;
  bool report_ready;
};

static void discard_query(tc_query_cursor *cursor) {
  run *probe = cursor->position;
  if (!probe) return;
  while (probe->parent) {
    run *parent = probe->parent;
    frame_free(&probe->waiting);
    tc_call_report discarded = finish_run(probe);
    tc_call_report_free(&discarded);
    free(probe);
    probe = parent;
  }
  tc_call_report discarded = finish_run(probe);
  tc_call_report_free(&discarded);
  cursor->position = NULL;
}

tc_query_cursor *tc_query_open(const tr_state *frame, const tc_call_rule *rules,
                               size_t nrules, uint32_t judgment, tr_term input, size_t work,
                               const tc_call_reader *reader, const tc_call_provider *providers,
                               size_t nproviders, bool (*current)(void *view)) {
  if (!reader) return NULL;
  return tc_query_open_candidates(frame, rules, nrules, judgment, input, work, reader,
                                  providers, nproviders, current, (tc_query_candidates){0});
}

tc_query_cursor *tc_query_open_candidates(const tr_state *frame, const tc_call_rule *rules,
                                          size_t nrules, uint32_t judgment, tr_term input, size_t work,
                                          const tc_call_reader *reader, const tc_call_provider *providers,
                                          size_t nproviders, bool (*current)(void *view), tc_query_candidates candidates) {
  return tc_query_open_under(frame, rules, nrules, judgment, input, NULL, 0, work, reader,
                             providers, nproviders, current, candidates);
}

/* Enter the declared context just for initial normalization. Retain the
 * caller's snapshot as the base for visibility and for proof replay. */
static bool start_under(run *r, uint32_t judgment, tr_term input,
                        const tc_assumption *context, size_t count) {
  const tr_state *base = r->snapshot;
  uint32_t names = tr_names(base);
  if (!count) return start_run(r, base, judgment, input, NULL, 0);
  tr_ctx *ctx = tr_state_ctx(base);
  if (!context_names(ctx, context, count, &names)) {
    r->result.verdict = TR_NO_VERDICT;
    return false;
  }
  if (names == tr_names(base)) return start_run(r, base, judgment, input, context, count);
  uint32_t fresh = names - tr_names(base);
  if (fresh > r->work || names == UINT32_MAX) {
    r->result.verdict = TR_BUDGET_EXHAUSTED;
    return false;
  }
  r->work -= fresh;
  tr_state *opened = tr_state_fork_frame(base);
  if (!opened) { r->result.verdict = TR_NO_VERDICT; return false; }
  tr_firing opening = {.fresh = fresh};
  tr_result result = {0};
  tr_verdict status = tr_fire(opened, &opening, &result);
  bool ok = false;
  if (status == TR_ADMITTED) ok = start_run(r, opened, judgment, input, context, count);
  else r->result.verdict = status;
  tr_state_free(opened);
  return ok;
}

tc_query_cursor *tc_query_open_under(const tr_state *frame, const tc_call_rule *rules, size_t nrules,
                                     uint32_t judgment, tr_term input, const tc_assumption *context,
                                     size_t ncontext, size_t work, const tc_call_reader *reader,
                                     const tc_call_provider *providers, size_t nproviders,
                                     bool (*current)(void *view), tc_query_candidates candidates) {
  if (!frame || (reader ? !reader->open || !reader->next || !reader->close || !current : current != NULL))
    return NULL;
  if (candidates.values) {
    tr_ctx *ctx = tr_state_ctx(frame);
    uint32_t names;
    if (!tr_term_closed_scope(ctx, candidates.values, &names) || names ||
        tr_term_kind(ctx, candidates.values) != TR_APP || !tr_term_arity(ctx, candidates.values)) return NULL;
  }
  tc_query_cursor *cursor = calloc(1, sizeof *cursor);
  if (!cursor) return NULL;
  if (reader) cursor->reader = *reader;
  cursor->current = current;
  if (reader && !current(reader->view)) {
    cursor->status = TC_QUERY_STALE;
    return cursor;
  }
  cursor->root = (run){.snapshot = frame, .reader = reader ? &cursor->reader : NULL, .rules = rules,
    .candidates = candidates,
    .providers = providers, .nproviders = nproviders, .nrules = nrules, .work = work};
  if (start_under(&cursor->root, judgment, input, context, ncontext)) {
    cursor->position = &cursor->root;
    cursor->status = TC_QUERY_PAUSED;
  } else {
    cursor->status = TC_QUERY_FINISHED;
    cursor->report_ready = true;
  }
  return cursor;
}

bool tc_query_enumerate(tc_query_cursor *cursor, tr_term target, tc_candidate_at at, void *data) {
  if (!cursor || !target || !at || cursor->status != TC_QUERY_PAUSED ||
      cursor->root.now || cursor->root.candidate_at) return false;
  run *r = &cursor->root;
  uint32_t names;
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  name_scope scope = {.request = &r->requests[r->root]};
  if (target > tr_ctx_terms(ctx) || !tr_term_closed_scope(ctx, target, &names) ||
      names > scope.request->names ||
      !tr_term_visit_names(ctx, target, tr_names(r->snapshot), name_visible, &scope)) return false;
  r->target = target;
  r->candidate_at = at;
  r->candidate_data = data;
  return true;
}

static bool query_check_source(tc_query_cursor *cursor) {
  if (cursor->status == TC_QUERY_STALE) return false;
  if (!cursor->current || cursor->current(cursor->reader.view)) return true;
  discard_query(cursor);
  if (cursor->report_ready) tc_call_report_free(&cursor->root.result);
  cursor->report_ready = false;
  cursor->status = TC_QUERY_STALE;
  return false;
}

tc_query_status tc_query_advance(tc_query_cursor *cursor, size_t turns, size_t *work_used) {
  if (work_used) *work_used = 0;
  if (!cursor) return TC_QUERY_UNAVAILABLE;
  if (cursor->status == TC_QUERY_FINISHED && !cursor->report_ready) return cursor->status;
  if (!query_check_source(cursor) || cursor->status != TC_QUERY_PAUSED || !turns)
    return cursor->status;
  size_t before = cursor->position->work;
  drive_calls_from(&cursor->position, false, &turns);
  if (work_used) {
    size_t after = cursor->position ? cursor->position->work : cursor->root.work;
    *work_used = before - after;
  }
  if (!cursor->position) {
    cursor->root.result = finish_run(&cursor->root);
    cursor->report_ready = true;
    cursor->status = TC_QUERY_FINISHED;
  }
  query_check_source(cursor);
  return cursor->status;
}

bool tc_query_take_report(tc_query_cursor *cursor, tc_call_report *report) {
  if (!cursor || !cursor->report_ready || !report || !query_check_source(cursor)) return false;
  *report = cursor->root.result;
  cursor->report_ready = false;
  return true;
}

void tc_query_close(tc_query_cursor *cursor) {
  if (!cursor) return;
  discard_query(cursor);
  if (cursor->report_ready) tc_call_report_free(&cursor->root.result);
  free(cursor);
}

void tc_call_report_free(tc_call_report *report) {
  for (size_t i = 0; i < report->nevidence; ++i) {
    free(report->evidence[i].parents);
    free(report->evidence[i].bindings);
    free(report->evidence[i].scope_uses);
    free(report->evidence[i].reads);
    free(report->evidence[i].member_reads);
    free(report->evidence[i].computations);
    free(report->evidence[i].computation_uses);
    free(report->evidence[i].absences);
  }
  free(report->evidence);
  free(report->answers);
  free(report->representative);
  for (size_t i = 0; i < report->ncontexts; ++i) free(report->contexts[i]);
  free(report->contexts);
  free(report->commit.replaced);
  free(report->commit.made);
  *report = (tc_call_report){0};
}

tc_call_report tc_run_admission(tr_state *state, const tc_call_rule *rules,
                                size_t nrules, uint32_t judgment, tr_term input,
                                size_t work, const tr_firing_ext *authority) {
  return tc_run_admission_with(state, rules, nrules, judgment, input, work, authority, NULL, 0);
}

static bool same_map_cell(tr_ctx *ctx, tr_term atom, tr_term other) {
  return tr_term_kind(ctx, other) == TR_APP && tr_term_arity(ctx, other) == 2 &&
    tr_term_symbol(ctx, atom) == tr_term_symbol(ctx, other) &&
    tr_term_arg(ctx, atom, 0) == tr_term_arg(ctx, other, 0);
}

/* Prepare an occurrence firing for an ordered sequence of map puts. Its
 * receipts retain the explicit read roles and the implicit replacements. */
static bool prepare_map_makes(tr_state *state, const tc_call_rule *rule,
                              tr_make *makes, size_t *nmakes, uint32_t *spaces,
                              tr_use *takes, size_t *ntakes, tc_call_commit *receipt) {
  size_t count = *nmakes;
  if (!rule->map_makes || rule->nmap_makes > count) return false;
  tr_ctx *ctx = tr_state_ctx(state);
  for (size_t i = 0; i < rule->nmap_makes; ++i) {
    uint32_t position = rule->map_makes[i];
    if (position >= count || (i && position <= rule->map_makes[i - 1])) return false;
    tr_term atom = makes[position].label;
    if (tr_term_kind(ctx, atom) != TR_APP || tr_term_arity(ctx, atom) != 2) return false;
  }
  for (size_t i = 0; i < rule->nmap_makes; ++i) {
    uint32_t position = rule->map_makes[i];
    tr_term atom = makes[position].label;
    uint32_t space = spaces ? spaces[position] : TR_SPACE_DEFAULT;
    for (size_t j = i + 1; j < rule->nmap_makes; ++j) {
      uint32_t later = rule->map_makes[j];
      if ((!spaces || spaces[later] == space) && same_map_cell(ctx, atom, makes[later].label)) {
        /* Intermediate writes are internal to the atomic commit. */
        makes[position].label = TR_NONE;
        break;
      }
    }
    if (makes[position].label == TR_NONE) continue;

    tr_occ selected = 0;
    tr_term old = TR_NONE, candidate;
    for (tr_occ id = 0; (id = tr_next_candidate(state, atom, id, &candidate));) {
      uint32_t actual_space;
      if (!same_map_cell(ctx, atom, candidate) ||
          !tr_occ_space(state, id, &actual_space) || actual_space != space) continue;
      if (selected) return false;
      selected = id;
      old = candidate;
    }
    if (!selected) continue;
    bool already_taken = false;
    for (size_t t = 0; t < rule->ntakes; ++t)
      if (takes[t].occ == selected) { already_taken = true; break; }
    if (!already_taken) {
      takes[(*ntakes)++] = (tr_use){old, selected};
      receipt->replaced[receipt->nreplaced++] = selected;
    }
  }
  size_t retained = 0;
  for (size_t i = 0; i < count; ++i) {
    if (makes[i].label == TR_NONE) continue;
    makes[retained] = makes[i];
    if (spaces) spaces[retained] = spaces[i];
    ++retained;
  }
  *nmakes = retained;
  return true;
}

struct tc_prepared_admission {
  uintptr_t owner;
  tr_state_cut entry;
  tr_firing firing;
  tr_firing_ext authority;
  bool use_authority, finished;
  bool (*version)(void *, uint64_t *);
  void *version_data;
  uint64_t source_version;
  size_t explicit_takes;
  tc_call_commit receipt;
};

static tc_admission_status admission_status(tr_verdict verdict) {
  switch (verdict) {
  case TR_ADMITTED: return TC_ADMISSION_PUBLISHED;
  case TR_REFUSED: return TC_ADMISSION_REFUSED;
  case TR_NO_VERDICT: return TC_ADMISSION_UNAVAILABLE;
  case TR_BUDGET_EXHAUSTED: return TC_ADMISSION_EXHAUSTED;
  }
  return TC_ADMISSION_UNAVAILABLE;
}

static bool matching_cut(tr_state_cut captured, tr_state_cut live) {
  return captured.lifetime == live.lifetime && captured.revision == live.revision && captured.settings == live.settings;
}

static tc_admission_status check_source_version(bool (*read)(void *, uint64_t *), void *data, uint64_t captured) {
  if (!read) return TC_ADMISSION_PREPARED;
  uint64_t active;
  if (!read(data, &active) || active == UINT64_MAX) return TC_ADMISSION_UNAVAILABLE;
  return active == captured ? TC_ADMISSION_PREPARED : TC_ADMISSION_STALE;
}

static tc_admission_status prepare_admission(tr_state *state, const tc_call_rule *rules,
                                             size_t nrules, uint32_t judgment, tr_term input,
                                             size_t work, const tc_admission_options *options,
                                             tc_prepared_admission *pending, tc_call_report *report) {
  *pending = (tc_prepared_admission){0};
  if (report) *report = (tc_call_report){.verdict = TR_NO_VERDICT};
  if (!state || !report) return TC_ADMISSION_UNAVAILABLE;
  const tc_admission_options defaults = {0};
  if (!options) options = &defaults;
  tr_state_cut cut = tr_state_capture(state);
  uint64_t version = 0;
  if (!cut.lifetime || (options->version &&
      (!options->version(options->version_data, &version) || version == UINT64_MAX)))
    return TC_ADMISSION_UNAVAILABLE;

  const tr_firing_ext *authority = options->authority;
  *report = run_calls(state, rules, nrules, judgment, input, NULL, 0, work, authority,
                      options->providers, options->nproviders, NULL, &options->formation);
  if (!matching_cut(cut, tr_state_capture(state))) return TC_ADMISSION_STALE;
  tc_admission_status source = check_source_version(options->version, options->version_data, version);
  if (source != TC_ADMISSION_PREPARED) return source;
  if (report->verdict != TR_ADMITTED) return admission_status(report->verdict);
  if (report->nanswers != 1) return TC_ADMISSION_UNAVAILABLE;
  const tc_call_evidence *proof = &report->evidence[report->answers[0] - 1];
  if (proof->assumed || proof->rule >= nrules) return TC_ADMISSION_REFUSED;
  const tc_call_rule *rule = &rules[proof->rule];
  tr_ctx *ctx = tr_state_ctx(state);
  if (!rule->admission || rule->ntakes > proof->nreads || tr_term_kind(ctx, proof->output) != TR_APP)
    return TC_ADMISSION_REFUSED;
  size_t nmakes = tr_term_arity(ctx, proof->output);
  if (rule->nmap_makes > nmakes || proof->nreads >= SIZE_MAX - rule->nmap_makes)
    return TC_ADMISSION_REFUSED;
  tr_use *uses = resize(NULL, proof->nreads + rule->nmap_makes + 1, sizeof *uses);
  tr_use *reads = uses + rule->ntakes + rule->nmap_makes;
  tr_make *makes = resize(NULL, nmakes + 1, sizeof *makes);
  uint32_t *spaces = NULL;
  tr_firing_ext final = authority ? *authority : (tr_firing_ext){0};
  if (final.make_spaces) {
    spaces = resize(NULL, nmakes + 1, sizeof *spaces);
    memcpy(spaces, final.make_spaces, nmakes * sizeof *spaces);
    final.make_spaces = spaces;
  }
  /* The selected firing is ground and carries no caller-supplied guards. */
  final.guards = NULL;
  final.local_levels = final.fresh_levels = NULL;
  if (rule->reads_from_entry) final.allow_read_of_taken = true;
  tc_call_commit receipt = {.before = cut.revision};
  bool present = true;
  for (size_t i = 0; i < proof->nreads; ++i) {
    tr_term label;
    if (!tr_present(state, proof->reads[i], &label)) { present = false; break; }
    tr_use use = {label, proof->reads[i]};
    if (i < rule->ntakes) uses[i] = use;
    else reads[i - rule->ntakes] = use;
  }
  for (size_t i = 0; i < nmakes; ++i) makes[i] = (tr_make){.label = tr_term_arg(ctx, proof->output, (uint32_t)i)};
  size_t ntakes = rule->ntakes, nreads = proof->nreads - rule->ntakes;
  if (present && rule->nmap_makes) {
    receipt.replaced = resize(NULL, rule->nmap_makes, sizeof *receipt.replaced);
    present = prepare_map_makes(state, rule, makes, &nmakes, spaces, uses, &ntakes, &receipt);
    if (present && receipt.nreplaced && !final.allow_read_of_taken) {
      /* A map put may displace a cell cited by a synchronous read. It
       * cannot change the caller's authority over its explicit takes. */
      for (size_t r = 0; r < nreads; ++r)
        for (size_t t = 0; t < rule->ntakes; ++t)
          if (reads[r].occ == uses[t].occ) present = false;
      final.allow_read_of_taken = true;
    }
  }
  if (!present) {
    free(receipt.replaced);
    free(spaces);
    free(uses);
    free(makes);
    return TC_ADMISSION_REFUSED;
  }
  *pending = (tc_prepared_admission){
    .owner = (uintptr_t)state, .entry = cut, .explicit_takes = rule->ntakes,
    .firing = {.takes = uses, .ntakes = ntakes, .reads = reads, .nreads = nreads, .makes = makes, .nmakes = nmakes},
    .authority = final, .use_authority = authority || rule->nmap_makes || rule->reads_from_entry,
    .version = options->version, .version_data = options->version_data, .source_version = version,
    .receipt = receipt
  };
  return TC_ADMISSION_PREPARED;
}

tc_admission_status tc_prepare_admission(tr_state *state, const tc_call_rule *rules,
                                        size_t nrules, uint32_t judgment, tr_term input,
                                        size_t work, const tc_admission_options *options,
                                        tc_prepared_admission **proposal, tc_call_report *report) {
  if (!proposal) {
    if (report) *report = (tc_call_report){.verdict = TR_NO_VERDICT};
    return TC_ADMISSION_UNAVAILABLE;
  }
  *proposal = NULL;
  tc_prepared_admission pending;
  tc_admission_status status = prepare_admission(state, rules, nrules, judgment, input, work, options, &pending, report);
  if (status == TC_ADMISSION_PREPARED) {
    *proposal = resize(NULL, 1, sizeof pending);
    **proposal = pending;
  }
  return status;
}

bool tc_admission_inspect(const tc_prepared_admission *proposal, tc_admission_view *view) {
  if (!proposal || !view || proposal->finished) return false;
  *view = (tc_admission_view){.entry = proposal->entry, .firing = proposal->firing,
    .make_spaces = proposal->authority.make_spaces, .explicit_takes = proposal->explicit_takes,
    .replaced = proposal->receipt.replaced, .nreplaced = proposal->receipt.nreplaced};
  return true;
}

static tc_admission_status current_admission(const tr_state *state, const tc_prepared_admission *proposal) {
  if (!matching_cut(proposal->entry, tr_state_capture(state))) return TC_ADMISSION_STALE;
  tc_admission_status source = check_source_version(proposal->version, proposal->version_data, proposal->source_version);
  if (source != TC_ADMISSION_PREPARED) return source;
  return matching_cut(proposal->entry, tr_state_capture(state)) ? TC_ADMISSION_PREPARED : TC_ADMISSION_STALE;
}

tc_admission_status tc_check_admission(tr_state *state, const tc_prepared_admission *proposal) {
  if (!state || !proposal || proposal->finished || proposal->owner != (uintptr_t)state)
    return TC_ADMISSION_UNAVAILABLE;
  tc_admission_status current = current_admission(state, proposal);
  if (current != TC_ADMISSION_PREPARED) return current;
  const tr_firing_ext *authority = proposal->use_authority ? &proposal->authority : NULL;
  tr_verdict verdict = tr_admits_ext(state, &proposal->firing, authority, NULL);
  current = current_admission(state, proposal);
  if (current != TC_ADMISSION_PREPARED || verdict == TR_ADMITTED) return current;
  return admission_status(verdict);
}

tc_admission_status tc_publish_admission(tr_state *state, tc_prepared_admission *proposal,
                                        tr_verdict review, tc_call_commit *receipt) {
  if (receipt) *receipt = (tc_call_commit){0};
  if (!state || !proposal || proposal->finished || proposal->owner != (uintptr_t)state)
    return TC_ADMISSION_UNAVAILABLE;
  proposal->finished = true;
  if (review != TR_ADMITTED) return admission_status(review);
  tc_admission_status source = current_admission(state, proposal);
  if (source != TC_ADMISSION_PREPARED) return source;

  size_t nmakes = proposal->firing.nmakes;
  if (receipt && nmakes) proposal->receipt.made = resize(NULL, nmakes, sizeof *proposal->receipt.made);
  tr_result effect = {.made = proposal->receipt.made};
  const tr_firing_ext *authority = proposal->use_authority ? &proposal->authority : NULL;
  tr_verdict verdict = tr_fire_ext(state, &proposal->firing, authority, &effect);
  if (verdict == TR_ADMITTED && receipt) {
    proposal->receipt.after = tr_state_revision(state);
    proposal->receipt.nmade = nmakes;
    *receipt = proposal->receipt;
    proposal->receipt = (tc_call_commit){0};
  }
  return admission_status(verdict);
}

static void release_prepared_admission(tc_prepared_admission *proposal) {
  free((void *)proposal->firing.takes);
  free((void *)proposal->firing.makes);
  free((void *)proposal->authority.make_spaces);
  free(proposal->receipt.replaced);
  free(proposal->receipt.made);
}

void tc_prepared_admission_free(tc_prepared_admission *proposal) {
  if (!proposal) return;
  release_prepared_admission(proposal);
  free(proposal);
}

tc_call_report tc_run_admission_with(tr_state *state, const tc_call_rule *rules,
                                     size_t nrules, uint32_t judgment, tr_term input,
                                     size_t work, const tr_firing_ext *authority,
                                     const tc_call_provider *providers, size_t nproviders) {
  tc_admission_options options = {.authority = authority, .providers = providers, .nproviders = nproviders};
  tc_prepared_admission proposal;
  tc_call_report report;
  tc_admission_status status = prepare_admission(state, rules, nrules, judgment, input, work, &options,
                                                 &proposal, &report);
  if (status == TC_ADMISSION_PREPARED)
    status = tc_publish_admission(state, &proposal, TR_ADMITTED, &report.commit);
  release_prepared_admission(&proposal);
  switch (status) {
  case TC_ADMISSION_PUBLISHED: report.verdict = TR_ADMITTED; break;
  case TC_ADMISSION_REFUSED: report.verdict = TR_REFUSED; break;
  case TC_ADMISSION_EXHAUSTED: report.verdict = TR_BUDGET_EXHAUSTED; break;
  default: report.verdict = TR_NO_VERDICT; break;
  }
  return report;
}

/* ---- signature-derived traversal ---- */

static tr_term tuple(tr_ctx *ctx, const tr_term *items, uint32_t n) {
  return tr_app(ctx, tr_symbol(ctx, "arguments", n), items);
}

static bool written_head(const tc_traversal *w, const char *head) {
  for (size_t i = 0; i < w->nwritten; ++i)
    if (w->written[i] && !strcmp(w->written[i], head)) return true;
  return false;
}

/* An argument opened at fresh names first, first+1, ... (the first `depth` of them). */
static tr_term field_opened(tr_ctx *ctx, tr_term local, uint32_t depth, uint32_t first) {
  if (!depth) return local;
  tr_term small[8];
  tr_term *names = depth <= 8 ? small : resize(NULL, depth, sizeof *names);
  for (uint32_t i = 0; i < depth; ++i) names[i] = tr_fresh(ctx, first + i);
  tr_term opened = tr_apply(ctx, local, names, depth);
  if (names != small) free(names);
  return opened;
}

/* (arguments p_1 ... p_k walked), the p_i the locals 0..k-1. */
static tr_term walk_call_input(tr_ctx *ctx, const tc_traversal *w, tr_term walked) {
  uint32_t k = w->passed;
  tr_term *items = resize(NULL, (size_t)k + 2, sizeof *items);
  for (uint32_t i = 0; i < k; ++i) items[i] = tr_local(ctx, i);
  items[k] = walked;
  tr_term in = tuple(ctx, items, k + 1);
  free(items);
  return in;
}

/* The input (arguments p_1 ... p_k (HEAD x_1 ... x_n)), each argument a plain local: its binders are
 * checked by goals, so that under eta a term that is no binder does not pass (w11 FC-4). */
static tr_term walk_input(tr_ctx *ctx, const tc_traversal *w, const tc_ctor *c) {
  uint32_t k = w->passed, n = c->nfields;
  tr_term *args = resize(NULL, (size_t)n + 1, sizeof *args);
  for (uint32_t i = 0; i < n; ++i) args[i] = tr_local(ctx, k + i);
  tr_term walked = tr_app(ctx, tr_symbol(ctx, c->head, n), args);
  free(args);
  return walk_call_input(ctx, w, walked);
}

/* A constructor that makes a rule: of the target sort, with a head, with its fields given. */
static bool ctor_usable(const tc_traversal *w, const tc_ctor *c) {
  return c->sort == w->target && c->head && (c->nfields == 0 || c->fields);
}

/* An earlier constructor that makes a rule has the head and arity: the first counts (w11 FC-9b:
 * a skipped constructor shadowed a valid one). */
static bool same_ctor_before(const tc_traversal *w, size_t i) {
  for (size_t j = 0; j < i; ++j)
    if (ctor_usable(w, &w->ctors[j]) && w->ctors[j].nfields == w->ctors[i].nfields &&
        !strcmp(w->ctors[j].head, w->ctors[i].head))
      return true;
  return false;
}

/* The goals every rule of a constructor starts with: each argument under d binders is d binders,
 * opened one at a time at the argument's own fresh names. Returns the number of goals written. */
/* The binders of an argument the rules open: at most TC_TRAVERSAL_MAX_DEPTH. */
static uint32_t opened_depth(const tc_field *f) {
  return f->depth < TC_TRAVERSAL_MAX_DEPTH ? f->depth : TC_TRAVERSAL_MAX_DEPTH;
}

/* An argument declared under more binders than the engine opens. */
static bool past_bound(const tc_ctor *c) {
  for (uint32_t f = 0; f < c->nfields; ++f)
    if (c->fields[f].depth > TC_TRAVERSAL_MAX_DEPTH) return true;
  return false;
}

static uint32_t binder_checks(tr_ctx *ctx, const tc_traversal *w, const tc_ctor *c, tc_call_goal *g) {
  uint32_t at = 0, next = 0;
  for (uint32_t f = 0; f < c->nfields; ++f) {
    uint32_t depth = opened_depth(&c->fields[f]);
    for (uint32_t d = 0; d < depth; ++d)
      g[at++] = (tc_call_goal){.kind = TC_CALL_TERM_KIND,
        .as.shape = {TR_LAM, field_opened(ctx, tr_local(ctx, w->passed + f), d, next)}};
    next += depth;
  }
  /* an argument with all the binders the engine opens may have more: its bound is reached */
  if (past_bound(c)) g[at++] = (tc_call_goal){.kind = TC_CALL_CUTOFF};
  return at;
}

static uint32_t fresh_before(const tc_ctor *c, uint32_t f) {
  uint32_t n = 0;
  for (uint32_t i = 0; i < f; ++i) n += opened_depth(&c->fields[i]);
  return n;
}

size_t tc_traversal_rules(tr_ctx *ctx, const tc_traversal *w, tc_call_rule **out) {
  *out = NULL;
  if ((w->nctors && !w->ctors) || (w->nwritten && !w->written)) return 0;
  if (w->combine != TC_COMBINE_ALL && w->combine != TC_COMBINE_EMIT && w->combine != TC_COMBINE_ANY) return 0;
  size_t cap = 1, n = 0;
  for (size_t i = 0; i < w->nctors; ++i) cap += w->ctors[i].nfields + 1;
  tc_call_rule *rules = resize(NULL, cap, sizeof *rules);
  tr_term none = tuple(ctx, NULL, 0);
  uint32_t k = w->passed;
  for (size_t i = 0; i < w->nctors; ++i) {
    const tc_ctor *c = &w->ctors[i];
    if (!ctor_usable(w, c) || written_head(w, c->head) || same_ctor_before(w, i)) continue;
    uint32_t fresh = fresh_before(c, c->nfields), checks = 1, targets = 0;
    bool cut = past_bound(c);
    for (uint32_t f = 0; f < c->nfields; ++f) {
      checks += opened_depth(&c->fields[f]);
      targets += c->fields[f].sort == w->target;
    }
    tr_term in = walk_input(ctx, w, c);
    if (w->combine == TC_COMBINE_ALL) {
      tc_call_goal *g = resize(NULL, (size_t)checks + targets + 1, sizeof *g);
      uint32_t at = binder_checks(ctx, w, c, g);
      for (uint32_t f = 0; f < c->nfields && !cut; ++f) {
        if (c->fields[f].sort != w->target) continue;
        uint32_t depth = c->fields[f].depth, first = fresh_before(c, f);
        tc_scope *scope = NULL;
        if (depth) {
          /* the names this binder opened satisfy J, in the traversal's family; no other name does */
          scope = resize(NULL, depth, sizeof *scope);
          uint32_t family = w->family ? w->family : TC_TRAVERSAL_FAMILY;
          for (uint32_t d = 0; d < depth; ++d)
            scope[d] = (tc_scope){.kind = TC_SCOPE_WITH, .with = {family, w->judgment,
              walk_call_input(ctx, w, tr_fresh(ctx, first + d)), none}};
        }
        g[at++] = (tc_call_goal){.kind = TC_CALL_PREMISE, .as.call = {w->judgment,
          walk_call_input(ctx, w, field_opened(ctx, tr_local(ctx, k + f), depth, first)), none, scope, depth}};
      }
      rules[n++] = (tc_call_rule){.judgment = w->judgment, .locals = k + c->nfields, .fresh = fresh,
        .input = in, .output = none, .goals = g, .ngoals = at};
    } else {
      for (uint32_t f = 0; f < c->nfields; ++f) {
        if (c->fields[f].sort != w->target) continue;
        uint32_t depth = c->fields[f].depth, first = fresh_before(c, f);
        tc_call_goal *g = resize(NULL, (size_t)checks + 2, sizeof *g);
        uint32_t at = binder_checks(ctx, w, c, g);
        tr_term emitted = tr_local(ctx, k + c->nfields);
        tr_term answer = w->combine == TC_COMBINE_EMIT ? tuple(ctx, &emitted, 1) : none;
        if (!cut)
          g[at++] = (tc_call_goal){.kind = TC_CALL_PREMISE, .as.call = {w->judgment,
            walk_call_input(ctx, w, field_opened(ctx, tr_local(ctx, k + f), depth, first)), answer, NULL, 0}};
        uint32_t locals = k + c->nfields + (w->combine == TC_COMBINE_EMIT);
        uint32_t *depths = NULL;
        if (w->combine == TC_COMBINE_EMIT && fresh) {
          depths = resize(NULL, locals, sizeof *depths);
          for (uint32_t d = 0; d < locals; ++d) depths[d] = 0;
          depths[k + c->nfields] = fresh;
        }
        rules[n++] = (tc_call_rule){.judgment = w->judgment, .locals = locals, .fresh = fresh,
          .local_depths = depths, .input = in, .output = answer, .goals = g, .ngoals = at};
      }
    }
  }
  *out = rules;
  return n;
}

void tc_traversal_rules_free(tc_call_rule *rules, size_t nrules) {
  for (size_t i = 0; i < nrules; ++i) {
    for (size_t j = 0; j < rules[i].ngoals; ++j)
      if (rules[i].goals[j].kind == TC_CALL_PREMISE) free((void *)rules[i].goals[j].as.call.scope);
    free((void *)rules[i].goals);
    free((void *)rules[i].local_depths);
  }
  free(rules);
}
