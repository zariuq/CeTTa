/* Part of the scoped inference service. See tcalc_inference.c.
 *
 * The values of an inference. Its question is a closed term, and so is each
 * answer. As long as every local gets its value from one of these, no unknown
 * arises, and the frame has no world: `locals` are the values themselves, or
 * TR_NONE for a local without one (tcalc_closed.h). Where this decides nothing
 * the frame gets a world. Its locals are variables there, what has been found
 * so far is told as equations, and the solver looks at the same place again.
 *
 * This is right where terms are compared as they are written. An instance of a
 * collection with an unknown has to be put in its canonical form, so after the
 * first such collection (regroups) every frame goes on in a world. What a frame
 * has found before had none. */

/* Each name has the level after that of the name opened before it. */
static const uint32_t *opened_levels(run *r, uint32_t count) {
  uint32_t known = r->nopened_levels;
  if (count > known) {
    if (count < UINT32_MAX / 2 && count < 2 * known) count = 2 * known;
    r->opened_levels = resize(r->opened_levels, count, sizeof *r->opened_levels);
    for (uint32_t i = known; i < count; ++i) r->opened_levels[i] = r->root_level + i + 1;
    r->nopened_levels = count;
  }
  return r->opened_levels;
}

/* No variable reaches the level of the names from..to-1. Those before `shown` are all visible. */
static void hide_names(uint32_t *level, uint32_t from, uint32_t to, uint32_t *shown) {
  if (from < to && from < *shown) *shown = from;
  for (; from < to; ++from) level[from] = UINT32_MAX;
}

/* A replayed assumption can mention a name opened by its caller.
 * Recreate the very same visible levels as a new rule at this call. */
static bool open_scope(run *r, frame *f, const request *called, uint32_t first,
                       uint32_t top, uint32_t locals) {
  uint32_t base = tr_names(r->snapshot), count = top - base, unknowns = called->unknowns;
  f->world = tr_state_fork_frame(r->snapshot);
  tr_firing extend = {.locals = unknowns + locals, .fresh = count};
  tr_result opened = {.locals = unknowns ? resize(NULL, (size_t)unknowns + locals, sizeof *opened.locals) : f->locals};
  f->first_name = first;
  bool open = f->world && admit(r, f, &extend, NULL, &opened);
  if (unknowns) {
    if (open && locals) memcpy(f->locals, opened.locals + unknowns, locals * sizeof *f->locals);
    free(opened.locals);
  }
  if (!open) return false;
  if (!count) return true;
  /* A numeric name may lie in the arena without belonging to this scope. */
  uint32_t *level = tr_state_open_name_levels(f->world, base, count);
  memcpy(level, opened_levels(r, count), count * sizeof *level);
  const TcNumbers *n = r->contexts->numbers;
  uint32_t outer = first < top ? first : top, shown = count, end;
  for (uint32_t from = tc_numbers_gap(n, called->visible, base); from < outer; from = tc_numbers_gap(n, called->visible, end)) {
    uint32_t rank = tc_numbers_rank(n, called->visible, from);
    end = rank < tc_numbers_count(n, called->visible) ? tc_numbers_at(n, called->visible, rank) : outer;
    hide_names(level, from - base, (end < outer ? end : outer) - base, &shown);
    if (end >= outer) break;
  }
  if (!base) tr_state_order_names(f->world, shown);
  return true;
}

/* The names of an inference have smaller numbers. */
static uint32_t inference_names(const run *r, const frame *f) {
  uint32_t fresh = r->rules[f->rule].fresh;
  return fresh ? f->first_name + fresh : question_of(f)->names;
}

/* How terms are compared does not depend on what the inference has found. */
static const tr_state *comparing_state(const run *r, const frame *f) { return f->world ? f->world : r->snapshot; }

/* Where the names are opened one below the other a local sees all up to its
 * own depth. A local below a later sibling stands for a function of the names
 * on its path (local_at). */
static bool on_a_branch(const run *r, const frame *f, uint32_t local) {
  const uint32_t *depths = r->rules[f->rule].local_depths;
  return depths && depths[local] > f->prefix;
}

static bool tell_values(run *r, frame *f, const tr_term *values) {
  const tc_call_rule *rule = &r->rules[f->rule];
  tr_eq *found = NULL;
  size_t count = 0, cap = 0;
  for (uint32_t i = 0; i < rule->locals; ++i)
    if (values[i]) PUSH(found, count, cap, ((tr_eq){local_at(rule, f, i), values[i]}));
  tr_firing tell = {.tells = found, .ntells = count};
  bool told = !count || admit(r, f, &tell, NULL, NULL);
  free(found);
  return told;
}

static void open_unknowns(run *r, frame *f, const request *q);

/* The number of the variable that is its first local, in a frame with a world. */
static uint32_t first_local(const run *r, const frame *f) { return tr_vars(r->snapshot) + question_of(f)->unknowns; }

/* Give the frame a world. In an EACH goal the present member stands in the
 * place of its local, until the goal ends. */
static bool open_world(run *r, frame *f) {
  if (f->world) return true;
  f->formed = false; /* its values are not found by matching alone any more */
  const tc_call_rule *rule = &r->rules[f->rule];
  const request *called = question_of(f);
  uint32_t base = tr_names(r->snapshot);
  tr_term *values = f->locals, present = TR_NONE;
  uint32_t member = f->each_list ? rule->goals[f->next].as.each.member : 0;
  if (f->each_list) {
    present = values[member];
    values[member] = f->each_saved;
  }
  f->locals = resize(NULL, (size_t)rule->locals + 1, sizeof *f->locals);
  bool open = open_scope(r, f, called, f->first_name, inference_names(r, f), rule->locals);
  for (uint32_t i = 0; open && i < rule->locals; ++i) {
    uint32_t depth = rule->local_depths ? rule->local_depths[i] : 0;
    uint32_t level = depth && depth <= f->prefix ? f->first_name - base + depth : called->names - base;
    tr_state_set_var_level(f->world, tr_term_index(tr_state_ctx(f->world), f->locals[i]), r->root_level + level);
  }
  if (open && called->goal) open_unknowns(r, f, called);
  if (!open || !tell_values(r, f, values)) {
    /* no memory for it: the values stay as they are */
    tr_state_free(f->world);
    f->world = NULL;
    free(f->locals);
    f->locals = values;
    if (f->each_list) values[member] = present;
    r->undecided = true;
    return false;
  }
  if (f->each_list) {
    f->each_saved = f->locals[member];
    f->locals[member] = present;
  }
  free(values);
  return true;
}

/* Another term can have the number of one that is gone. */
static void index_collected(TcTermReader *reader) {
  TcInferenceIndex *x = (TcInferenceIndex *)reader;
  if (x->closed) tc_closed_clear(x->closed);
  free_stack_program(x->stack);
  x->stack = NULL;
  if (x->conclusions) tc_conclusions_forget(x->conclusions);
  let_go_of_contexts(x);
}

/* What is known of closed terms, for all runs over a list of inferences with one table of terms. NULL where terms
 * are not compared as they are written. */
static TcClosed *closed_terms(TcInferenceIndex *x, const tr_state *snapshot) {
  tr_ctx *ctx = tr_state_ctx(snapshot);
  if (!x->terms) {
    x->terms = tr_ctx_table(ctx);
    tc_add_reader(x->terms, &x->reader, index_collected);
  }
  if (!free_comparison(snapshot)) return NULL;
  if (!x->closed) x->closed = tc_closed_new(ctx);
  return x->closed;
}

/* The same as one_arity, found once for each inference. */
static bool known_arity(run *r, size_t rule) {
  TcInferenceIndex *x = r->index;
  if (rule >= x->arities) {
    size_t count = x->arities ? 2 * x->arities : 16;
    while (count <= rule) count *= 2;
    x->arity = resize(x->arity, count, sizeof *x->arity);
    memset(x->arity + x->arities, 0, (count - x->arities) * sizeof *x->arity);
    x->arities = count;
  }
  if (!x->arity[rule]) x->arity[rule] = one_arity(r, rule, tr_state_ctx(r->snapshot)) ? ONE_ARITY : SEVERAL_ARITIES;
  return x->arity[rule] == ONE_ARITY;
}

static bool has_no_world(const run *r, const frame *f) { return !f->world && !regroups(r); }

static TcClosedPlace values_of(run *r, const frame *f) {
  const tc_call_rule *rule = &r->rules[f->rule];
  return (TcClosedPlace){.values = f->locals, .first = f->first_name, .opened = rule->fresh, .depths = rule->local_depths,
                         .parents = rule->fresh_parents, .one_arity = known_arity(r, f->rule),
                         .names = r->contexts->names};
}

/* A term of the inference can have the names of the state and no others. */
static uint32_t scheme_of(const run *r, tr_term term) {
  return tr_term_names(tr_state_ctx(r->snapshot), term) > tr_names(r->snapshot) ? 0 : tc_closed_scheme(r->closed, term);
}

/* The three questions about values. OPEN if they do not decide it: nothing is changed then. The solver has read the
 * values that they give. */

static TcClosedAnswer fill_at(run *r, const TcClosedPlace *place, tr_term operand, tr_term *value) {
  uint32_t missing;
  TcClosedAnswer answer = tc_closed_fill(r->closed, scheme_of(r, operand), place, value, &missing);
  *value = read_term(r->contexts, *value);
  return answer == TC_CLOSED_YES && !*value ? TC_CLOSED_OPEN : answer;
}

static TcClosedAnswer match_at(run *r, const TcClosedPlace *place, tr_term pattern, tr_term value) {
  TcClosedAnswer answer = tc_closed_match(r->closed, scheme_of(r, pattern), place, value);
  if (answer == TC_CLOSED_YES && !tc_closed_read_values(r->closed, place)) tc_out_of_memory();
  return answer;
}

/* A side with unknowns takes them from the other one. */
static TcClosedAnswer equal_at(run *r, const TcClosedPlace *place, tr_eq sides) {
  tr_term left, right;
  bool left_known = fill_at(r, place, sides.left, &left) == TC_CLOSED_YES;
  bool right_known = fill_at(r, place, sides.right, &right) == TC_CLOSED_YES;
  if (left_known && right_known) return tc_closed_same(r->closed, left, right);
  if (left_known) return match_at(r, place, sides.right, left);
  return right_known ? match_at(r, place, sides.left, right) : TC_CLOSED_OPEN;
}

/* The same for the values of a frame. */

static TcClosedAnswer fill_values(run *r, const frame *f, tr_term operand, tr_term *value) {
  if (!has_no_world(r, f)) return TC_CLOSED_OPEN;
  TcClosedPlace place = values_of(r, f);
  return fill_at(r, &place, operand, value);
}

static TcClosedAnswer match_values(run *r, const frame *f, tr_term pattern, tr_term value) {
  if (!has_no_world(r, f)) return TC_CLOSED_OPEN;
  TcClosedPlace place = values_of(r, f);
  return match_at(r, &place, pattern, value);
}

static TcClosedAnswer equal_values(run *r, const frame *f, tr_eq sides) {
  if (!has_no_world(r, f)) return TC_CLOSED_OPEN;
  TcClosedPlace place = values_of(r, f);
  return equal_at(r, &place, sides);
}

/* The same, with a world for the frame where they decide nothing. NO then also says that there is no memory for it,
 * which leaves the inference undecided. */
static TcClosedAnswer or_world(run *r, frame *f, TcClosedAnswer answer) {
  return answer == TC_CLOSED_OPEN && !open_world(r, f) ? TC_CLOSED_NO : answer;
}

/* The value of an operand of this judgment, or of none. Without one `value` is what the frame knows of the operand,
 * or TR_NONE. */
static bool operand_value(run *r, frame *f, uint32_t mode, tr_term operand, tr_term *value) {
  *value = TR_NONE;
  TcClosedAnswer filled = or_world(r, f, fill_values(r, f, operand, value));
  if (filled != TC_CLOSED_OPEN) return filled == TC_CLOSED_YES;
  uint32_t names;
  *value = open_term(r, f, operand);
  return resolve_closed(r, f->world, value, &names) && canonical_value(r, mode, value);
}
