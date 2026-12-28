/* Part of the scoped inference service. See tcalc_inference.c.
 *
 * Questions with unknowns.
 *
 * An unknown of an inference can stand in the input of a premise before
 * anything has given it a value. The premise then asks for all its values. What
 * is known of the output by then belongs to the question as well, since it can
 * decide what the unknowns are. They are numbered in the order in which they
 * come in the question, so two questions that differ only in the names of
 * their unknowns are one, and stand once in the table.
 *
 * The question goes through the queue like any other. The first variables of
 * its frames are its unknowns, and the conclusion of an inference is unified
 * with it. An answer says what the unknowns have become. What is unknown even
 * then stands for every value of its sort. It is numbered in the same way, and
 * who waits for the answer reads it with variables of his own.
 *
 * No value of the unknowns makes two terms equal that cannot be unified. So if
 * such a question ends without an answer and nothing was left undecided, it has
 * no answer for any values.
 *
 * The steps behind such an answer have unknowns, and no derivation is made of
 * them as they stand. When a question without unknowns gets an answer, each
 * step that this one rests on is written with the values that have been found,
 * and looked at like any other step (closed_answer).
 *
 * The outermost question can keep unknowns in its answer. A name of the sort
 * stands for each of them then, and the derivation is one in a context that
 * binds these names: it holds for every value (show_answer). */

/* An answer with the mark OPEN_ANSWER is one of `open`, and its number there is the rest. */
struct open_answer {
  /* Its output is what the answer says: the values of the unknowns of its question, as a tuple, or its output if the
   * question has none. What it leaves unknown are the locals 0, 1, ... of its terms. */
  answer_note note;
  tc_call_evidence step;
  size_t question;
  TcNumberSet *names;
  tr_term *given;  /* by parent: what its unknowns are here, as a tuple, or NONE if it has none */
  tr_term values;  /* of the parameters of the inference, as a tuple, or NONE */
  uint32_t left;   /* so many unknowns are left. The step can have more of them than the answer mentions */
  TcTerm *sorts;   /* of each of them, or zero where that is not known */
  uint32_t *reach; /* what names each of them can have, see reach_at, or NULL if all have all those of the question */
  size_t closed;   /* the step behind it, if that has no unknowns (record_end), or zero */
};

static const open_answer *open_answer_of(const run *r, size_t answer) { return &r->open[answer & ~(size_t)OPEN_ANSWER]; }

static answer_note open_note(const run *r, size_t answer) { return open_answer_of(r, answer)->note; }

static bool has_application(const run *r, tr_term term) {
  return (r->terms->node[term].binder_flags & (TC_INFO_KNOWN | TC_INFO_HAS_APPLICATION)) != TC_INFO_KNOWN;
}

/* Whether this is the outermost question of all, and not what a condition wants to be absent. */
static bool outermost(const run *r, size_t question) { return !r->waiting && question == r->root; }

static void free_open_answers(run *r) {
  for (size_t i = 0; i < r->nopen; ++i) {
    free_step(&r->open[i].step);
    free(r->open[i].names);
    free(r->open[i].given);
    free(r->open[i].reach);
    free(r->open[i].sorts);
  }
  free(r->open);
  free(r->written.slots);
  free(r->ways.slots);
  free(r->shown.slots);
}

static tr_term tuple_of(tr_ctx *ctx, const tr_term *items, size_t count) {
  return count ? tr_app(ctx, tr_symbol(ctx, TR_TUPLE, (uint32_t)count), items) : TR_NONE;
}

/* The unknowns of some terms, numbered in the order in which they come in them. Or, with a set of names, they stay as
 * they are and the names in the terms become their ranks in it. Or each local gets the value that is given for it. */
typedef struct {
  TcTermMemo made;       /* by part: the same with the numbers of its unknowns */
  tr_term *unknowns;     /* the variables that they are in the world */
  size_t count, cap;
  bool local;            /* they become locals, not variables from `first` on */
  uint32_t first;
  TcNumberSet names;     /* or zero */
  const tr_term *values; /* or NULL */
} numbering;

static void free_numbering(numbering *n) {
  free(n->made.slots);
  free(n->unknowns);
}

/* A part without unknowns. */
static tr_term numbered_closed(run *r, const numbering *n, tr_term part) {
  return n->names ? renamed_term(r->contexts, n->names, part, false) : part;
}

/* A term with the numbers of its unknowns. TR_NONE without memory for it. */
static tr_term numbered(run *r, numbering *n, tr_term term) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  if (!term || tc_ground(r->terms, term)) return term ? numbered_closed(r, n, term) : term;
  open_part *parts = NULL;
  size_t depth = 0, cap = 0;
  PUSH(parts, depth, cap, ((open_part){.part = term}));
  while (depth) {
    open_part *at = &parts[depth - 1];
    tr_term t = at->part, made;
    uint32_t arity = tr_term_arity(ctx, t);
    if (tr_term_kind(ctx, t) == TR_VAR || tr_term_kind(ctx, t) == TR_LOCAL) {
      if (n->values) remember(&n->made, t, n->values[tr_term_index(ctx, t)]);
      else if (n->names) remember(&n->made, t, t);
      else if (!tc_memo_get(&n->made, t)) {
        uint32_t number = (uint32_t)n->count;
        PUSH(n->unknowns, n->count, n->cap, t);
        remember(&n->made, t, n->local ? tr_local(ctx, number) : tr_var(ctx, n->first + number));
      }
      --depth;
      continue;
    }
    for (; at->next < arity; ++at->next) {
      tr_term part = tr_term_arg(ctx, t, at->next);
      if (!tc_ground(r->terms, part) && !tc_memo_get(&n->made, part)) break;
    }
    if (at->next < arity) {
      PUSH(parts, depth, cap, ((open_part){.part = tr_term_arg(ctx, t, at->next)}));
      continue;
    }
    tr_term few[8], *items = arity <= 8 ? few : resize(NULL, arity, sizeof *items);
    bool all = true;
    for (uint32_t i = 0; i < arity; ++i) {
      tr_term part = tr_term_arg(ctx, t, i);
      items[i] = !tc_ground(r->terms, part) ? tc_memo_get(&n->made, part) : numbered_closed(r, n, part);
      all = all && items[i];
    }
    made = !all ? TR_NONE :
      tr_term_kind(ctx, t) == TR_LAM ? tr_lam(ctx, items[0]) : tr_app(ctx, tr_term_symbol(ctx, t), items);
    if (items != few) free(items);
    if (!made) break;
    remember(&n->made, t, made);
    --depth;
  }
  free(parts);
  return depth ? TR_NONE : tc_memo_get(&n->made, term);
}

/* What the frame knows of a term, with the numbers of its unknowns. False if that is not known. */
static bool numbered_operand(run *r, const frame *f, numbering *n, tr_term *term) {
  if (!*term) return true;
  if (!resolve_operand(r, f->world, term)) return false;
  *term = numbered(r, n, *term);
  return *term != TR_NONE;
}

/* ---- The names that an unknown can have ----
 * A value has no name that was opened below its unknown. The names of a question
 * were opened in the order of their numbers, so what an unknown can have are
 * all of them up to one: its reach is the number of this one behind those of
 * the state, counted from one, or zero. */

static uint32_t reach_of(const run *r, TcNumberSet names) {
  const TcNumbers *n = r->contexts->numbers;
  uint32_t count = tc_numbers_count(n, names);
  return count ? tc_numbers_at(n, names, count - 1) - tr_names(r->snapshot) + 1 : 0;
}

/* Those of the names that a variable of the frame can have. */
static TcNumberSet names_seen(const run *r, const frame *f, TcNumberSet names, tr_term variable) {
  if (!names) return 0;
  TcNumbers *n = r->contexts->numbers;
  uint32_t level = tr_state_var_level(f->world, tr_term_index(tr_state_ctx(f->world), variable));
  uint32_t count = tc_numbers_count(n, names);
  while (count && tr_state_name_level(f->world, tc_numbers_at(n, names, count - 1)) > level) --count;
  return count ? tc_numbers_below(n, names, tc_numbers_at(n, names, count - 1) + 1) : 0;
}

/* The unknowns of a question, as they stand in it. */
static tr_term sought_by(const run *r, const request *q) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  tr_term few[8], *variables = q->unknowns <= 8 ? few : resize(NULL, q->unknowns, sizeof *variables);
  for (uint32_t i = 0; i < q->unknowns; ++i) variables[i] = tr_var(ctx, tr_vars(r->snapshot) + i);
  tr_term sought = tuple_of(ctx, variables, q->unknowns);
  if (variables != few) free(variables);
  return sought;
}

/* The unknowns of the question are the first variables of its frames. */
static void open_unknowns(run *r, frame *f, const request *q) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  uint32_t all = reach_of(r, q->visible);
  for (uint32_t i = 0; i < q->unknowns; ++i) {
    uint32_t reach = q->reach ? (uint32_t)tr_term_code(ctx, tr_term_arg(ctx, q->reach, i)) : all;
    tr_state_set_var_level(f->world, tr_vars(r->snapshot) + i, r->root_level + reach);
  }
}

/* ---- Asking ---- */

/* Whether questions of the judgment can have unknowns. Their inferences have to compare terms as they are written, and
 * nobody counts the derivations of an answer. */
static bool asks_with_unknowns(run *r, uint32_t judgment) {
  if (!r->closed || regroups(r) || r->views.written || r->views.every_derivation || r->limit) return false;
  if (judgment == r->views.computation) return r->views.lists_ends;
  const TcInferenceIndex *x = rule_index(r);
  return judgment < x->judgments && !x->of[judgment].produced;
}

/* The question of a premise as it is known, with unknowns. With `own` it has names of its own, and those in `reached`
 * are the ones of the frame under which its answers are read. False if there can be no answer, or if the frame is left
 * undecided. */
static bool open_question(run *r, frame *f, uint32_t judgment, tr_term input, tr_term output, TcNumberSet facts, bool own_names,
                          request *child, TcNumberSet *reached, uint32_t *in_input) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  tc_contexts *t = r->contexts;
  TcNumbers *names = t->numbers;
  numbering n = {.first = tr_vars(r->snapshot)};
  *child = (request){.judgment = judgment, .input = input, .expected = output, .sorts = NOT_FORMED,
                     .by_inferences = r->requests[f->request].by_inferences};
  *reached = 0;
  bool known = numbered_operand(r, f, &n, &child->input);
  *in_input = (uint32_t)n.count;
  known = known && numbered_operand(r, f, &n, &child->expected);
  child->unknowns = (uint32_t)n.count;
  if (known) f->sought = tuple_of(ctx, n.unknowns, n.count);
  TcNumberSet own = question_of(f)->visible, asked = known ? tc_names_of(t->names, child->input) : 0;
  for (uint32_t i = 0; i < r->rules[f->rule].fresh; ++i) own = tc_numbers_add(names, own, f->first_name + i);
  TcNumberSet *seen = n.count ? resize(NULL, n.count, sizeof *seen) : NULL;
  for (size_t i = 0; i < n.count; ++i) {
    seen[i] = names_seen(r, f, own, n.unknowns[i]);
    asked = tc_numbers_union(names, asked, seen[i]);
  }
  free_numbering(&n);
  own_context mine = {.context = context_of_facts(t, facts), .count = UNORDERED_NAMES};
  if (known && own_names) mine = context_of_question(r, judgment, facts, asked);
  child->context = mine.context;
  /* an answer has the names of its question only */
  TcNumberSet counted = tc_numbers_union(names, asked, own_names ? 0 : child->context->names);
  if (known && own_names && mine.count != UNORDERED_NAMES) {
    counted = mine.names;
    for (uint32_t i = 0; !mine.names && i < mine.count; ++i) counted = tc_numbers_add(names, counted, i);
  }
  if (known && child->expected && !tc_numbers_within(names, tc_names_of(t->names, child->expected), counted)) {
    free(seen);
    return false;
  }
  if (known && mine.names) {
    numbering ranks = {.names = mine.names};
    child->input = numbered(r, &ranks, child->input);
    child->expected = numbered(r, &ranks, child->expected);
    free_numbering(&ranks);
  }
  known = known && child->input && (!output || child->expected);
  tr_term *codes = known && counted ? resize(NULL, n.count, sizeof *codes) : NULL;
  child->visible = 0;
  for (TcNumbersWalk w = tc_numbers_walk(counted); known && tc_numbers_step(names, &w);)
    for (; w.bits; w.bits &= w.bits - 1) {
      uint32_t name = w.word * 64 + tc_low_bit(w.bits);
      if (name >= tr_names(r->snapshot))
        child->visible = tc_numbers_add(names, child->visible, mine.names ? tc_numbers_rank(names, mine.names, name) : name);
    }
  bool all = true;
  for (size_t i = 0; codes && i < n.count; ++i) {
    TcNumberSet there = 0;
    for (TcNumbersWalk w = tc_numbers_walk(seen[i]); tc_numbers_step(names, &w);)
      for (; w.bits; w.bits &= w.bits - 1) {
        uint32_t name = w.word * 64 + tc_low_bit(w.bits);
        there = tc_numbers_add(names, there, mine.names ? tc_numbers_rank(names, mine.names, name) : name);
      }
    all = all && there == child->visible;
    codes[i] = tr_code(ctx, reach_of(r, there));
  }
  child->reach = codes && !all ? tuple_of(ctx, codes, n.count) : TR_NONE;
  free(codes);
  free(seen);
  tr_term key[3] = {child->input};
  size_t parts = 1;
  if (child->expected) key[parts++] = child->expected;
  if (child->reach) key[parts++] = child->reach;
  child->goal = known ? tuple_of(ctx, key, parts) : TR_NONE;
  if (!child->goal || !f->sought) {
    r->undecided = true;
    return false;
  }
  *reached = mine.names;
  return true;
}

/* A derivation says what was found for an unknown in an input: these are the first ones that are sought. */
static void note_sought(run *r, frame *f, uint32_t count) {
  tr_ctx *ctx = tr_state_ctx(f->world);
  for (uint32_t i = 0; i < r->rules[f->rule].locals; ++i) {
    tr_term local = f->locals[i];
    bool sought = false;
    for (uint32_t k = 0; !sought && k < count; ++k) sought = tr_term_arg(ctx, f->sought, k) == local;
    if (sought) note_local(f, i, local);
  }
}

/* Whether a question can have these unknowns: that for a proof can have them in its end only. */
static bool unknowns_allowed(run *r, uint32_t judgment, tr_term *input) {
  if (judgment != r->views.computation) return true;
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  uint32_t last = tr_term_arity(ctx, *input);
  /* The sort annotation itself may depend on an unknown. Its written
   * representation exists only after the caller has supplied that sort. */
  for (uint32_t i = 0; i + 1 < last; ++i) {
    if (tc_ground(r->terms, tr_term_arg(ctx, *input, i))) continue;
    /* With equality, either operand can supply the known end. Steps
     * and directed paths still require the source. */
    if (last == 4 && i == 1 && tr_term_arg(ctx, *input, 2) == tr_const(ctx, "=") &&
        tc_ground(r->terms, tr_term_arg(ctx, *input, 3))) continue;
    return false;
  }
  return last > 0 && sorts_written(r, QUESTION_OPERAND, TR_NONE, input);
}

/* Ask a premise whose input has unknowns, in the context that its changes make, whose terms have to be known.
 * Otherwise `*asked` is false, and nothing has been decided. */
static bool ask_with_unknowns(run *r, frame *f, uint32_t judgment, tr_term input_template, tr_term output_template,
                              const tc_scope *changes, size_t count, bool *asked) {
  *asked = false;
  bool earlier = r->undecided;
  tr_term input = open_term(r, f, input_template), output = output_template ? open_term(r, f, output_template) : TR_NONE;
  tc_assumption *added = count ? resize(NULL, count, sizeof *added) : NULL;
  size_t nadded = 0;
  tr_term missing = TR_NONE;
  if (!input || !premise_changes(r, f, NULL, &missing, changes, count, added, &nadded) || !resolve_operand(r, f->world, &input) ||
      !unknowns_allowed(r, judgment, &input) || !term_visible(r, f, input, true)) {
    free(added);
    r->undecided = true;
    return false;
  }
  *asked = true;
  r->undecided = earlier;
  TcNumberSet facts = changed_facts(r->contexts, r->requests[f->request].context->facts, changes, count, added);
  request child;
  uint32_t in_input;
  if (!open_question(r, f, judgment, input, output, facts, r->own_names, &child, &f->reached, &in_input)) {
    free(added);
    return false;
  }
  note_sought(r, f, in_input);
  if (nadded) PUSH(r->result.contexts, r->result.ncontexts, r->context_cap, added);
  else free(added);
  f->waiting_scope = (tc_call_scope_use){.parent = f->nparents, .declarations = nadded ? added : NULL, .ndecls = nadded};
  uint32_t known = tc_triple_get(&r->known, judgment_key(judgment, child.by_inferences), child.goal, child.context->number);
  return await(r, f, known ? known_request(r, known - 1, r->snapshot) : open_new_request(r, r->snapshot, child, 0));
}

/* ---- Answers ---- */

/* Take an answer into the list of its question. `every`: it says all that can be asked. */
static void take_open_answer_of(run *r, size_t question, size_t answer, bool every) {
  request *q = &r->requests[question];
  take_answer(r, q, answer);
  if (every) {
    q->answered = q->ended = true;
    stop_work(r, q);
  }
  for (frame *f = q->waiting; f; f = f->after_there) enqueue(r, f, answer);
  if (every) dismiss(r, q);
}

/* What the unknowns that are left in an answer can have of the names of the question. */
static uint32_t *reach_left(const run *r, const frame *f, const numbering *n) {
  TcNumberSet names = question_of(f)->visible;
  uint32_t *reach = names && n->count ? resize(NULL, n->count, sizeof *reach) : NULL;
  bool all = true;
  for (size_t i = 0; reach && i < n->count; ++i) {
    TcNumberSet seen = names_seen(r, f, names, n->unknowns[i]);
    all = all && seen == names;
    reach[i] = reach_of(r, seen);
  }
  if (!all) return reach;
  free(reach);
  return NULL;
}

/* The sort of an unknown of the frame: that of the parameter that it stands for, or of what an answer has left open.
 * Zero if neither says it. */
static TcTerm sort_of_unknown(run *r, const frame *f, tr_term variable) {
  const tc_call_rule *rule = &r->rules[f->rule];
  const TcArgumentStream *values = &r->views.values;
  TcTerm sort = 0;
  for (uint32_t i = 0; values->domain && rule->check_parameters && !sort && i < rule->parameters; ++i) {
    tr_term value = f->locals[i];
    size_t work = r->work;
    if (tr_resolve_checked(f->world, value, &value) != TR_ADMITTED || value != variable) continue;
    if (values->domain(r->views.data, f->rule, f->world, f->locals, i, &work, &sort) != TR_ADMITTED) sort = 0;
    r->work = work < r->work ? work : r->work;
  }
  for (size_t i = 0; f->given && !sort && i < f->nparents; ++i) {
    if (!(f->parents[i] & OPEN_ANSWER) || !f->given[i]) continue;
    const open_answer *a = open_answer_of(r, f->parents[i]);
    for (uint32_t k = 0; a->sorts && !sort && k < a->left; ++k) {
      tr_term value = tr_term_arg(tr_state_ctx(f->world), f->given[i], k);
      if (tr_resolve_checked(f->world, value, &value) == TR_ADMITTED && value == variable) sort = a->sorts[k];
    }
  }
  return sort;
}

/* The step of the frame with this output, as far as it is known. */
static tc_call_evidence step_of_frame(const run *r, const frame *f, tr_term output) {
  const request *q = question_of(f);
  return (tc_call_evidence){.rule = f->rule, .input = q->input, .output = output,
    .parents = f->parents, .nparents = f->nparents, .reads = f->reads, .nreads = f->nreads,
    .computations = f->computations, .ncomputations = f->ncomputations, .context = q->ctx, .ncontext = q->nctx,
    .judgment = q->judgment, .first_name = f->first_name, .nfresh = r->rules[f->rule].fresh,
    .scope_uses = f->scope_uses, .nscope_uses = f->nscope_uses, .computation_uses = f->computation_uses,
    .absences = f->absences, .nabsences = f->nabsences, .member_reads = f->member_reads,
    .nmember_reads = f->nmember_reads, .bindings = f->bindings, .nbindings = f->nbindings};
}

/* The answer that this frame has found for its question, with the step behind it: its number, or zero if it is none.
 * The run then has the arrays of the frame.
 * `every` says whether it leaves all unknowns of the question as they are. */
static size_t open_answer_from(run *r, frame *f, tc_call_evidence step, tr_term said, bool *every) {
  const request *q = &r->requests[f->request];
  const tc_call_rule *rule = step.assumed ? NULL : &r->rules[f->rule];
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  numbering n = {.local = true};
  open_answer made = {.question = f->request, .step = step};
  bool ok = numbered_operand(r, f, &n, &said);
  size_t shown = n.count, answer = 0;
  ok = ok && numbered_operand(r, f, &n, &made.step.input) && numbered_operand(r, f, &n, &made.step.output);
  uint32_t parameters = rule && rule->check_parameters ? rule->parameters : 0;
  tr_term few[16], *values = parameters <= 16 ? few : resize(NULL, parameters, sizeof *values);
  for (uint32_t i = 0; ok && i < parameters; ++i) {
    values[i] = f->locals[i];
    ok = numbered_operand(r, f, &n, &values[i]);
  }
  for (size_t i = 0; ok && i < step.nbindings; ++i) ok = numbered_operand(r, f, &n, &step.bindings[i].value);
  for (size_t i = 0; ok && i < step.nabsences; ++i) ok = numbered_operand(r, f, &n, &step.absences[i].input);
  made.given = step.nparents ? resize(NULL, step.nparents, sizeof *made.given) : NULL;
  for (size_t i = 0; ok && i < step.nparents; ++i) {
    made.given[i] = f->given ? f->given[i] : TR_NONE;
    ok = numbered_operand(r, f, &n, &made.given[i]);
  }
  if (!ok || lacks_terms(r)) {
    ok = false;
    r->undecided = true;
  }
  /* a value with a name that the inference has opened is none for the question */
  ok = ok && term_visible(r, f, said, false) && term_visible(r, f, made.step.output, false);
  if (ok) {
    made.values = tuple_of(ctx, values, parameters);
    made.left = (uint32_t)n.count;
    made.reach = reach_left(r, f, &n);
    if (made.left && rule) {
      made.sorts = resize(NULL, made.left, sizeof *made.sorts);
      for (uint32_t i = 0; i < made.left; ++i) made.sorts[i] = sort_of_unknown(r, f, n.unknowns[i]);
    }
    made.names = f->parent_names;
    bool absent = on_absence(r, &step);
    made.note = (answer_note){.output = said, .asks = r->views.asks_nothing, .context = q->context->number, .on_absence = absent};
    if ((parameters && !made.values) || r->nopen >= OPEN_ANSWER) tc_out_of_memory();
    if (!step.assumed) give_away_arrays(f);
    answer = OPEN_ANSWER | r->nopen;
    PUSH(r->open, r->nopen, r->open_cap, made);
    *every = q->goal && shown == q->unknowns && shown == n.count && !made.reach;
    for (uint32_t i = 0; *every && i < q->unknowns; ++i) *every = tr_term_arg(ctx, said, i) == tr_local(ctx, i);
  } else free(made.given);
  if (values != few) free(values);
  free_numbering(&n);
  return answer;
}

/* What the answer of a frame says as its question has it: with the numbers of what is left unknown. */
static tr_term said_by(run *r, frame *f, tr_term said) {
  numbering n = {.local = true};
  bool ok = numbered_operand(r, f, &n, &said);
  free_numbering(&n);
  return ok ? said : TR_NONE;
}

/* Record it. The question can have it already. With `ends` the question ends if nothing more can be asked. */
static bool answer_with_unknowns(run *r, frame *f, tc_call_evidence step, tr_term said, bool ends) {
  bool every;
  tr_term known = said_by(r, f, said);
  if (!known) return false;
  if (answer_with(r, &r->requests[f->request], known, ANYTHING)) return true;
  size_t answer = open_answer_from(r, f, step, said, &every);
  if (answer) take_open_answer_of(r, f->request, answer, every && ends);
  return answer != 0;
}

/* An assumption answers a question with unknowns where it agrees with it. */
static void answer_by_assumptions(run *r, size_t id) {
  const request *q = &r->requests[id];
  const tc_assumption *own = q->ctx;
  size_t nown = q->nctx;
  uint32_t judgment = q->judgment;
  for (size_t i = 0; i < nown && !r->cut && !r->requests[id].ended; ++i) {
    if (own[i].judgment != judgment || own[i].family == TC_CALL_BINDING || !pay(r)) continue;
    q = &r->requests[id];
    frame f = {.home = r, .request = id, .rule = SIZE_MAX, .locals = resize(NULL, 1, sizeof *f.locals)};
    tc_call_evidence step = {.rule = TC_CALL_ASSUMED, .input = own[i].input, .output = own[i].output, .assumed = true,
      .context = own, .ncontext = nown, .judgment = judgment, .family = own[i].family, .assumption = i + 1};
    if (open_scope(r, &f, q, q->names, q->names, 0)) {
      open_unknowns(r, &f, q);
      if (equalize(r, &f, q->input, own[i].input) && (!q->expected || equalize(r, &f, q->expected, own[i].output)))
        answer_with_unknowns(r, &f, step, sought_by(r, q), !outermost(r, id));
    }
    clear_frame(&f);
  }
}

static size_t question_at(run *r, const request *open, tr_term input, const tc_context *context);

/* A producer has found an end: the claim is a question without unknowns, and its proof the answer to it. Who asked for the
 * ends gets this end. False if the step was not taken down. */
static bool record_end(run *r, size_t asked, tc_call_evidence proof, tr_term claim) {
  const request open = r->requests[asked];
  size_t id = question_at(r, &open, claim, open.context);
  request *q = &r->requests[id];
  size_t step = answer_with(r, q, proof.output, ANYTHING);
  bool taken = false;
  if (!step) {
    proof.input = claim;
    proof.context = q->ctx;
    proof.ncontext = q->nctx;
    if (!record_answer(r, q, proof, NULL, NULL, false, 0, false)) return false;
    taken = true;
    q = &r->requests[id];
    if (!q->open && q->answered) q->partial = q->first;
    step = answer_with(r, q, proof.output, ANYTHING);
  }
  frame f = {.home = r, .request = asked, .rule = SIZE_MAX, .locals = resize(NULL, 1, sizeof *f.locals)};
  if (step && open_scope(r, &f, &r->requests[asked], open.names, open.names, 0)) {
    open_unknowns(r, &f, &r->requests[asked]);
    tr_term said = equalize(r, &f, open.input, claim) ? said_by(r, &f, sought_by(r, &open)) : TR_NONE;
    bool every;
    if (said && !answer_with(r, &r->requests[asked], said, ANYTHING)) {
      tc_call_evidence shown = {.rule = TC_CALL_ASSUMED, .assumed = true, .input = claim, .output = proof.output, .judgment = open.judgment};
      size_t answer = open_answer_from(r, &f, shown, said, &every);
      if (answer) {
        open_answer *a = &r->open[answer & ~(size_t)OPEN_ANSWER];
        a->closed = step;
        a->note.on_absence = note_of(r, step).on_absence;
        take_open_answer_of(r, asked, answer, false);
      }
    }
  }
  clear_frame(&f);
  return taken;
}

/* The frame goes on with an answer that has unknowns: they are new variables here. */
static bool take_open_answer(run *r, frame *f, tr_term pattern, size_t answer) {
  const open_answer *a = open_answer_of(r, answer);
  if (!open_world(r, f)) return false;
  tr_ctx *ctx = tr_state_ctx(f->world);
  tr_term said = renamed_term(r->contexts, f->reached, a->note.output, true);
  tr_term asked = f->sought ? f->sought : open_term(r, f, pattern);
  if (!said || !asked) { r->undecided = true; return false; }
  uint32_t left = a->left, base = tr_names(r->snapshot), top = tr_names(f->world);
  uint32_t few_levels[8], *levels = left <= 8 ? few_levels : resize(NULL, left, sizeof *levels);
  tr_term few[8], *opened = left <= 8 ? few : resize(NULL, left, sizeof *opened);
  for (uint32_t i = 0; i < left; ++i) {
    levels[i] = r->root_level + (top - base);
    if (!a->reach) continue;
    uint32_t name = a->reach[i] + base - 1;
    levels[i] = !a->reach[i] ? r->root_level :
      tr_state_name_level(f->world, f->reached ? tc_numbers_at(r->contexts->numbers, f->reached, name) : name);
  }
  tr_eq same = {asked, said};
  tr_firing take = {.locals = left, .tells = &same, .ntells = 1};
  tr_firing_ext limits = {.local_levels = levels};
  tr_result result = {.locals = opened};
  bool taken = admit(r, f, &take, left ? &limits : NULL, &result);
  f->reply = taken ? tuple_of(ctx, opened, left) : TR_NONE;
  if (levels != few_levels) free(levels);
  if (opened != few) free(opened);
  return taken;
}

/* ---- The steps of a derivation ----
 * A value can have names that the open question did not have. The question of
 * the closed step then has them as well. Its other names keep their order but
 * not their numbers: name i of the open step becomes the i-th name of a set.
 * With such a name comes its binding, if the step that cites this one has it. */

/* An open step that is to be written, with these values of its unknowns. */
typedef struct {
  size_t answer;
  tr_term given;             /* the values, under the new names */
  TcNumberSet names;         /* these, or zero if all names stay as they are */
  const tc_context *context; /* of its question */
} open_step;

/* In place of an answer: with these values the step is none. */
#define NO_STEP UINT32_MAX

static uint32_t written_step(run *r, open_step s) {
  uint64_t key = (uint64_t)s.names << 32 | s.context->number;
  uint32_t way = tc_memo_get(&r->ways, key);
  return way ? tc_triple_get(&r->written, (uint32_t)s.answer, s.given, way) : 0;
}

static void note_written(run *r, open_step s, uint32_t answer) {
  uint64_t key = (uint64_t)s.names << 32 | s.context->number;
  uint32_t way = tc_memo_get(&r->ways, key);
  if (!way) remember(&r->ways, key, way = (uint32_t)r->ways.used + 1);
  if (!tc_triple_put(&r->written, (uint32_t)s.answer, s.given, way, answer)) tc_out_of_memory();
}

/* The names 0, 1, ..., so many of them. */
static TcNumberSet first_names(TcNumbers *n, uint32_t count) {
  TcNumberSet names = 0;
  for (uint32_t i = 0; i < count; ++i) names = tc_numbers_add(n, names, i);
  return names;
}

/* Name i of a set becomes the i-th name of `places`. */
static TcNumberSet placed_names(TcNumbers *n, TcNumberSet places, TcNumberSet names) {
  if (!places) return names;
  TcNumberSet placed = 0;
  for (uint32_t i = 0, count = tc_numbers_count(n, names); i < count; ++i)
    placed = tc_numbers_add(n, placed, tc_numbers_at(n, places, tc_numbers_at(n, names, i)));
  return placed;
}

/* The context under these names, with some assumptions more. */
static const tc_context *context_under(run *r, const tc_context *context, TcNumberSet names, TcNumberSet more) {
  tc_contexts *t = r->contexts;
  TcNumberSet facts;
  if (!placed_facts(t, names, context, &facts)) tc_out_of_memory();
  return context_of_facts(t, tc_numbers_union(t->numbers, facts, more));
}

/* What a context says of these names. If `ranks` is not zero it is said under the ranks in this set. */
static TcNumberSet bindings_of(run *r, const tc_context *context, TcNumberSet names, TcNumberSet ranks) {
  tc_contexts *t = r->contexts;
  TcNumbers *n = t->numbers;
  TcNumberSet found = 0;
  index_facts(t);
  for (uint32_t i = 0, count = tc_numbers_count(n, names); i < count; ++i) {
    TcNumberSet own = tc_numbers_common(n, context->facts, tc_memo_get(&t->binding, tc_numbers_at(n, names, i)));
    for (uint32_t k = 0, some = tc_numbers_count(n, own); k < some; ++k) {
      uint32_t fact = renamed_fact(t, ranks, tc_numbers_at(n, own, k), false);
      if (fact) found = tc_numbers_add(n, found, fact);
    }
  }
  return found;
}

/* The step behind an answer that a step cites under `*names`, with these values under the names of that step, which
 * stands in the context `around`. `*names` are then those under which the closed step is cited. */
static open_step step_behind(run *r, size_t answer, tr_term given, TcNumberSet moved, const tc_context *around,
                             TcNumberSet *names) {
  const open_answer *a = open_answer_of(r, answer);
  const request *q = &r->requests[a->question];
  tc_contexts *t = r->contexts;
  TcNumbers *n = t->numbers;
  open_step s = {.answer = answer, .given = given, .context = q->context};
  TcNumberSet used = given ? tc_names_of(t->names, given) : 0;
  if (!r->own_names) {
    /* what rests on an absence has the whole context */
    if (dependency_of(r, q->judgment).whole) used = tc_numbers_union(n, used, around->names);
    TcNumberSet bound = bindings_of(r, around, used, 0);
    s.names = moved;
    if (moved || !tc_numbers_within(n, bound, q->context->facts)) s.context = context_under(r, q->context, moved, bound);
    return s;
  }
  if (!used && !*names) return s;
  TcNumberSet own = *names ? *names : first_names(n, q->names);
  if (!tc_numbers_within(n, used, own)) {
    TcNumberSet all = tc_numbers_union(n, own, used);
    uint32_t count = tc_numbers_count(n, all), fresh = a->step.assumed ? 0 : r->rules[a->step.rule].fresh;
    for (uint32_t i = 0, kept = tc_numbers_count(n, own); i < kept; ++i)
      s.names = tc_numbers_add(n, s.names, tc_numbers_rank(n, all, tc_numbers_at(n, own, i)));
    for (uint32_t i = 0; i < fresh; ++i) s.names = tc_numbers_add(n, s.names, count + i);
    s.context = context_under(r, q->context, s.names, bindings_of(r, around, tc_numbers_without(n, used, own), all));
    *names = own = all;
  }
  s.given = renamed_term(t, own, given, false);
  return s;
}

/* A term of the open step as the closed one has it. */
static bool write_term(run *r, const open_step *s, tr_term *term) {
  if (!*term) return true;
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  tr_term open = s->names ? renamed_term(r->contexts, s->names, *term, true) : *term;
  if (!open) return false;
  *term = open;
  if (tc_ground(r->terms, open)) return true;
  uint32_t count = s->given ? tr_term_arity(ctx, s->given) : 0;
  tr_term few[8], *values = count <= 8 ? few : resize(NULL, count, sizeof *values);
  for (uint32_t i = 0; i < count; ++i) values[i] = tr_term_arg(ctx, s->given, i);
  if (has_application(r, open)) {
    TcClosedPlace place = {.values = values, .names = r->contexts->names};
    uint32_t missing;
    TcClosedAnswer filled = tc_closed_fill(r->closed, tc_closed_scheme(r->closed, open), &place, term, &missing);
    *term = filled == TC_CLOSED_YES ? read_term(r->contexts, *term) : TR_NONE;
  } else {
    numbering n = {.values = values};
    *term = numbered(r, &n, open);
    free_numbering(&n);
  }
  if (values != few) free(values);
  return *term != TR_NONE;
}

/* Assumptions of the open step. The run keeps those that it writes. */
static bool write_assumptions(run *r, const open_step *s, const tc_assumption **facts, size_t count) {
  if (!s->names || !count) return true;
  tc_assumption *own = resize(NULL, count, sizeof *own);
  memcpy(own, *facts, count * sizeof *own);
  PUSH(r->result.contexts, r->result.ncontexts, r->context_cap, own);
  *facts = own;
  for (size_t i = 0; i < count; ++i)
    if (!write_term(r, s, &own[i].input) || !write_term(r, s, &own[i].output)) return false;
  return true;
}

/* The question of a step without unknowns. It is not opened for that: who asks it goes on from its answers. */
static size_t question_at(run *r, const request *open, tr_term input, const tc_context *context) {
  request q = {.judgment = open->judgment, .input = input, .context = context, .by_inferences = open->by_inferences};
  uint32_t known = tc_triple_get(&r->known, judgment_key(q.judgment, q.by_inferences), input, context->number);
  if (known & BY_STACK) {
    const stack_question *there = &r->stack->questions[(known & ~BY_STACK) - 1];
    if (there->ended && !there->given_back) return bring_to_queue(r, known & ~BY_STACK);
    known = 0;
  }
  return known ? known - 1 : add_request(r, q, 0);
}

static void *copied(const void *items, size_t count, size_t room, size_t size) {
  if (!items) return NULL;
  void *own = resize(NULL, count > room ? count : room, size);
  memcpy(own, items, count * size);
  return own;
}

/* Write a step whose parents have been written, cited under these names, which the step then owns. False if with these
 * values it is none. */
static bool write_step_of(run *r, const open_step *s, const size_t *parents, TcNumberSet *names, size_t *answer) {
  const open_answer a = *open_answer_of(r, s->answer);
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  tc_call_evidence step = a.step;
  tr_term parameters = a.values;
  const request open = r->requests[a.question];
  *answer = 0;
  if (!write_term(r, s, &step.input) || !write_term(r, s, &step.output) || !write_term(r, s, &parameters)) {
    free(names);
    return false;
  }
  size_t id = question_at(r, &open, step.input, s->context);
  request *q = &r->requests[id];
  size_t known = answer_with(r, q, step.output, ANYTHING);
  if (known && !(known & OPEN_ANSWER)) {
    free(names);
    *answer = known;
    return true;
  }
  if (!names_visible(r, step.output, (name_scope){.visible = q->visible})) {
    free(names);
    return false;
  }
  step.context = q->ctx;
  step.ncontext = q->nctx;
  if (s->names && step.nfresh) step.first_name = tc_numbers_at(r->contexts->numbers, s->names, step.first_name);
  size_t room = step.assumed ? 1 : r->rules[step.rule].ngoals + 1;
  step.parents = copied(step.parents, step.nparents, room, sizeof *step.parents);
  step.reads = copied(step.reads, step.nreads, room, sizeof *step.reads);
  step.computations = copied(step.computations, step.ncomputations, room, sizeof *step.computations);
  step.scope_uses = copied(step.scope_uses, step.nscope_uses, 1, sizeof *step.scope_uses);
  step.computation_uses = copied(step.computation_uses, step.ncomputations, room, sizeof *step.computation_uses);
  step.absences = copied(step.absences, step.nabsences, 1, sizeof *step.absences);
  step.member_reads = copied(step.member_reads, step.nmember_reads, room, sizeof *step.member_reads);
  step.bindings = copied(step.bindings, step.nbindings, 1, sizeof *step.bindings);
  if (step.nparents) memcpy(step.parents, parents, step.nparents * sizeof *parents);
  bool ok = true;
  for (size_t i = 0; ok && i < step.nbindings; ++i) ok = write_term(r, s, &step.bindings[i].value);
  for (size_t i = 0; ok && i < step.ncomputations; ++i)
    ok = write_term(r, s, &step.computations[i]) && write_term(r, s, &step.computation_uses[i].input) &&
         write_term(r, s, &step.computation_uses[i].output);
  for (size_t i = 0; ok && i < step.nmember_reads; ++i)
    ok = write_term(r, s, &step.member_reads[i].collection) && write_term(r, s, &step.member_reads[i].member);
  for (size_t i = 0; ok && i < step.nscope_uses; ++i)
    ok = write_term(r, s, &step.scope_uses[i].iteration.collection) &&
         write_term(r, s, &step.scope_uses[i].iteration.member) &&
         write_assumptions(r, s, &step.scope_uses[i].declarations, step.scope_uses[i].ndecls);
  for (size_t i = 0; ok && i < step.nabsences; ++i)
    ok = write_term(r, s, &step.absences[i].input) &&
         write_assumptions(r, s, &step.absences[i].context, step.absences[i].ncontext);
  rule_values values = {.items = values.few, .count = parameters ? tr_term_arity(ctx, parameters) : 0};
  if (values.count > sizeof values.few / sizeof *values.few) values.items = resize(NULL, values.count, sizeof *values.items);
  for (uint32_t i = 0; i < values.count; ++i) values.items[i] = tr_term_arg(ctx, parameters, i);
  bool chosen = r->chosen;
  r->chosen = false;
  q = &r->requests[id];
  ok = ok && record_answer(r, q, step, names, &values, false, 0, false);
  r->chosen = chosen;
  free_values(&values);
  if (!ok) {
    free_step(&step);
    free(names);
    return false;
  }
  q = &r->requests[id];
  /* nobody has asked the question itself, so more can be found */
  if (!q->open && q->answered) q->partial = q->first;
  *answer = answer_with(r, q, step.output, ANYTHING);
  return *answer != 0;
}

static tr_term stated_input(run *r, const open_step *s) {
  tr_term input = open_answer_of(r, s->answer)->step.input;
  return write_term(r, s, &input) ? input : TR_NONE;
}

/* Whether the closed step can cite an answer without unknowns as the open one does: it has only names that do not move,
 * and if it rests on an absence the context has not become larger. */
static bool keeps_place(const run *r, size_t answer, const open_step *s) {
  const request *open = &r->requests[open_answer_of(r, s->answer)->question];
  if (s->context != open->context && note_of(r, answer).on_absence) return false;
  if (!s->names) return true;
  TcNumbers *n = r->contexts->numbers;
  uint32_t same = tc_numbers_gap(n, s->names, 0);
  if (answer & BY_STACK || !r->keeps_steps) return false;
  return tc_names_before(r->contexts->names, r->result.evidence[answer - 1].input, same) &&
         !tc_numbers_without(n, r->scopes.contexts[answer - 1]->names, first_names(n, same));
}

/* The answer without unknowns that an open one is with these values, or zero if it is none. All that it rests on is
 * written before it, each step once. */
static size_t closed_answer(run *r, open_step first) {
  open_step *todo = NULL;
  size_t count = 0, cap = 0, *parents = NULL, parent_cap = 0;
  TcNumbers *n = r->contexts->numbers;
  uint32_t found = written_step(r, first);
  if (!found) PUSH(todo, count, cap, first);
  while (count) {
    open_step s = todo[count - 1];
    if (written_step(r, s)) { --count; continue; }
    const open_answer *found_closed = open_answer_of(r, s.answer);
    if (found_closed->closed) {
      bool same = !s.names && s.context == r->requests[found_closed->question].context;
      note_written(r, s, same ? (uint32_t)found_closed->closed : NO_STEP);
      continue;
    }
    if (!pay(r)) break;
    size_t nparents = open_answer_of(r, s.answer)->step.nparents, before = count, written = 0;
    while (parent_cap <= nparents) parents = more_room(parents, &parent_cap, sizeof *parents);
    TcNumberSet *names = r->own_names ? resize(NULL, nparents + 1, sizeof *names) : NULL;
    bool known = true, named = false;
    for (size_t i = nparents; known && i--;) {
      const open_answer *a = open_answer_of(r, s.answer);
      size_t cited = parents[i] = a->step.parents[i];
      tr_term given = a->given[i];
      TcNumberSet under = a->names ? a->names[i] : 0;
      if (s.names && r->own_names) {
        /* cited as it stands: under the names of this step, of which an open one has the first */
        TcNumberSet own = !(cited & OPEN_ANSWER) ? s.names :
          placed_names(n, s.names, first_names(n, r->requests[open_answer_of(r, cited)->question].names));
        under = under ? placed_names(n, s.names, under) : own;
      }
      if (cited & OPEN_ANSWER) {
        known = write_term(r, &s, &given);
        open_step next = known ? step_behind(r, cited, given, s.names, s.context, &under) : s;
        uint32_t there = known ? written_step(r, next) : 0;
        if (there == NO_STEP) known = false;
        else if (there) parents[i] = there;
        else if (known) PUSH(todo, count, cap, next);
      } else if (!r->own_names) known = keeps_place(r, cited, &s);
      if (names) named |= (names[i] = under) != 0;
    }
    if (known && count > before) {
      free(names);
      continue;
    }
    count = before - 1;
    if (!named) {
      free(names);
      names = NULL;
    }
    if (known) known = write_step_of(r, &s, parents, names, &written);
    else free(names);
    if (r->cut) break;
    note_written(r, s, known ? (uint32_t)written : NO_STEP);
  }
  if (!found && !count) found = written_step(r, first);
  free(todo);
  free(parents);
  return found == NO_STEP ? 0 : found;
}

/* ---- The outermost question ---- */

/* The terms of the outermost question, with the variables that its unknowns are in its frames. Of an output of which
 * nothing is known each part is asked for, so it is one more. */
static bool outermost_unknowns(run *r, tr_term *input, tr_term *expected) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  uint32_t count = r->views.unknowns;
  tr_term *variables = resize(NULL, count, sizeof *variables);
  for (uint32_t i = 0; i < count; ++i) variables[i] = tr_var(ctx, tr_vars(r->snapshot) + i);
  numbering n = {.values = variables};
  *input = numbered(r, &n, *input);
  *expected = *expected ? numbered(r, &n, *expected) : tr_var(ctx, tr_vars(r->snapshot) + count);
  free_numbering(&n);
  free(variables);
  if (*input && *expected) return true;
  r->undecided = true;
  return false;
}

/* The report has this answer. It stands for the open one, and `said` is what that says. */
static void tell_answer(run *r, const request *q, size_t closed, size_t question, tr_term said) {
  if (q->goal) PUSH(r->scopes.asked, r->scopes.nasked, r->asked_cap, said);
  if (r->candidates.derivations) {
    PUSH(r->result.answers, r->result.nanswers, r->derivation_cap, closed);
    return;
  }
  if (!r->keeps_steps) {
    const request *there = &r->requests[question];
    add_step(r, (tc_call_evidence){.rule = TC_INFERENCE_NOT_KEPT, .judgment = q->judgment, .input = there->input,
                                   .output = note_of(r, closed).output, .context = there->ctx, .ncontext = there->nctx},
             there->context, NULL);
    closed = r->result.nevidence;
  }
  PUSH(r->told, r->ntold, r->told_cap, closed);
}

/* Tell an answer of the outermost question that has unknowns as one without: for each that is left stands a name, which
 * is bound in the context with the sort that the answer gives it. False if it is none, or if nothing says the sort. */
static bool show_answer(run *r, size_t answer) {
  const open_answer a = *open_answer_of(r, answer);
  const request q = r->requests[a.question];
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  tc_contexts *t = r->contexts;
  open_step s = {.answer = answer, .context = q.context};
  if (a.left) {
    uint32_t fresh = a.step.assumed ? 0 : r->rules[a.step.rule].fresh, top = r->own_names ? q.names + fresh : r->next_name;
    for (uint32_t i = 0; top > q.names && i < top; ++i)
      s.names = tc_numbers_add(t->numbers, s.names, i < q.names ? i : i + a.left);
    tr_term *names = resize(NULL, a.left, sizeof *names);
    for (uint32_t i = 0; i < a.left; ++i) names[i] = tr_name(ctx, q.names + i);
    s.given = tuple_of(ctx, names, a.left);
    tc_assumption stated = {.judgment = q.judgment, .input = a.step.input, .output = a.step.output};
    tc_assumption *bindings = resize(NULL, a.left, sizeof *bindings);
    tr_verdict bound = TR_NO_VERDICT;
    if (r->views.binds && write_term(r, &s, &stated.input) && write_term(r, &s, &stated.output))
      bound = r->views.binds(r->views.data, s.context, &stated, names, a.left, bindings, &r->work);
    TcNumberSet facts = 0;
    for (uint32_t i = 0; bound == TR_ADMITTED && i < a.left; ++i)
      facts = tc_numbers_add(t->numbers, facts, fact_number(t, &bindings[i]));
    free(names);
    free(bindings);
    if (!settled(r, bound)) {
      r->undecided |= !r->cut; /* it can hold for some values */
      return false;
    }
    s.context = context_under(r, q.context, s.names, facts);
  }
  size_t closed = closed_answer(r, s);
  tr_term said = a.note.output;
  /* nobody else can say what the sort of something in it is */
  bool formed = closed && (!r->views.asks || note_of(r, closed).asks == r->views.asks_nothing);
  if (!formed || !write_term(r, &s, &said)) {
    if (!r->cut) r->undecided = true;
    return false;
  }
  if (!tc_memo_get(&r->shown, said)) {
    remember(&r->shown, said, 1);
    tell_answer(r, &q, closed, question_at(r, &q, stated_input(r, &s), s.context), said);
  }
  return true;
}

/* Write the open steps that the frame cites. Its unknowns all have values. False if one of them is no step then. */
static bool close_parents(run *r, frame *f) {
  for (size_t i = 0; i < f->nparents; ++i) {
    if (!(f->parents[i] & OPEN_ANSWER)) continue;
    tr_term given = f->given ? f->given[i] : TR_NONE;
    uint32_t count;
    if (given && !resolve_closed(r, f->world, &given, &count)) return false;
    TcNumberSet names = f->parent_names ? f->parent_names[i] : 0, before = names;
    size_t answer = closed_answer(r, step_behind(r, f->parents[i], given, 0, question_of(f)->context, &names));
    if (!answer) {
      /* the same answer can have come in another way */
      if (!r->cut) r->undecided = true;
      return false;
    }
    f->parents[i] = answer;
    if (names == before) continue;
    if (!f->parent_names) {
      f->parent_names = resize(NULL, f->parent_cap, sizeof *f->parent_names);
      memset(f->parent_names, 0, f->nparents * sizeof *f->parent_names);
    }
    f->parent_names[i] = names;
  }
  return true;
}

/* ---- Conditions ----
 * Whether two terms are different, whether a term has some form and whether a
 * question has no answer is decided for terms without unknowns. A condition on
 * others is decided at once if it holds for every value of the unknowns, or for
 * none. Otherwise it waits until something has told what they are. In the end
 * an absence is asked for all values at once. For the terms of the others values
 * are tried, if any value would do for the answer. If that does not decide it,
 * the inference is left undecided: a condition is never handed on with an
 * answer. */

/* What the frame knows of a term, if it still has unknowns, and TR_NONE if it has none. */
static tr_term open_value(run *r, frame *f, tr_term term) {
  tr_term value;
  uint32_t names;
  if (!term || (has_no_world(r, f) && fill_values(r, f, term, &value) != TC_CLOSED_OPEN) || !open_world(r, f)) return TR_NONE;
  value = open_term(r, f, term);
  bool known = value && tr_resolve_checked(f->world, value, &value) == TR_ADMITTED && value;
  return known && !tr_term_closed_scope(tr_state_ctx(f->world), value, &names) ? value : TR_NONE;
}

/* Two terms have to be different, and one of them has unknowns. */
static conditions differ(run *r, frame *f, tr_term left, tr_term right) {
  tr_term a = open_term(r, f, left), b = open_term(r, f, right);
  if (!resolve_operand(r, f->world, &a) || !resolve_operand(r, f->world, &b)) return CONDITION_WAITS;
  if (a == b) return CONDITION_FAILS;
  tr_guard apart = {.kind = TR_G_DIFFERENT, .a = a, .b = b};
  tr_result none = {0};
  tr_verdict verdict = tr_fire_ext(f->world, &(tr_firing){.guards = &apart, .nguards = 1}, &(tr_firing_ext){0}, &none);
  if (verdict == TR_BUDGET_EXHAUSTED) note_limit(r);
  return verdict == TR_ADMITTED ? CONDITION_HOLDS : CONDITION_WAITS;
}

/* Whether an answer has left this unknown to the frame. */
static bool left_by_answer(const frame *f, tr_term variable) {
  for (size_t i = 0; f->given && i < f->nparents; ++i)
    for (uint32_t k = 0, count = f->given[i] ? tr_term_arity(tr_state_ctx(f->world), f->given[i]) : 0; k < count; ++k) {
      tr_term value = tr_term_arg(tr_state_ctx(f->world), f->given[i], k);
      if (tr_resolve_checked(f->world, value, &value) == TR_ADMITTED && value == variable) return true;
    }
  return false;
}

/* An unknown in the output of an absence stands for any answer if nothing before this goal has determined it. Otherwise
 * the goal waits for it. TR_NONE if it waits for none, or the value of a local that it waits for. */
static tr_term open_in_output(run *r, frame *f, tr_term term, TcNumberSet determined) {
  const tr_ctx *ctx = tr_state_ctx(r->snapshot);
  if (!term) return TR_NONE;
  if (tr_term_kind(ctx, term) == TR_LOCAL) {
    tr_term value = open_value(r, f, term);
    bool waits = value && (tc_numbers_has(r->index->numbers, determined, tr_term_index(ctx, term)) || left_by_answer(f, value));
    return waits ? value : TR_NONE;
  }
  tr_term open = TR_NONE;
  for (uint32_t i = 0, arity = tr_term_arity(ctx, term); !open && i < arity; ++i)
    open = open_in_output(r, f, tr_term_arg(ctx, term, i), determined);
  return open;
}

static TcNumberSet determined_at(run *r, const frame *f, const tc_call_goal *g) {
  const tc_call_rule *rule = &r->rules[f->rule];
  TcInferenceIndex *x = rule_index(r);
  size_t goal = (size_t)(g - rule->goals);
  uint64_t key = (uint64_t)f->rule << 32 | (uint32_t)goal;
  uint32_t known = tc_memo_get(&x->before, key);
  if (!known) remember(&x->before, key, known = determined_before(x->numbers, tr_state_ctx(r->snapshot), rule, goal) + 1);
  return known - 1;
}

/* In a negative proof premise the last port is a result pattern. As
 * with an ordinary output, an unbound local stands for any result.
 * The sort, source and relation remain inputs. */
static bool any_endpoint(run *r, const frame *f, const tc_call_goal *g) {
  if (!r->views.lists_ends || g->as.call.judgment != r->views.computation) return false;
  const tr_ctx *ctx = tr_state_ctx(r->snapshot);
  tr_term input = g->as.call.input;
  if (!input || tr_term_arity(ctx, input) != 4) return false;
  tr_term end = tr_term_arg(ctx, input, 3);
  if (tr_term_kind(ctx, end) != TR_LOCAL) return false;
  /* A name shared with another term, even a later condition, is a
   * particular destination. Search and replay must classify it alike. */
  const tc_call_rule *rule = &r->rules[f->rule];
  uint32_t local = tr_term_index(ctx, end);
  if (local >= rule->locals) return false;
  bool *known = resize(NULL, rule->locals, sizeof *known);
  for (uint32_t i = 0; i < rule->locals; ++i) known[i] = i != local;
  value_walk w = {.ctx = ctx, .rule = rule, .known = known};
  bool alone = has_values(&w, rule->input) && has_values(&w, rule->output);
  for (uint32_t i = 0; alone && i < 3; ++i) alone = has_values(&w, tr_term_arg(ctx, input, i));
  for (size_t i = 0; alone && i < rule->ngoals; ++i) {
    const tc_call_goal *other = &rule->goals[i];
    switch (other->kind) {
    case TC_CALL_PREMISE:
    case TC_CALL_ABSENT:
      alone = (g == other || has_values(&w, other->as.call.input)) && has_values(&w, other->as.call.output) &&
              changes_have_values(&w, other->as.call.scope, other->as.call.nscope);
      break;
    case TC_CALL_EACH:
      alone = has_values(&w, other->as.each.collection) && has_values(&w, other->as.each.input) &&
              has_values(&w, other->as.each.output) && changes_have_values(&w, other->as.each.scope, other->as.each.nscope);
      break;
    case TC_CALL_EQUATION:
    case TC_CALL_APART: alone = has_values(&w, other->as.equation.left) && has_values(&w, other->as.equation.right); break;
    case TC_CALL_GUARD: alone = has_values(&w, other->as.test.guard.a) && has_values(&w, other->as.test.guard.b); break;
    case TC_CALL_READ: alone = has_values(&w, other->as.read.pattern); break;
    case TC_CALL_READ_MEMBER: alone = has_values(&w, other->as.member.pattern) && has_values(&w, other->as.member.collection); break;
    case TC_CALL_TERM_KIND: alone = has_values(&w, other->as.shape.term); break;
    case TC_CALL_COMPUTE: alone = has_values(&w, other->as.compute.input) && has_values(&w, other->as.compute.output); break;
    case TC_CALL_EMPTY: break;
    default: alone = false; break;
    }
  }
  free(w.todo.items);
  free(w.seen.slots);
  free(known);
  return alone;
}

/* A condition on terms that are not all known. */
typedef struct { tr_term open[2]; } open_parts;

/* The terms of a condition that have unknowns: some of them, or none if it has only known ones. */
static open_parts parts_open(run *r, frame *f, const tc_call_goal *g) {
  open_parts parts = {{TR_NONE, TR_NONE}};
  switch (g->kind) {
  case TC_CALL_APART:
    parts.open[0] = open_value(r, f, g->as.equation.left);
    parts.open[1] = open_value(r, f, g->as.equation.right);
    break;
  case TC_CALL_GUARD:
    parts.open[0] = open_value(r, f, g->as.test.guard.a);
    parts.open[1] = open_value(r, f, g->as.test.guard.b);
    break;
  case TC_CALL_TERM_KIND: parts.open[0] = open_value(r, f, g->as.shape.term); break;
  case TC_CALL_ABSENT:
    parts.open[0] = open_value(r, f, g->as.call.input);
    if (g->as.call.output) parts.open[1] = open_in_output(r, f, g->as.call.output, determined_at(r, f, g));
    for (size_t i = 0; g->as.call.scope && i < g->as.call.nscope && !parts.open[1]; ++i) {
      const tc_scope *change = &g->as.call.scope[i];
      if (change->kind != TC_SCOPE_WITH) continue;
      parts.open[1] = open_value(r, f, change->with.input);
      if (!parts.open[1]) parts.open[1] = open_value(r, f, change->with.output);
    }
    break;
  default: break;
  }
  return parts;
}

/* A term with unknowns in one of the conditions that wait. */
static tr_term waits_for(run *r, frame *f) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  tr_term value = TR_NONE;
  for (tr_term at = f->later; at && !value; at = tr_term_arity(ctx, at) > 1 ? tr_term_arg(ctx, at, 1) : TR_NONE) {
    const tc_call_goal *g = &r->rules[f->rule].goals[(size_t)tr_term_code(ctx, tr_term_arg(ctx, at, 0))];
    open_parts parts = parts_open(r, f, g);
    if (g->kind == TC_CALL_ABSENT && parts.open[0] && any_endpoint(r, f, g)) {
      /* The last input port stands for all endpoints. Only the
       * preceding ports may be instantiated by the caller. */
      parts.open[0] = TR_NONE;
      for (uint32_t i = 0; i < 3 && !parts.open[0]; ++i)
        parts.open[0] = open_value(r, f, tr_term_arg(ctx, g->as.call.input, i));
    }
    value = parts.open[0] ? parts.open[0] : parts.open[1];
  }
  return value;
}

/* Whether this goal of the inference is a condition, and can wait. */
static bool can_wait(run *r, const frame *f, const tc_call_goal *g) {
  bool condition = g->kind == TC_CALL_APART || g->kind == TC_CALL_GUARD || g->kind == TC_CALL_TERM_KIND || g->kind == TC_CALL_ABSENT;
  return condition && !r->rules[f->rule].admission && asks_with_unknowns(r, r->rules[f->rule].judgment);
}

/* The derivation says what these locals are that nothing before the goal determines. */
static void note_locals(run *r, frame *f, tr_term term, TcNumberSet determined) {
  if (!term) return;
  const tr_ctx *ctx = tr_state_ctx(r->snapshot);
  if (tr_term_kind(ctx, term) == TR_LOCAL && !tc_numbers_has(r->index->numbers, determined, tr_term_index(ctx, term)))
    note_local(f, tr_term_index(ctx, term), f->locals[tr_term_index(ctx, term)]);
  for (uint32_t i = 0, arity = tr_term_arity(ctx, term); i < arity; ++i) note_locals(r, f, tr_term_arg(ctx, term, i), determined);
}

/* Who reads the step looks at the goals in their order. The search can have known the terms of a condition from what is
 * expected of the output, or have decided it later. The reader has to know them when he comes to it. */
static void note_condition(run *r, frame *f, const tc_call_goal *g) {
  TcNumberSet determined = determined_at(r, f, g);
  switch (g->kind) {
  case TC_CALL_APART:
    note_locals(r, f, g->as.equation.left, determined);
    note_locals(r, f, g->as.equation.right, determined);
    break;
  case TC_CALL_GUARD:
    note_locals(r, f, g->as.test.guard.a, determined);
    note_locals(r, f, g->as.test.guard.b, determined);
    break;
  case TC_CALL_TERM_KIND: note_locals(r, f, g->as.shape.term, determined); break;
  case TC_CALL_ABSENT:
    note_locals(r, f, g->as.call.input, determined);
    for (size_t i = 0; g->as.call.scope && i < g->as.call.nscope; ++i) {
      if (g->as.call.scope[i].kind != TC_SCOPE_WITH) continue;
      note_locals(r, f, g->as.call.scope[i].with.input, determined);
      note_locals(r, f, g->as.call.scope[i].with.output, determined);
    }
    break;
  default: break;
  }
}

/* What can be said of a goal before its terms are known. */
static conditions condition_ahead(run *r, frame *f, const tc_call_goal *g) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  open_parts parts = parts_open(r, f, g);
  bool known = !parts.open[0] && !parts.open[1];
  if (!known || (f->world && question_of(f)->expected)) note_condition(r, f, g);
  if (known) return CONDITION_KNOWN;
  switch (g->kind) {
  case TC_CALL_APART: return r->views.apart ? CONDITION_WAITS : differ(r, f, g->as.equation.left, g->as.equation.right);
  case TC_CALL_GUARD: {
    tr_guard test = g->as.test.guard;
    if (test.kind == TR_G_DIFFERENT) return differ(r, f, test.a, test.b);
    if (test.kind != TR_G_EQUAL) return CONDITION_WAITS;
    /* Equality can determine a variable. An application outside the
     * pattern fragment can instead need a value first. Only a definite
     * mismatch rules the branch out. */
    bool earlier = r->undecided;
    r->undecided = false;
    bool solved = equalize(r, f, open_term(r, f, test.a), open_term(r, f, test.b));
    bool waits = !solved && r->undecided && !r->cut;
    r->undecided = earlier || (r->undecided && !waits);
    return solved ? CONDITION_HOLDS : waits ? CONDITION_WAITS : CONDITION_FAILS;
  }
  case TC_CALL_TERM_KIND: {
    tr_kind kind = tr_term_kind(ctx, parts.open[0]);
    if (kind == TR_VAR || (kind == TR_APP && !strcmp(tr_symbol_name(ctx, tr_term_symbol(ctx, parts.open[0])), "@apply")))
      return CONDITION_WAITS;
    return kind == g->as.shape.kind ? CONDITION_HOLDS : CONDITION_FAILS;
  }
  default: return CONDITION_WAITS;
  }
}

/* The frame goes on without this goal for now. */
static void put_off(run *r, frame *f, size_t goal) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  tr_term rest[] = {tr_code(ctx, (int64_t)goal), f->later};
  f->later = tuple_of(ctx, rest, f->later ? 2 : 1);
}

/* Look at the conditions that have waited. KNOWN if none of them fails. */
static conditions meet_conditions(run *r, frame *f) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  const tc_call_rule *rule = &r->rules[f->rule];
  tr_term waiting = f->later;
  f->later = TR_NONE;
  for (tr_term at = waiting; at; at = tr_term_arity(ctx, at) > 1 ? tr_term_arg(ctx, at, 1) : TR_NONE) {
    size_t goal = (size_t)tr_term_code(ctx, tr_term_arg(ctx, at, 0));
    const tc_call_goal *g = &rule->goals[goal];
    if (!pay(r)) return CONDITION_FAILS;
    conditions now = condition_ahead(r, f, g);
    if (now == CONDITION_KNOWN && g->kind == TC_CALL_ABSENT) {
      /* it is asked when all others have been looked at */
      if (f->resume) now = CONDITION_WAITS;
      else {
        f->resume = f->next + 1;
        f->next = goal;
      }
    } else if (now == CONDITION_KNOWN) now = decide_condition(r, f, g, NULL) ? CONDITION_HOLDS : CONDITION_FAILS;
    if (now == CONDITION_FAILS || r->cut) return CONDITION_FAILS;
    if (now == CONDITION_WAITS) put_off(r, f, goal);
  }
  if (!f->resume) return CONDITION_KNOWN;
  const tc_call_goal *g = &rule->goals[f->next];
  return ask(r, f, g->as.call.judgment, g->as.call.input, g->as.call.output, g->as.call.scope, g->as.call.nscope, true) ?
         CONDITION_ASKED : CONDITION_FAILS;
}

/* At the end of an inference a judgment can still have to be absent for terms with unknowns. The question with these
 * unknowns is asked then. If it has no answer it has none for any values. Otherwise the frame is left undecided, unless
 * an answer holds for all values. No value is looked for that has none: who writes such a goal can mean that all have
 * none. False if there is no such goal, or none that can be asked. */
static bool ask_absence_of_all(run *r, frame *f) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  const tc_call_rule *rule = &r->rules[f->rule];
  tr_term waiting = f->later;
  size_t asked = SIZE_MAX;
  f->later = TR_NONE;
  for (tr_term at = waiting; at; at = tr_term_arity(ctx, at) > 1 ? tr_term_arg(ctx, at, 1) : TR_NONE) {
    size_t goal = (size_t)tr_term_code(ctx, tr_term_arg(ctx, at, 0));
    if (asked == SIZE_MAX && rule->goals[goal].kind == TC_CALL_ABSENT) asked = goal;
    else put_off(r, f, goal);
  }
  if (asked == SIZE_MAX) return false;
  const tc_call_goal *g = &rule->goals[asked];
  tr_term input = open_term(r, f, g->as.call.input), missing = TR_NONE;
  tr_term output = g->as.call.output ? open_term(r, f, g->as.call.output) : TR_NONE;
  size_t count = g->as.call.nscope, nadded = 0;
  tc_assumption *added = count ? resize(NULL, count, sizeof *added) : NULL;
  request child;
  TcNumberSet names;
  uint32_t in_input;
  bool ok = input && (!count || g->as.call.scope) && asks_with_unknowns(r, g->as.call.judgment) &&
            premise_changes(r, f, NULL, &missing, g->as.call.scope, count, added, &nadded) &&
            resolve_operand(r, f->world, &input) && unknowns_allowed(r, g->as.call.judgment, &input) &&
            term_visible(r, f, input, true) &&
            open_question(r, f, g->as.call.judgment, input, output,
                          changed_facts(r->contexts, r->requests[f->request].context->facts, g->as.call.scope, count, added),
                          false, &child, &names, &in_input);
  free(added);
  f->sought = TR_NONE;
  if (ok) ok = descends(r, r->requests[f->request].judgment, g->as.call.judgment);
  if (!ok) {
    r->undecided |= !r->cut;
    f->later = waiting;
    return false;
  }
  f->resume = f->next + 1;
  f->next = asked;
  open_probe(r, f, child);
  return true;
}

/* ---- The end of an inference ---- */

/* Whether the output of an absence has a local that nothing before it determines. */
static bool has_free_pattern(run *r, const frame *f) {
  const tc_call_rule *rule = &r->rules[f->rule];
  TcInferenceIndex *x = rule_index(r);
  uint64_t key = (uint64_t)f->rule << 32 | UINT32_MAX;
  uint32_t known = tc_memo_get(&x->before, key);
  for (size_t i = 0; !known && i < rule->ngoals; ++i) {
    const tc_call_goal *g = &rule->goals[i];
    if (g->kind == TC_CALL_ABSENT && !determines(tr_state_ctx(r->snapshot), rule, x->numbers, determined_at(r, f, g), g->as.call.output))
      remember(&x->before, key, known = 2);
  }
  if (!known) remember(&x->before, key, known = 1);
  return known == 2;
}

/* What the question knows of the output can decide what its unknowns are, so it is looked at first. An application can
 * be open now, and is compared at the end. So is an output that would give a value to what is a pattern in an absence. */
static bool meets_expected(run *r, frame *f) {
  tr_term expected = question_of(f)->expected, output = r->rules[f->rule].output;
  if (!expected || !output || has_free_pattern(r, f)) return true;
  output = open_term(r, f, output);
  if (!resolve_operand(r, f->world, &output)) return false;
  return has_application(r, output) || has_application(r, expected) || equalize(r, f, output, expected);
}

/* Whether a frame without a world has a parameter that nothing has given a value. */
static bool lacks_parameters(const run *r, const frame *f) {
  const tc_call_rule *rule = &r->rules[f->rule];
  if (!r->index->of[rule->judgment].chooses) return false;
  for (uint32_t i = 0; rule->check_parameters && i < rule->parameters; ++i)
    if (!f->locals[i]) return true;
  return false;
}

/* An unknown that nothing has determined and that has to have a value in a derivation: in a parameter of the
 * inference, in what an answer has left open or in a condition, and not in these terms. `*variable` is TR_NONE if there
 * is none. */
static bool undetermined(run *r, frame *f, tr_term said, tr_term output, tr_term *variable) {
  const tc_call_rule *rule = &r->rules[f->rule];
  uint32_t parameters = rule->check_parameters ? rule->parameters : 0;
  numbering n = {.local = true};
  bool ok = numbered_operand(r, f, &n, &said) && numbered_operand(r, f, &n, &output);
  size_t shown = n.count;
  for (uint32_t i = 0; ok && n.count == shown && i < parameters; ++i) {
    tr_term value = f->locals[i];
    ok = numbered_operand(r, f, &n, &value);
  }
  for (size_t i = 0; ok && n.count == shown && f->given && i < f->nparents; ++i) {
    tr_term given = f->given[i];
    ok = numbered_operand(r, f, &n, &given);
  }
  for (size_t i = 0; ok && n.count == shown && i < f->nabsences; ++i) {
    tr_term input = f->absences[i].input;
    ok = numbered_operand(r, f, &n, &input);
  }
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  for (tr_term at = f->later; ok && n.count == shown && at; at = tr_term_arity(ctx, at) > 1 ? tr_term_arg(ctx, at, 1) : TR_NONE) {
    open_parts parts = parts_open(r, f, &rule->goals[(size_t)tr_term_code(ctx, tr_term_arg(ctx, at, 0))]);
    ok = numbered_operand(r, f, &n, &parts.open[0]) && numbered_operand(r, f, &n, &parts.open[1]);
  }
  *variable = n.count > shown ? n.unknowns[shown] : TR_NONE;
  free_numbering(&n);
  return ok;
}

typedef enum { NO_ANSWER, HAS_ANSWER, LACKS_VALUE } conclusion;

/* Conditions on an input or a typed local can be decided pointwise
 * when its closed domain is known. An unbound output of an absence
 * stays a wildcard (parts_open). It is never a choice of this rule. */
static bool split_operand(run *r, frame *f, tr_term waits) {
  if (!waits || !r->views.values.finite || r->requests[f->request].visible ||
      r->rules[f->rule].admission || r->rules[f->rule].fresh) return false;
  open_field field = missing_field(r, f, waits);
  tr_term variable = field.value;
  if (!variable) return false;
  TcTerm sort = sort_of_unknown(r, f, variable);
  if (!sort && !field.parent) return false;
  tr_term choices = TR_NONE;
  tr_verdict result = r->views.values.finite(r->views.data, sort, field.parent, field.field, &r->work, &choices);
  if (result == TR_BUDGET_EXHAUSTED) r->cut = true;
  if (result != TR_ADMITTED || !choices || !tr_term_arity(tr_state_ctx(f->world), choices)) return false;
  propose_later(r, (work_item){.kind = TRY_VALUE, .caller = f, .variable = variable, .alternatives = choices});
  return true;
}

/* The conditions of a frame that has come to its end. It HAS_ANSWER if no absence is among those that still wait. */
static conclusion end_conditions(run *r, frame *f) {
  if (!f->later) return HAS_ANSWER;
  conditions met = meet_conditions(r, f);
  if (met != CONDITION_KNOWN) return met == CONDITION_ASKED ? LACKS_VALUE : NO_ANSWER;
  if (f->later && split_operand(r, f, waits_for(r, f))) return LACKS_VALUE;
  if (r->cut) return NO_ANSWER;
  if (ask_absence_of_all(r, f)) return LACKS_VALUE;
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  for (tr_term at = f->later; at; at = tr_term_arity(ctx, at) > 1 ? tr_term_arg(ctx, at, 1) : TR_NONE)
    if (r->rules[f->rule].goals[(size_t)tr_term_code(ctx, tr_term_arg(ctx, at, 0))].kind == TC_CALL_ABSENT) return NO_ANSWER;
  return HAS_ANSWER;
}

/* A step without unknowns can be made of the frame as soon as all of them have values, but for those in what is `said`.
 * If one is missing a value is looked for, and the frame is taken for that. */
static conclusion all_determined(run *r, frame *f, tr_term said, tr_term output) {
  tr_term hidden;
  if (!undetermined(r, f, said, output, &hidden)) return NO_ANSWER;
  if (!hidden) return HAS_ANSWER;
  if (!f->choice) {
    PUSH(r->choosing, r->nchoosing, r->choosing_cap, ((value_choice){.frames = 1}));
    f->choice = r->nchoosing;
  }
  push_item(r, (work_item){.kind = CHOOSE_VALUE, .caller = f, .variable = hidden, .domain = sort_of_unknown(r, f, hidden)});
  return LACKS_VALUE;
}

/* Tell what the frame has found for the outermost question: the answer that was asked for, if one was, or what holds
 * for every value of the unknowns that are left. */
static conclusion tell(run *r, frame *f, tr_term output, tr_term said) {
  bool sought = !question_of(f)->goal && r->target;
  if (sought && !equalize(r, f, output, r->target)) return NO_ANSWER;
  conclusion met = sought ? end_conditions(r, f) : HAS_ANSWER;
  if (met != HAS_ANSWER) return met;
  conclusion done = all_determined(r, f, sought ? TR_NONE : said, sought ? r->target : output);
  if (done != HAS_ANSWER) return done;
  if (sought) return publish(r, f, r->target) ? HAS_ANSWER : NO_ANSWER;
  bool every;
  size_t answer = open_answer_from(r, f, step_of_frame(r, f, output), said, &every);
  return answer && show_answer(r, answer) ? HAS_ANSWER : NO_ANSWER;
}

/* A derivation says what a local is that the step does not show. Where the question has no unknowns only a parameter
 * without a value can be such a local: what gave the others their values gives them these again. */
static void note_unseen(run *r, frame *f) {
  bool open = question_of(f)->goal != TR_NONE;
  uint32_t sorted = r->rules[f->rule].check_parameters ? r->rules[f->rule].parameters : 0;
  TcInferenceIndex *x = rule_index(r);
  TcNumbers *n = x->numbers;
  uint32_t known = tc_memo_get(&x->unseen, f->rule);
  if (!known) remember(&x->unseen, f->rule, known = not_shown(n, tr_state_ctx(r->snapshot), &r->rules[f->rule]) + 1);
  for (uint32_t i = 0, count = tc_numbers_count(n, known - 1); i < count; ++i) {
    uint32_t local = tc_numbers_at(n, known - 1, i);
    tr_term value = f->locals[local];
    uint32_t names;
    if (!resolve_operand(r, f->world, &value)) return;
    bool closed = tr_term_closed_scope(tr_state_ctx(f->world), value, &names);
    if (closed ? open : local < sorted) note_local(f, local, f->locals[local]);
  }
}

/* The outermost question is about one answer only, and is decided without some of the others. Who asks it inside lacks
 * these. */
static void lack_answers(run *r) {
  r->lacks_answers = true;
  for (const frame *f = r->requests[r->root].waiting; f; f = f->after_there) r->requests[f->request].doubt = true;
}

/* A delayed condition can depend on the caller's unknown input as well
 * as on a rule local. Enumerate both with the ordinary fair work queue.
 * A variable supplied by a parent answer is handled by all_determined. */
static bool supply_condition(run *r, frame *f) {
  if (!values_offered(r) || r->cut || r->rules[f->rule].admission) return false;
  tr_term waits = waits_for(r, f), variable = waits ? missing_variable(r, f, waits) : TR_NONE;
  if (!variable) return false;
  uint32_t local = choice_local(r, f, variable);
  if (local != UINT32_MAX && (local >= r->rules[f->rule].locals || f->locals[local] != variable)) return false;
  propose_operand(r, f, variable, local == UINT32_MAX ? sort_of_unknown(r, f, variable) : 0);
  return true;
}

/* The inference has come to its end, in a world. If it LACKS_VALUE the frame is taken. */
static conclusion conclude_open(run *r, frame *f) {
  const tc_call_rule *rule = &r->rules[f->rule];
  const request *q = question_of(f);
  tr_ctx *ctx = tr_state_ctx(f->world);
  tr_term output = open_term(r, f, rule->output);
  uint32_t names;
  if (!resolve_operand(r, f->world, &output)) return NO_ANSWER;
  if (q->expected && (!equalize(r, f, output, q->expected) || !resolve_operand(r, f->world, &output))) return NO_ANSWER;
  bool sought = outermost(r, f->request) && !q->goal && r->target;
  if (!sought || tr_term_closed_scope(ctx, output, &names)) {
    conclusion met = end_conditions(r, f);
    if (met != HAS_ANSWER) return met;
  }
  note_unseen(r, f);
  if (!q->goal && tr_term_closed_scope(ctx, output, &names)) {
    conclusion done = all_determined(r, f, TR_NONE, output);
    return done != HAS_ANSWER || publish(r, f, output) ? done : NO_ANSWER;
  }
  /* The native premise table stores a ground value and an ordinary
   * evidence index. Instantiate the output before handing it to that
   * table. An open answer belongs only in the relational table. */
  if (!q->goal && !sought && r->index->reads_proofs &&
      (dependency_of(r, q->judgment).read_by_producer ||
       dependency_of(r, r->requests[r->root].judgment).hidden)) {
    if (supply_operand(r, f, output)) return LACKS_VALUE;
    r->undecided = true;
    return NO_ANSWER;
  }
  tr_term said = q->goal ? sought_by(r, q) : output;
  bool waits = f->later != TR_NONE;
  if (waits && !sought) {
    if (supply_condition(r, f)) return LACKS_VALUE;
    /* an unknown that the answer does not have can have any value for which the condition holds */
    if (all_determined(r, f, said, output) == LACKS_VALUE) return LACKS_VALUE;
  }
  if (waits && sought && split_operand(r, f, waits_for(r, f))) return LACKS_VALUE;
  if (waits && sought) lack_answers(r);
  else r->undecided |= waits;
  if (!outermost(r, f->request))
    return !waits && answer_with_unknowns(r, f, step_of_frame(r, f, output), said, true) ? HAS_ANSWER : NO_ANSWER;
  /* Showing a general answer introduces fresh names in the context.
   * Evidence of absence can only be used in its original context.
   * Report its closed instances there whenever they can be listed. */
  if (!waits && !sought) {
    tc_call_evidence step = step_of_frame(r, f, output);
    if (on_absence(r, &step)) {
      tr_term shown = said;
      if (!resolve_operand(r, f->world, &shown)) return NO_ANSWER;
      if (split_operand(r, f, shown)) return LACKS_VALUE;
    }
  }
  /* who asks the same question inside takes the answer as it is */
  frame *general = waits ? NULL : copy_frame(r, f);
  conclusion told = waits && !sought ? NO_ANSWER : tell(r, f, output, said);
  if (general) {
    answer_with_unknowns(r, general, step_of_frame(r, general, output), said, told == HAS_ANSWER);
    drop_frame(r, general);
  }
  return told;
}

static conclusion end_inference(run *r, frame *f) {
  size_t choice = f->choice;
  conclusion done = conclude_open(r, f);
  if (choice && done == HAS_ANSWER) r->choosing[choice - 1].found = true;
  return done;
}

/* Whether the parameters of the inference that have values can have them, by their sorts. The others are not looked at. */
static bool formed_so_far(run *r, const frame *f) {
  const tc_call_rule *rule = &r->rules[f->rule];
  uint32_t names;
  if (!rule->check_parameters || !r->views.asks) return true;
  const request *q = question_of(f);
  tr_term few[16], *values = rule->parameters <= 16 ? few : resize(NULL, rule->parameters, sizeof *values);
  bool ok = true;
  for (uint32_t i = 0; ok && i < rule->parameters; ++i) {
    values[i] = f->locals[i];
    ok = resolve_operand(r, f->world, &values[i]);
    if (ok && !tr_term_closed_scope(tr_state_ctx(f->world), values[i], &names)) values[i] = TR_NONE;
  }
  TcFormationStep step = {.context = q->context, .numbers = r->contexts->numbers, .visible = q->visible,
    .outside = tr_names(r->snapshot), .rule = f->rule, .values = values, .nvalues = rule->parameters};
  uint32_t asks;
  ok = ok && r->views.asks(r->views.data, &step, &r->work, &asks) != TR_REFUSED;
  if (values != few) free(values);
  return ok;
}

/* A value to try for an unknown that nothing has determined: some term of its sort, then each name that the question
 * has, and then what is offered to the run. False if there is no other. */
static bool value_to_try(run *r, work_item *item, tr_term *value) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  const TcNumbers *n = r->contexts->numbers;
  TcNumberSet names = r->requests[item->caller->request].visible;
  size_t at = item->ntried++;
  *value = TR_NONE;
  if (!at) {
    size_t work = r->work;
    if (!item->domain || !r->views.values.some) return true;
    tr_verdict found = r->views.values.some(r->views.data, item->domain, &work, value);
    r->work = work < r->work ? work : r->work;
    if (found == TR_BUDGET_EXHAUSTED) r->cut = true;
    if (found != TR_ADMITTED) *value = TR_NONE;
    return !r->cut;
  }
  if (at <= tc_numbers_count(n, names)) {
    *value = tr_name(ctx, tc_numbers_at(n, names, (uint32_t)at - 1));
    return true;
  }
  return next_value(r, item, r->candidates.values ? tr_term_arity(ctx, r->candidates.values) : 0, value);
}

/* Any value of its sort does for an unknown that nothing has determined, if the steps are formed with it and the
 * conditions hold. One is tried in each turn, until one does. */
static void offer_value(run *r, work_item item) {
  frame *f = item.caller;
  const tc_call_rule *rule = &r->rules[f->rule];
  tr_term value;
  if (r->choosing[f->choice - 1].found || !value_to_try(r, &item, &value)) {
    drop_frame(r, f);
    return;
  }
  uint32_t local = 0;
  while (local < rule->locals && f->locals[local] != item.variable) ++local;
  conclusion ended = NO_ANSWER;
  if (value) {
    bool earlier = r->undecided;
    frame *branch = copy_frame(r, f);
    if (equalize(r, branch, item.variable, value) && formed_so_far(r, branch)) {
      if (local < rule->locals) note_local(branch, local, value);
      ended = end_inference(r, branch);
    }
    if (ended != LACKS_VALUE) drop_frame(r, branch);
    r->undecided = earlier; /* another value can do */
  }
  if (ended != HAS_ANSWER) propose_later(r, item);
  else drop_frame(r, f);
}
