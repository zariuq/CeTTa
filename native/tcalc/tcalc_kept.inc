/* Part of the scoped inference service. See tcalc_inference.c.
 *
 * Answers that are kept from one question of a session for the next ones.
 *
 * The questions of a session have many smaller ones in common. What the stack
 * has found for one of these stays right as long as no inference and no atom
 * comes or goes that is for a question which was asked on the way. That is the
 * theorem Keeps.changes in KeptAnswers.lean, for any inferences and atoms that
 * come and go. So the index remembers which questions the stack has asked, and
 * which patterns it has looked for in the store. Mostly what comes is for
 * something new. If it is not, or if anything goes, all is forgotten. So it is
 * when terms go (index_collected), since questions and answers have the numbers
 * of their terms.
 *
 * Kept is the answer of a question that has one, or that it has none, as the
 * stack has found it by itself. If an answer is enough and others are possible,
 * this is kept with it. What is not kept, and why, stands at kept_answers.
 *
 * A question with a kept answer costs as much as one that the same run has
 * asked before. So a search can end otherwise than one without kept answers,
 * and if it ends without a verdict it is done once more without them (misled). */

static void forget_kept(TcInferenceIndex *x) {
  kept_answers *k = &x->kept;
  free(k->places);
  free(k->inputs);
  free(k->sought.slots);
  bf_free(&k->bframes);
  for (size_t i = 0; i < x->judgments; ++i) x->of[i].asked = false;
  *k = (kept_answers){.changes = k->changes + 1, .edition = k->edition,
                      .store = k->store, .atoms = k->atoms, .last = k->last, .last_atom = k->last_atom};
}

static void note_asked(TcInferenceIndex *x, uint32_t judgment, tr_term input) {
  kept_answers *k = &x->kept;
  dependency_at(x, judgment)->asked = true;
  size_t word = input / 64;
  if (word >= k->ninputs) {
    size_t count = word + 1 > 2 * k->ninputs ? word + 1 : 2 * k->ninputs;
    k->inputs = resize(k->inputs, count, sizeof *k->inputs);
    memset(k->inputs + k->ninputs, 0, (count - k->ninputs) * sizeof *k->inputs);
    k->ninputs = count;
  }
  k->inputs[word] |= UINT64_C(1) << input % 64;
}

/* Whether a question of this judgment that an inference with this input can answer has been asked. What the stack asks is
 * computed, and it compares terms as they are written: where a collection can come in another form it does not answer
 * (stack_serves). So an input in which nothing is unknown or left to compute answers only the question with the same
 * one. */
static bool was_asked(const TcInferenceIndex *x, const TcTerms *terms, uint32_t judgment, tr_term input) {
  const kept_answers *k = &x->kept;
  return x->of[judgment].asked && (!tc_conclusions_value(terms, input) ||
                                   (input / 64 < k->ninputs && k->inputs[input / 64] >> input % 64 & 1));
}

/* An inference comes. The first one for a judgment can matter where no question of it was asked (ends_at_once), and the
 * first line of a session for it where an answer was computed (computes_under). */
static void meet_inference(TcInferenceIndex *x, const TcTerms *terms, const tc_call_rule *rule) {
  judgment_dependency of = *dependency_at(x, rule->judgment);
  ++x->kept.changes;
  if ((x->kept.places || x->kept.bframes.slots) && (!of.concluded || (x->kept.computed && !of.given) ||
                         was_asked(x, terms, rule->judgment, rule->input))) forget_kept(x);
}

/* Whether a pattern has this part in common, as it is written, with all atoms that it can be. It is compared with the
 * atoms that come later, and an atom is computed when it comes. So nothing in the part may be unknown or left to compute.
 * What an inference looks for can have such a part in its text. */
static bool stands_as_written(const tr_ctx *ctx, tr_term part) {
  uint32_t names;
  return tr_term_is_rigid(ctx, part) && tr_term_closed_scope(ctx, part, &names);
}

/* What a pattern has in common with the atoms that it can be: the operation with the first argument, or the operation
 * alone, or the whole atom if it has no arguments. Zero if the term does not say it. */
static uint64_t sought_key(const tr_ctx *ctx, tr_term t, bool with_argument) {
  if (tr_term_kind(ctx, t) != TR_APP || !tr_term_arity(ctx, t)) return stands_as_written(ctx, t) ? t : 0;
  uint32_t operation = tr_term_symbol(ctx, t);
  if (tr_own_operation(tr_symbol_name(ctx, operation))) return 0;
  tr_term first = with_argument ? tr_term_arg(ctx, t, 0) : TR_NONE;
  if (first && !stands_as_written(ctx, first)) return 0;
  return (uint64_t)(operation + 1) << 32 | first;
}

static void note_sought_atom(TcInferenceIndex *x, const tr_ctx *ctx, tr_term pattern) {
  uint64_t key = sought_key(ctx, pattern, true);
  if (!key) key = sought_key(ctx, pattern, false);
  if (key) remember(&x->kept.sought, key, 1);
  else x->kept.everything = true;
}

/* Whether some pattern that was looked for can be this atom. */
static bool was_sought(const TcInferenceIndex *x, const tr_ctx *ctx, tr_term atom) {
  const kept_answers *k = &x->kept;
  uint64_t key = sought_key(ctx, atom, true);
  return k->everything || !key || tc_memo_get(&k->sought, key) || tc_memo_get(&k->sought, sought_key(ctx, atom, false));
}

/* A run finds this store. An atom that has come stands behind the others. The settings of a state do not matter here: the
 * stack compares terms as they are written. */
static void meet_store(TcInferenceIndex *x, const tr_state *s) {
  kept_answers *k = &x->kept;
  tr_state_cut now = tr_state_capture(s), before = k->store;
  if (now.lifetime == before.lifetime && now.revision == before.revision) return;
  tr_term atom = TR_NONE;
  bool same = now.lifetime == before.lifetime && (!k->last || (tr_present(s, k->last, &atom) && atom == k->last_atom));
  for (tr_occ next = k->last; same && (next = tr_next_present(s, next, &atom)); ++k->atoms) same = !was_sought(x, tr_state_ctx(s), atom);
  if (!same || k->atoms != tr_present_count(s)) forget_kept(x);
  ++k->changes;
  k->store = now;
  k->atoms = tr_present_count(s);
  k->last = tr_last_present(s);
  k->last_atom = TR_NONE;
  if (k->last) tr_present(s, k->last, &k->last_atom);
}

/* The number of changes when this run takes and leaves answers here, or zero if it does not. The steps of its answers
 * are not kept, and a state that borrows its atoms does not say when they change. */
static uint64_t kept_for(run *r) {
  TcInferenceIndex *x = rule_index(r);
  if (r->by_itself || r->views.unknowns || !r->views.edition || r->keeps_steps || !tr_state_capture(r->snapshot).lifetime || r->contexts != x->contexts) return 0;
  if (x->kept.edition != r->views.edition) forget_kept(x);
  x->kept.edition = r->views.edition;
  meet_store(x, r->snapshot);
  return x->kept.changes;
}

/* What decides the answer of a question beside its judgment, its input and its context. The views of all runs that keep
 * answers here are the same but for these two. */
static uint8_t kind_of_question(const run *r, bool by_inferences) {
  return (uint8_t)(by_inferences | (r->views.first != NULL) << 1 | (r->views.asks != NULL) << 2);
}

/* The place where the answer of this question would be. */
static kept_answer *kept_place(const kept_answers *k, uint32_t judgment, tr_term input, uint32_t context, uint8_t how) {
  uint32_t mixed = (input * UINT32_C(0x9e3779b1) ^ judgment << 4 ^ how) * UINT32_C(0x85ebca77) ^ context * UINT32_C(0xc2b2ae3d);
  return &k->places[(mixed ^ mixed >> 15) % KEPT_PLACES];
}

/* What is kept for a question, or NULL. */
static const kept_answer *find_kept(const run *r, uint32_t judgment, tr_term input, uint32_t context, bool by_inferences) {
  const kept_answers *k = &r->index->kept;
  if (!k->places) return NULL;
  uint8_t how = kind_of_question(r, by_inferences);
  const kept_answer *a = kept_place(k, judgment, input, context, how);
  return a->input == input && a->judgment == judgment && a->context == context && a->how == how ? a : NULL;
}

static void put_kept(kept_answers *k, kept_answer made) {
  if (!k->places && !(k->places = tc_memory_zero(KEPT_PLACES, sizeof *k->places))) tc_out_of_memory();
  *kept_place(k, made.judgment, made.input, made.context, made.how) = made;
}
