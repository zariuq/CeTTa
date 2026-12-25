"""Plant one fault at a time where the judgment checker leaves something out. The tests have to notice each.

Inferences and assumptions that cannot answer a question are left out. So is everything behind the first answer where one is
enough, and a question that ends without an answer is refused only if no doubt is left. A fault there makes the checker
refuse what has a proof, or accept an absence that is not one, and only for some forms of a question. Which steps need no
check of their sorts is seen in what tcalc_main --plans writes. Each fixture runs twice, with the same expected text: closed
questions are answered on the stack, and with CETTA_CHECK=tcalc.shortcuts=reference all of them go through the queue. What
no fixture shows, since it needs a list of inferences that gets shorter or memory that is refused, is seen by the tests
of BESIDES.

    check_planted_faults.py WORK COMMAND ..

COMMAND compiles and links tests/tcalc/tcalc_main.c with the sources of the checker, without -o. WORK is a directory for the
objects and the changed sources."""
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
INFERENCE, INDEX, STORE, CORE, CLOSED = (f'native/tcalc/tcalc_{name}.c' for name in ('inference', 'conclusions', 'store', 'core', 'closed'))
CONTEXTS, DEPENDENCIES, QUESTIONS, TURNS, JUDGMENTS, FRAME_VALUES, STACK, REPLAY = (
    f'native/tcalc/tcalc_{name}.inc'
    for name in ('contexts', 'dependencies', 'questions', 'turns', 'judgments', 'frame_values', 'stack', 'replay'))
FORMATION = 'native/tcalc/tcalc_formation.c'
BINDER = 'native/tcalc/tcalc_binder.c'
MEMORY = 'native/tcalc/tcalc_memory.c'
FIXTURES = ('inferences_by_operation', 'inferences_by_collection', 'inferences_beside', 'inferences_beside_a_name',
            'names_of_a_context',
            'absence_beside_names', 'conclusions_with_computed_parts', 'names_below_binders', 'names_of_their_own',
            'what_a_question_depends_on', 'values_out_of_the_context', 'judgments_that_ask_each_other',
            'doubt_of_earlier_questions', 'doubt_behind_a_rule', 'first_answers_that_left_others', 'all_proofs',
            'absence_with_an_output', 'absence_read_back', 'absence_read_back_open', 'absence_read_back_endless',
            'absence_read_back_short', 'absence_read_back_unread', 'allowances',
            'inferences_that_keep_sorts', 'atoms_that_a_question_lacks', 'answers_that_wait_for_a_sort',
            'inputs_that_wait_for_an_output', 'circles_with_all_answers', 'circles_with_first_answers',
            'questions_that_only_an_assumption_answers', 'inferences_that_differ_in_one_place',
            'first_answers_of_closed_questions', 'several_ways_to_an_answer', 'atoms_that_an_allowance_meets',
            'atoms_that_the_queue_meets',
            'assumptions_that_are_taken_back', 'second_search', 'answers_of_both_searches', 'values_that_no_text_has',
            'terms_that_no_text_has', 'parts_that_stand_many_times', 'answers_of_a_given_form', 'answers_that_come_twice')
BESIDES = {'tcalc_session_main': ['check_session_sequents.py', 'check_question_sizes.py'],   # a program, and what runs it
           'tcalc_inference_index_test': [], 'tcalc_binder_test': [], 'tcalc_frame_values_test': [], 'tcalc_text_test': []}
PLANS = sorted((HERE / 'plans').glob('*.tcalc'))
UNIT = {STORE: 'native/tcalc/tcalc_core.export.c', CORE: 'native/tcalc/tcalc_core.export.c', FRAME_VALUES: INFERENCE, CONTEXTS: INFERENCE, DEPENDENCIES: INFERENCE, QUESTIONS: INFERENCE, TURNS: INFERENCE,
        STACK: INFERENCE, REPLAY: INFERENCE,
        JUDGMENTS: 'native/tcalc/tcalc_syntax.c'}     # the source that includes the changed one
FIRST_ANSWER = '(q->next_rule || q->tasks > 1 || proof.produced || q->doubt || r->undecided || r->chosen)'
WHOLE_CONTEXT = '!compares_as_written(s) || tr_state_rational(s)'

# file, what is wrong with the changed source, the replacements: each has to occur exactly once
FAULTS = [
    (INFERENCE, 'the elements of a collection are compared in their order',
     [('free_comparison(r->snapshot) && !regroups(r)', 'free_comparison(r->snapshot)')]),
    (INDEX, 'an inference whose conclusion is an unknown is left out',
     [('take_numbers(&s->nodes[next - 1], &n->open)', 'take_numbers(&s->nodes[next - 1], &(number_list){0})')]),
    (INFERENCE, 'an application of an unknown function is taken for an operation',
     [("return tr_own_operation(tr_symbol_name(ctx, symbol));", '(void)ctx; (void)symbol; return false;')]),
    (INFERENCE, 'every inference is tried',
     [('  if (!only_compares(r)) input = TR_NONE;\n', '  input = TR_NONE;\n')]),
    (STORE, 'the sorts of fields are lost when their table grows',
     [('for (size_t i = 0; i < p->ports; ++i) {\n        size_t place = tc_head_place(p->port[i].head, slots);',
       'for (size_t i = 1; i < p->ports; ++i) {\n        size_t place = tc_head_place(p->port[i].head, slots);')]),
    (STORE, 'operations are lost when their table grows',
     [('for (size_t i = 0; i < p->constructors; ++i) {\n        size_t place = tc_head_place(p->constructor[i].head, slots);',
       'for (size_t i = 1; i < p->constructors; ++i) {\n        size_t place = tc_head_place(p->constructor[i].head, slots);')]),
    (INDEX, 'a question about a name leaves out the inferences whose conclusion is an unknown',
     [('take_numbers(&s->nodes[next - 1], &n->open)',
       'take_numbers(&s->nodes[next - 1], term && tc_binder_tag(s->terms, term) == TC_BINDER_NAME ? &(number_list){0} : &n->open)')]),
    (INFERENCE, 'a name is not told apart from the value of an operation',
     [('return form == TR_STRING || form == TR_NAME || form == TR_CODE || form == TR_BIGNAT;',
       'return form == TR_STRING || form == TR_CODE || form == TR_BIGNAT;')]),
    (INDEX, 'inferences are not looked for by an operation around unknowns',
     [('d.given ? tc_triple_get(&s->behind, at, d.what, d.arguments) : 0;',
       'd.given && d.arguments == WHOLE_TERM ? tc_triple_get(&s->behind, at, d.what, d.arguments) : 0;')]),
    (INDEX, 'a question gets the inferences of the one before it', [(' || s->input != input', '')]),
    (INDEX, 'a part that is still to be computed is taken for its value',
     [('TC_INFO_KNOWN | TC_INFO_RANGE_HIGH | TC_INFO_HAS_APPLICATION |', 'TC_INFO_KNOWN | TC_INFO_RANGE_HIGH |')]),
    (CONTEXTS, 'an assumption is left out where the question lacks a name of its answer',
     [('tc_numbers_walk(tc_names_of(t->names, fact->entries->input)); tc_numbers_step',
       'tc_numbers_walk(fact->names); tc_numbers_step')]),
    (CONTEXTS, 'an assumption is left out where the question gets a name only from another assumption',
     [('s->reached[place] = true;\n  count_names(t, s, fact->names);', 's->reached[place] = true;')]),
    # the assumptions that a question can use
    (CONTEXTS, 'an assumption that waits for a second name of the question is left out',
     [('    s->next[place] = *first;\n    *first = place + 1;\n    return;', '    return;')]),
    (CONTEXTS, 'an assumption under other names is looked up without them',
     [('  TcTermMemo *memo = placed ? &t->placed : &t->ranked;\n  uint64_t key = (uint64_t)names << 32 | number;',
       '  TcTermMemo *memo = placed ? &t->placed : &t->ranked;\n  uint64_t key = number; (void)names;')]),
    (INFERENCE, 'what a cited step asks keeps the names of that step',
     [('    asked[i + 1] = names && names[i] ? tc_names_placed(r->contexts->names, names[i], cited) : cited;',
       '    asked[i + 1] = cited;')]),
    # which judgments need all assumptions, and which judgments they ask
    (DEPENDENCIES, 'a computed judgment is asked without the assumptions',
     [('.whole = rule->producer != NULL, .chooses', '.whole = false, .chooses')]),
    (DEPENDENCIES, 'an empty family is asked without the assumptions',
     [('of.whole |= g->kind == TC_CALL_ABSENT || g->kind == TC_CALL_EMPTY;', 'of.whole |= g->kind == TC_CALL_ABSENT;')]),
    (DEPENDENCIES, 'a value is chosen without the assumptions',
     [(f'  of.whole |= {WHOLE_CONTEXT} || (of.chooses && values_offered(r));', f'  of.whole |= {WHOLE_CONTEXT};')]),
    (DEPENDENCIES, 'the context of a question is the one that it had before values were offered',
     [(' &&\n      kept->offered == offered', '')]),
    (DEPENDENCIES, 'a question gets the context of one of another judgment',
     [('(judgment * UINT32_C(0x9e3779b1) ^ facts)', 'facts'), ('kept->judgment == judgment && ', '')]),
    (DEPENDENCIES, 'a question gets the context of one with other assumptions',
     [('(judgment * UINT32_C(0x9e3779b1) ^ facts)', 'judgment'), ('kept->facts == facts && ', '')]),
    (DEPENDENCIES, 'a question gets the context of one with other names',
     [(' ^ names * UINT32_C(0xc2b2ae3d)', ''), ('kept->names == names &&', 'true &&')]),
    (DEPENDENCIES, 'an assumption of a premise is taken to have a value',
     [('      ready = has_values(&w, g->as.call.input) &&\n'
       '              changes_have_values(&w, g->as.call.scope, g->as.call.nscope);',
       '      ready = has_values(&w, g->as.call.input);')]),
    (DEPENDENCIES, 'the output of an inference is taken to have a value',
     [('  ready = ready && has_values(&w, rule->output);\n', '')]),
    (DEPENDENCIES, 'the unknowns of an inference are taken to have values',
     [('  for (uint32_t i = 0; rule->check_parameters && i < rule->parameters && ready; ++i) ready = known[i];\n', '')]),
    (DEPENDENCIES, 'what a computed judgment asks is forgotten',
     [('    for (size_t i = 0; i < p->ncalls; ++i) add_call(x, rule->judgment, p->calls[i]);', '    ;')]),
    (DEPENDENCIES, 'what an absence asks is forgotten',
     [('  case TC_CALL_PREMISE:\n  case TC_CALL_ABSENT: *judgment', '  case TC_CALL_PREMISE: *judgment')]),
    (DEPENDENCIES, 'what is asked about each member of a collection is forgotten',
     [('  case TC_CALL_EACH: *judgment = g->as.each.judgment; return true;\n', '')]),
    (DEPENDENCIES, 'an absence rests on a question that rests on it',
     [('if (of.hidden || tc_numbers_has(n, of.calls, from)) return false;', 'if (of.hidden) return false;')]),
    # when a question has ended, and whether another answer is left
    (QUESTIONS, 'a question ends while one of its ways waits for another question',
     [('q->ended || q->tasks != q->tied + tasks_aside(q) || start_next(r, id)) continue;\n'
       '    take_up(r, id);\n    if (q->tasks) continue;', 'q->ended || start_next(r, id)) continue;\n    take_up(r, id);')]),
    (QUESTIONS, 'the doubt of a question that had ended before is forgotten',
     [('  if (q->ended && !q->answered && q->doubt) r->undecided = true;\n', '')]),
    (QUESTIONS, 'the other answers to what a computed judgment asks are forgotten',
     [('    r->requests[waiting->request].doubt |= r->requests[waiting->asked].partial;\n', '')]),
    (INFERENCE, 'a computed first answer is taken for the only one',
     [(FIRST_ANSWER, FIRST_ANSWER.replace(' || proof.produced', ''))]),
    (INFERENCE, 'the first answer behind an open comparison is taken for the only one',
     [(FIRST_ANSWER, FIRST_ANSWER.replace(' || q->doubt', ''))]),
    (INFERENCE, 'the first answer with a chosen value is taken for the only one',
     [(FIRST_ANSWER, FIRST_ANSWER.replace(' || r->chosen', ''))]),
    # inferences that are laid aside when they have used what they may
    (TURNS, 'an inference with an allowance is never laid aside',
     [('  if (!units || units >= r->work) return;', '  if (units <= SIZE_MAX) return;')]),
    (TURNS, 'an inference is laid aside at once', [('.at = r->work - units', '.at = r->work')]),
    (TURNS, 'what is laid aside waits for the end of what goes on',
     [('(r->idle || r->used[true] < r->used[false]) && waits_beside(r)', 'r->idle && waits_beside(r)')]),
    (TURNS, 'of a question that is laid aside only one thing goes on', [('  if (s->queued) line_up(r, id);\n', '')]),
    (QUESTIONS, 'a question that is laid aside stays there when another one asks it',
     [('  if (!q->ended && rests(r, q) && !rests(r, own) && !laid_aside(own, f->rule)) go_on(r, asked);\n', '')]),
    (QUESTIONS, 'a circle in what is laid aside stays closed',
     [('    if (!has_choice(r, id) || r->requests[id].round != WANTED(r)) continue;\n',
       '    if (!has_choice(r, id) || r->requests[id].round != WANTED(r) || rests(r, &r->requests[id])) continue;\n')]),
    (QUESTIONS, 'a circle stays closed while what is laid aside goes on',
     [('  size_t waiting = tasks_aside(q);', '  size_t waiting = 0;')]),
    (QUESTIONS, 'a circle stays closed while something goes on that only what is laid aside waits for',
     [(' && !laid_aside(&r->requests[f->request], f->rule)', '')]),
    # inferences that end at their first premise
    (DEPENDENCIES, 'an inference is left out although another one answers its first premise',
     [('  if (r->index->of[asked].concluded) return false;\n', '')]),
    (DEPENDENCIES, 'an inference is left out although it makes the assumption that answers its first premise',
     [('    if (!first->as.call.scope || first->as.call.scope[i].kind != TC_SCOPE_RESET) return false;\n', '    ;\n')]),
    (DEPENDENCIES, 'an inference is left out although the question has the assumption that answers its first premise',
     [('  return !tc_numbers_common(t->numbers, context->facts, tc_memo_get(&t->of_judgment, asked));',
       '  (void)context; return true;')]),
    (DEPENDENCIES, 'an inference is left out because nothing answers what it asks to be absent',
     [('rule->goals[0].kind != TC_CALL_PREMISE) return false;',
       '(rule->goals[0].kind != TC_CALL_PREMISE && rule->goals[0].kind != TC_CALL_ABSENT)) return false;')]),
    # closed terms
    (CLOSED, 'a part that stands in many places is made again for each of them',
     [('      if (!out && ++met > FEW) out = memo_get(c, inner, at.below);\n', '')]),
    (CLOSED, 'what a part becomes below some binders is taken for it below others',
     [('memo_get(c, inner, at.below)', 'memo_get(c, inner, 0)'), ('memo_put(c, inner, at.below, out)', 'memo_put(c, inner, 0, out)')]),
    (CLOSED, 'what a part became with other values is taken for it',
     [('  if (++c->round == 0) {', '  if (!c->round && ++c->round == 0) {'), ('  c->memo_count = 0;\n}', '}')]),
    (CLOSED, 'an abstraction is no binder for the terms in it',
     [('.below = at.below + noted_form(n, TC_INFO_EDIT_LAMBDA)', '.below = at.below')]),
    (CLOSED, 'a variable that gets a value is left in its place',
     [('  return bound_within(node_of(c, term), below);\n', '  return bound_within(node_of(c, term), below + 1);\n')]),
    (CLOSED, 'a tuple whose first field becomes a constant is taken for an operation',
     [('made[0] == item[0] && made[0] != c->apply', 'made[0] != c->apply')]),
    (CLOSED, 'the head of an expression is not compared', [('      if (*item != p->what) return TC_CLOSED_NO;\n', '')]),
    (CLOSED, 'what stands behind the head of an expression is not counted', [(' || n->length != p->count + 1) return', ' || n->length <= p->count) return')]),
    (CLOSED, 'the half of a number is taken for a term', [('behind == 2 ? item[1] : item_of(c, n, 1)', 'item[1]')]),
    # the table of terms
    (CORE, 'an item names any expression in which it is the last one',
     [('        if (has_items(t, parent, items, count)) return parent;\n', '        return parent;\n')]),
    (CORE, 'an expression is taken for one that goes on behind its items',
     [('    if (n->length != count) return false;\n', '    if (n->length < count) return false;\n')]),
    (INFERENCE, 'the ninth answer of a question is not known when it comes again',
     [('  if (q->nanswers <= FEW_ANSWERS) return;\n', '  if (q->nanswers <= FEW_ANSWERS + 1) return;\n')]),
    (INFERENCE, 'the ninth answer of a question is lost because another question has it',
     [('return (uint32_t)(q - r->requests) + 1;', '(void)r; (void)q; return 1;')]),
    (INFERENCE, 'the answer that comes last stands in front',
     [('  if (q->nanswers <= FEW_ANSWERS) return;\n',
       '  q->answers[q->nanswers - 1] = q->answers[0];\n  q->answers[0] = answer;\n  if (q->nanswers <= FEW_ANSWERS) return;\n')]),
    # closed questions on the stack
    (STACK, 'the ninth answer of a question on the stack is not known when it comes again',
     [('  *many = few == FEW_ANSWERS;\n', '  *many = a;\n')]),
    (STACK, 'the ninth answer of a question on the stack is lost because another question has it',
     [('tc_triple_get(&r->outputs, question | BY_STACK, output, ANYTHING)', 'tc_triple_get(&r->outputs, BY_STACK, output, ANYTHING)'),
      ('tc_triple_put(&r->outputs, f->question | BY_STACK, output,', 'tc_triple_put(&r->outputs, BY_STACK, output,')]),
    (STACK, 'the answer on the stack that comes last stands in front',
     [('  if (q->last) s->answers[q->last - 1].next = number & (BY_STACK - 1);\n  else q->first = number;\n  q->last = number;\n',
       '  s->answers[number - 1].next = q->first & (BY_STACK - 1);\n  q->first = number;\n  if (!q->last) q->last = number;\n')]),
    (STACK, 'an open question has all its answers',
     [('if (!s->questions[f->asked - 1].given_back) return STUCK;', 'if (!s->questions[f->asked - 1].given_back) return HOLDS;')]),
    (STACK, 'the first answer is taken for the only one of its inference',
     [('keep_answer(r, output, f->rule, s->nchoices > f->choices)', 'keep_answer(r, output, f->rule, false)')]),
    (STACK, 'the inferences behind the first answer are forgotten', [('    more = other == HOLDS;\n', '')]),
    (STACK, 'the first answer behind an open question is taken for the only one',
     [('q->partial = !nothing && (more || q->doubt);', 'q->partial = !nothing && more;')]),
    (STACK, 'the assumptions behind the first answer are forgotten',
     [('(places[i] + 1), i < agree);', '(places[i] + 1), false);')]),
    (STACK, 'a premise has all its answers', [('bool sure = !(asked->answered ? asked->partial : asked->doubt);', 'bool sure = true;')]),
    (STACK, 'an answer that left others decides an absence', [('if (!asked->partial && !asked->doubt) return HOLDS;', 'if (!asked->doubt) return HOLDS;')]),
    (STACK, 'an open question decides an absence', [('if (!asked->partial && !asked->doubt) return HOLDS;', 'if (!asked->partial) return HOLDS;')]),
    (STACK, 'an absence on the stack rests on a question that rests on it',
     [('if (!f->asked && !descends(r, q->judgment, g->as.call.judgment)) {', 'if (false) {')]),
    (STACK, 'an answer is read under the names of its question',
     [('c->value = renamed_closed(r->contexts, c->reached, a->output, true);', 'c->value = a->output;')]),
    (JUDGMENTS, 'the sorts in the text of an inference are looked at in terms that the solver has not read',
     [(' &&\n           (*out = tr_term_of(context, *out)) != TR_NONE;\n', ';\n')]),
    (FRAME_VALUES, 'the solver goes on with a value that it has not read',
     [('  if (answer == TC_CLOSED_YES && !tc_closed_read_values(r->closed, place)) tc_out_of_memory();\n', '')]),
    (STACK, 'a second way cites what the first one has found', [('  s->nfound = c.uses;\n', '')]),
    (STACK, 'an answer is kept as often as it is found',
     [('  if (has_output(r, f->question, output, &many)) return MISSES;\n', '  has_output(r, f->question, output, &many);\n')]),
    (STACK, 'an answer on the stack is found again without the assumptions under which it holds',
     [('!tc_triple_put(&r->known, judgment_key(judgment, by_inferences), input, context->number, id | BY_STACK)', '!tc_triple_put(&r->known, judgment_key(judgment, by_inferences), input, 1, id | BY_STACK)')]),
    (STACK, 'what an inference assumes on the stack is lost',
     [('    facts = changed_facts(r->contexts, facts, g->as.call.scope, g->as.call.nscope, s->made);\n', '')]),
    (STACK, 'the steps on the stack keep the sorts', [('  if (!f->formed || !text_keeps_sorts(r, f->rule - 1)) {', '  if (false) {')]),
    (STACK, 'an atom that is met below an inference on the stack comes too late for it',
     [('if (!f->formed || !text_keeps_sorts(r, f->rule - 1)) {', 'if (!f->formed) {')]),
    (STACK, 'what is asked on the stack is formed', [('  return question_formed(r, &q);\n', '  return true;\n')]),
    (STACK, 'what is assumed beside an absence is formed', [('  if (g->kind == TC_CALL_ABSENT && !goal_formed(', '  if (false && !goal_formed(')]),
    (STACK, 'what was taken back is stated for an absence', [('    if (known && g->kind == TC_CALL_ABSENT) {\n', '    if (false) {\n')]),
    (STACK, 'the stack keeps the turn of others', [('    if (others_wait(r)) return false;\n', '')]),
    (STACK, 'an inference with an allowance is taken on the stack as if it had none', [('  f->limit = try_limit(r, q);\n', '')]),
    (STACK, 'the try of an inference is not one for what it asks', [('  size_t outer = s->nframes > 1 ? f[-1].limit : 0;\n', '  size_t outer = 0;\n')]),
    (STACK, 'the try of an inference hides one further out',
     [('  return units >= r->work ? outer : r->work - units > outer ? r->work - units : outer;\n',
       '  return units >= r->work ? outer : r->work - units;\n')]),
    # all derivations, and all proofs up to a height
    (INFERENCE, 'one derivation is taken for all', [('    if (r->candidates.derivations) return false;\n', '')]),
    (JUDGMENTS, 'one proof is taken for all', [('        views.nothing = TR_NONE;\n', '')]),
    (JUDGMENTS, 'the proofs of the first answer are taken for all', [('        views.first = NULL;\n', '')]),
    (INFERENCE, 'proofs above the height are taken to be none',
     [('  if (!changed && r->boundary) r->requests[r->root].doubt = true;\n', '')]),
    # absences that are asked, and those of a derivation that is read
    (FORMATION, 'what is asked to be absent is not formed behind an unknown output',
     [('(!omitted || tc_ground(terms, domain))', '!omitted')]),
    (INFERENCE, 'a derivation is wrong where an absence stays open',
     [('    r->undecided |= !found && (doubt || spent);\n', '')]),
    (INFERENCE, 'a derivation is wrong where an absence is not decided within the budget',
     [('    r->cut |= !found && !spent && probe.cut;\n', '')]),
    (FORMATION, 'a name gets the sort of its place also where this sort mentions a bound name',
     [('status = tc_indices_within(terms, known, 0) ?\n'
       '                        record_open_name(terms, infer, frame->value, known) : TC_DECIDED_DECLINED;',
       'status = record_open_name(terms, infer, frame->value, known);')]),
    # inferences whose steps need no check of their sorts
    (JUDGMENTS, 'an operation without a declaration has every sort',
     [('kept = judgment_ask(sites, &step, &work) == TR_ADMITTED;', 'kept = judgment_ask(sites, &step, &work) != TR_REFUSED;')]),
    (JUDGMENTS, 'a judgment without declared sorts says the sorts of what stands in it',
     [('return mode->sorts || (!mode->inputs && !mode->outputs);', 'return true;')]),
    (JUDGMENTS, 'a question is formed although an input waits for an output',
     [('judgment_port_position(terms, mode, i - 1 - k) >= mode->inputs) return false;',
       'judgment_port_position(terms, mode, i - 1 - k) >= mode->inputs) continue;')]),
    (JUDGMENTS, 'a name without a sort of its own keeps the sorts',
     [('        if (!judgment_opened_bound(program->context, text, i)) return false;\n', '        (void)judgment_opened_bound;\n')]),
    (JUDGMENTS, 'the sorts of the unknowns of an inference are not compared with their places',
     [('.nvalues = info->telescope ? text->parameters : 0}', '.nvalues = 0}')]),
    (JUDGMENTS, 'an unknown takes a free atom that the question lacks',
     [('if (rule >= program->nrules || !program->first_order || tc_free_atoms_met(sites->formation.terms)) return false;',
       'if (rule >= program->nrules || !program->first_order) return false;'),
      ('if (kept && !terms->failed && !tc_free_atoms_met(terms))', 'if (kept && !terms->failed)')]),
    (JUDGMENTS, 'what a premise asks for and expects is taken for formed',
     [('        if (!judgment_scheme_stated(program, s, (tc_assumption){.judgment = goal->as.call.judgment,',
       '        if (false && !judgment_scheme_stated(program, s, (tc_assumption){.judgment = goal->as.call.judgment,')]),
    (JUDGMENTS, 'what a premise expects is taken for formed',
     [('goal->kind == TC_CALL_PREMISE ? goal->as.call.output : TR_NONE;', 'TR_NONE;')]),
    (JUDGMENTS, 'what is asked to be absent is taken for formed',
     [('        if (!judgment_asked_goal(goal)) continue;', '        if (goal->kind != TC_CALL_PREMISE) continue;')]),
    (JUDGMENTS, 'the answer of an inference is taken for formed',
     [('(tc_assumption){.judgment = rule->judgment, .input = rule->input, .output = rule->output}',
       '(tc_assumption){.judgment = rule->judgment, .input = rule->input}')]),
    (JUDGMENTS, 'what an inference assumes is taken for formed',
     [('if (scope->kind == TC_SCOPE_WITH && !judgment_scheme_stated(program, s, scope->with)) return false;',
       'if (scope->kind == TC_SCOPE_WITH && scope->with.family == JUDGMENT_BINDING && !judgment_scheme_stated(program, s, scope->with)) return false;')]),
    (JUDGMENTS, 'an unknown of an inference is taken for a name that it opens',
     [('tr_name(program->context, text->fresh + i)', 'tr_name(program->context, i)')]),
    # inferences and programs outside of the theorem about these
    (JUDGMENTS, 'an equation keeps the sorts',
     [('               goal->kind == TC_CALL_EMPTY;', '               goal->kind == TC_CALL_EMPTY || goal->kind == TC_CALL_EQUATION;')]),
    (JUDGMENTS, 'an atom that is read keeps the sorts',
     [('               goal->kind == TC_CALL_EMPTY;', '               goal->kind == TC_CALL_EMPTY || goal->kind == TC_CALL_READ;')]),
    (JUDGMENTS, 'an opened name can stand for a function',
     [(' || !tc_sort_of_terms(terms, scope->with.output)))', '))')]),
    (CONTEXTS, 'a name of the question can stand for a function',
     [('  if (!tc_sort_of_terms(tr_ctx_table(t->ctx), a->output)) n->value.sorts_of_terms = false;\n', '')]),
    (JUDGMENTS, 'an unknown without a declared sort keeps the sorts',
     [('text->admission || text->producer || text->locals != text->parameters ||', 'text->admission || text->producer ||')]),
    (JUDGMENTS, 'an unknown can take functions',
     [('(unknowns ? !tc_first_order_telescope(terms, unknowns) : text->locals != 0)', '(!unknowns && text->locals)')]),
    (JUDGMENTS, 'a judgment can be about a function of functions',
     [('            all = tc_first_order_sort(terms, tc_item(terms, mode->sorts, k));', '            all = true;')]),
    (JUDGMENTS, 'a judgment with a telescope can be about a function of functions',
     [('        all = all && (!mode->telescope || tc_first_order_telescope(terms, mode->telescope));\n', '')]),
    (FORMATION, 'terms that are written differently can be equal by a law of collections',
     [('if (program->collections || program->cancellation.outer) return false;', 'if (program->cancellation.outer) return false;')]),
    (FORMATION, 'terms that are written differently can be equal by a cancellation',
     [('if (program->collections || program->cancellation.outer) return false;', 'if (program->collections) return false;')]),
    (FORMATION, 'an operation can take a function of functions',
     [('        if (!tc_first_order_operation(terms, &program->constructor[i])) return false;',
       '        if (calculus_word(terms, program->constructor[i].head)) return false;')]),
    (FORMATION, 'a field can be a function of functions',
     [('        if (program->port[i].equational && !tc_first_order_sort(terms, program->port[i].sort)) return false;\n', '')]),
    (FORMATION, 'a function sort can be the value of an unknown',
     [('if ((kind != TC_SYMBOL && kind != TC_STRING) || calculus_word(terms, operation->head)) return false;',
       'if (kind != TC_SYMBOL && kind != TC_STRING) return false;')]),
    (FORMATION, 'a constant can be a function',
     [('    return result && tc_sort_of_terms(terms, result);', '    return result != 0;')]),
    (FORMATION, 'a constant without a telescope can be a function',
     [(' : tc_sort_of_terms(terms, operation->type);', ' : true;')]),
    (FRAME_VALUES, 'values that are not found by matching are taken for formed',
     [('  f->formed = false; /* its values are not found by matching alone any more */\n', '')]),
    (INFERENCE, 'every question is taken for formed',
     [('  if (r->views.asks(r->views.data, &step, &r->work, &asks) != TR_ADMITTED || asks != r->views.asks_nothing) return false;',
       '  (void)step; (void)asks;')]),
    (INFERENCE, 'a question that waits for the sort of a name is taken for formed',
     [('&step, &r->work, &asks) != TR_ADMITTED || asks != r->views.asks_nothing) return false;',
       '&step, &r->work, &asks) != TR_ADMITTED) return false;')]),
    (INFERENCE, 'every premise asks something that is formed', [('  if (f->formed) child.sorts = FORMED;', '  child.sorts = FORMED;')]),
    (INFERENCE, 'an assumption about something else than its question is taken for formed',
     [('record_answer(r, at, proof, NULL, NULL, at->sorts == FORMED);', 'record_answer(r, at, proof, NULL, NULL, true);')]),
    (INFERENCE, 'what a cited answer asks for is lost',
     [('    f->formed = f->formed && note_of(r, m->answer).asks == r->views.asks_nothing;\n', '')]),
    (INFERENCE, 'an answer of the queue is found again without the assumptions under which it holds',
     [('!tc_triple_put(&r->known, judgment_key(q.judgment, q.by_inferences), q.input, q.context->number, (uint32_t)r->nrequests)',
       '!tc_triple_put(&r->known, judgment_key(q.judgment, q.by_inferences), q.input, 1, (uint32_t)r->nrequests)')]),
    (INFERENCE, 'an assumption that a cited answer lacks is not looked at',
     [('    tell_unseen(t, names ? names[use->parent] : 0, cited->facts, use->declarations, use->ndecls, &facts, &n, &cap);\n', '    (void)cited;\n')]),
    (INFERENCE, 'an unknown without a value is taken for formed',
     [('  for (uint32_t i = 0; formed && i < r->rules[f->rule].parameters; ++i) formed = f->locals[i] != TR_NONE;\n', '')]),
    (INFERENCE, 'the second search takes first answers as well',
     [(' views.again : r->work;\n  views.first = NULL;\n', ' views.again : r->work;\n  views.again = 0;\n')]),
    (INFERENCE, 'the second search has no answer for the question itself until it has them all',
     [('.before = before, .first_answer = one};', '.before = before, .first_answer = false}; (void)one;')]),
    (STACK, 'on the stack the second search has every answer for the question itself',
     [('  s->questions[id - 1].wants_first |= q->first;\n', '')]),
    (INFERENCE, 'the second search ends with the first answer when another one is expected',
     [('bool one = !r->target && views.first(', 'bool one = views.first(')]),
    (INFERENCE, 'the assumptions of a question are not there in the second search',
     [('asked.input, before->report.root_scope, before->report.nroot_scope))', 'asked.input, NULL, 0))')]),
    (INFERENCE, 'a question that the second search has not decided in time counts as one that met the end of the budget',
     [('  if (budget && r->before) return TR_NO_VERDICT;\n', '')]),
    (INFERENCE, 'a limit that the second search meets counts as the end of its units',
     [('if (budget && r->before) return', 'if (r->before) return')]),
    (INFERENCE, 'what only the first search has found is lost',
     [('if (second.report.verdict != TR_ADMITTED && first->report.nanswers) {', 'if (false) {')]),
    (INFERENCE, 'what only the second search has found is lost when it has not ended',
     [('    if (!tc_memory_short()) add_answers(first, &second);\n', '')]),
    (INFERENCE, 'an answer of both searches is told twice',
     [('    if (!bsearch(&more->evidence[answer - 1].output, outputs, known, sizeof *outputs, number_order))\n', '')]),
    (INFERENCE, 'the steps of the second search are numbered as if there were no others',
     [('for (size_t j = 0; j < more->evidence[i].nparents; ++j) more->evidence[i].parents[j] += steps;', '')]),
    (INFERENCE, 'a derivation is read back without a second search for what it asks to be absent',
     [('    if (doubt && !probe.cut && !probe.bound && views.first && views.again && r->work) {', '    if (false) {')]),
    (INFERENCE, 'the end of the units of such a search counts as that of the budget',
     [('bool spent = second && probe.cut && (!probe.bound || leaves_others(probe.bound));', 'bool spent = false;')]),
    (JUDGMENTS, 'a derivation is read back without the settings of its question',
     [('.formation = {terms, formation, how}, .question = question};',
       '.formation = {terms, formation, NULL}, .question = question};')]),
    (INFERENCE, 'an atom that is met below an inference comes too late for it',
     [('bool formed = f->formed && keeps_sorts(r, f->rule, &r->requests[f->request]);', 'bool formed = f->formed;')]),
    (DEPENDENCIES, 'the places of lines that are gone count as known',
     [('  if (x->count > count) x->count = count;\n', '')]),
    (DEPENDENCIES, 'an inference that is gone still answers',
     [('  if (x->sought > count) forget_inferences(x);\n', '')]),
    (DEPENDENCIES, 'the stack has still read an inference that is gone',
     [('  free_stack_program(x->stack);\n  *x = (TcInferenceIndex){', '  *x = (TcInferenceIndex){.stack = x->stack, ')]),
    (DEPENDENCIES, 'a line has the numbers of arguments of the one that stood in its place',
     [('  for (size_t i = count; i < before && i < x->arities; ++i) x->arity[i] = 0;\n', '')]),
    (BINDER, 'a variable below 64 other binders is taken for the nearest one',
     [('    if (index >= INDEX_COUNT || binder->terms->measure', '    index %= INDEX_COUNT;\n    if (binder->terms->measure')]),
    (BINDER, 'a substitution stops 128 places below the root',
     [('            result = edit_records(edit, term, depth, work, tuples, lifts);\n            if (!result) return 0;\n            if (height)',
       '            result = height >= NARROW_DEPTH ? term : edit_records(edit, term, depth, work, tuples, lifts);\n'
       '            if (!result) return 0;\n            if (height)')]),
    (INFERENCE, 'a search has a verdict although the table lacks a term',
     [('  if (lacks_terms(r) || r->cut || doubtful(r)) return unsettled(r);', '  if (r->cut || doubtful(r)) return unsettled(r);')]),
    (JUDGMENTS, 'a store that was not read whole is taken for the store',
     [('    judgment_entry_free(entry);\n    return false;\n}\n\n/* The store as', '    return false;\n}\n\n/* The store as')]),
    (REPLAY, 'a derivation has a verdict although the table lacks a term',
     [('if (lacks_terms(&r) || r.cut ', 'if (r.cut ')]),
    (MEMORY, 'a text goes on behind a part that has found no room',
     [("""        if (!grown) {
            free(*t->text);
            *t->length = 0;
        }
        *t->text = grown;
""", '        if (!grown) return (ssize_t)length;\n        *t->text = grown;\n')]),
    (MEMORY, 'nobody is told that a text has found no room',
     [('    if (!*t->text) return 0;\n', '    if (!*t->text) return (ssize_t)length;\n'),
      ('    return whole ? 0 : EOF;\n', '    return 0;\n')]),
]


def main():
    work = Path(sys.argv[1])
    work.mkdir(parents=True, exist_ok=True)
    command = sys.argv[2:]
    sources = [a for a in command if a.endswith('.c')]
    linked = [a for a in command if a.endswith(('.o', '.a')) or a.startswith('-l')]
    flags = [a for a in command if a not in sources and a not in linked]
    main_file, *library = sources

    def compile_one(source, out, *more):
        subprocess.run([*flags, '-w', *more, '-c', source, '-o', out], check=True)
        return out

    def compile_changed(source, text, place):
        """the unit of a source, with another text for that source and all its neighbours as they are"""
        directory = place / 'changed'
        directory.mkdir(parents=True, exist_ok=True)
        for file in directory.iterdir(): file.unlink()
        for file in Path(source).parent.iterdir():
            if file.is_file() and file.name != Path(source).name: (directory / file.name).symlink_to(file.resolve())
        (directory / Path(source).name).write_text(text)
        unit = UNIT.get(source, source)
        return unit, compile_one(directory / Path(unit).name, place / 'changed.o', '-O0')     # it runs small programs only

    objects = {s: compile_one(s, work / (Path(s).stem + '.o')) for s in library}
    runner = compile_one(main_file, work / 'runner.o')
    besides = {name: compile_one(HERE / f'{name}.c', work / f'{name}.o') for name in BESIDES}

    in_the_queue = {**os.environ, 'CETTA_CHECK': 'tcalc.shortcuts=reference'}

    def written(command, **more):
        """what a run writes, or nothing if it does not come to an end"""
        try: run = subprocess.run(command, capture_output=True, timeout=60, **more)
        except subprocess.TimeoutExpired: return None
        return run.stdout + run.stderr

    def failing(place, changed=None, replaced=None):
        """the fixtures that fail when the object of one source is replaced, and otherwise the tests besides them"""
        linkable = [replaced if s == changed else o for s, o in objects.items()]
        subprocess.run([*flags, runner, *linkable, *linked, '-o', place / 'runner'], check=True)
        bad = []
        for fixture in FIXTURES:
            page, expected = HERE / f'{fixture}.tcalc', (HERE / f'{fixture}.expected').read_bytes()
            if written([place / 'runner', page]) != expected: bad.append(fixture)
            if written([place / 'runner', page], env=in_the_queue) != expected: bad.append(f'{fixture} in the queue')
        for page in PLANS:
            if written([place / 'runner', '--plans', page]) != page.with_suffix('.plans').read_bytes(): bad.append(f'plans/{page.stem}')
        for name, script in BESIDES.items():
            if bad: break
            test = place / name
            subprocess.run([*flags, besides[name], *linkable, *linked, '-o', test], check=True)
            for command in ([sys.executable, '-B', HERE / file, test] for file in script) if script else [[test]]:
                if bad: break
                if subprocess.run(command, capture_output=True, timeout=600).returncode: bad.append(Path(command[-2]).name if script else name)
            test.unlink()
        return bad

    if bad := failing(work): sys.exit(f'FAIL: without a fault {bad} fail')
    texts = []
    for source, name, changes in FAULTS:
        text = Path(source).read_text()
        for old, new in changes:
            if text.count(old) != 1: sys.exit(f'FAIL: {source}: {text.count(old)} places for the fault "{name}": {old}')
            text = text.replace(old, new)
        texts.append((source, text))

    def failing_with(number):
        """the fixtures that fail with this fault, in a directory of its own that is empty of large files afterwards"""
        place = work / f'fault-{number}'
        bad = failing(place, *compile_changed(*texts[number], place))
        for file in (place / 'runner', place / 'changed.o'): file.unlink()
        return bad

    unnoticed = 0
    with ThreadPoolExecutor(max(1, min(8, (os.cpu_count() or 1) // 2))) as faults:
        for (_, name, _), bad in zip(FAULTS, faults.map(failing_with, range(len(FAULTS)))):
            print(f'{"noticed" if bad else "NOT NOTICED"}: {name} ({", ".join(bad)})', flush=True)
            unnoticed += not bad
    if unnoticed: sys.exit(f'FAIL: {unnoticed} planted faults are not noticed')
    print(f'PASS: {len(FAULTS)} planted faults in what the checker leaves out are noticed')


if __name__ == '__main__': main()
