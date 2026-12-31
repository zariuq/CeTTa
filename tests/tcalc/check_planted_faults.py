"""Plant one fault at a time where the judgment checker leaves something out. The tests have to notice each.

Inferences and assumptions that cannot answer a question are left out. So is everything behind the first answer where one is
enough, and a question that ends without an answer is refused only if no doubt is left. A fault there makes the checker
refuse what has a proof, or accept an absence that is not one, and only for some forms of a question. Which steps need no
check of their sorts is seen in what tcalc_main --plans writes. Each fixture runs twice, with the same expected text: closed
questions are answered on the stack, and with CETTA_CHECK=tcalc.shortcuts=reference all of them go through the queue. What
no fixture shows, since it needs several questions, a list of inferences that gets shorter, terms that are dropped while a
question is open or memory that is refused, is seen by the tests of BESIDES.

    check_planted_faults.py WORK COMMAND ..

COMMAND compiles and links tests/tcalc/tcalc_main.c with the sources of the checker, without -o. WORK is a directory for the
objects and the changed sources."""
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

from fixture_jobs import fixture_jobs

HERE = Path(__file__).resolve().parent
INFERENCE, INDEX, STORE, CORE, CLOSED, NAMES, POOL, DIGITS = (
    f'native/tcalc/tcalc_{name}.c' for name in ('inference', 'conclusions', 'store', 'core', 'closed', 'names', 'pool', 'digits'))
CONTEXTS, DEPENDENCIES, QUESTIONS, TURNS, JUDGMENTS, SESSIONS, FRAME_VALUES, STACK, DROPS, REPLAY, KEPT, UNKNOWNS = (
    f'native/tcalc/tcalc_{name}.inc' for name in ('contexts', 'dependencies', 'questions', 'turns', 'judgments', 'sessions',
                                                  'frame_values', 'stack', 'stack_drops', 'replay', 'kept', 'unknowns'))
FORMATION = 'native/tcalc/tcalc_formation.c'
BINDER = 'native/tcalc/tcalc_binder.c'
TEXTS = 'native/open_memstream_v1.h'
FIXTURES = ('inferences_by_operation', 'inferences_by_collection', 'inferences_beside', 'inferences_beside_a_name',
            'names_of_a_context',
            'absence_beside_names', 'conclusions_with_computed_parts', 'names_below_binders', 'names_of_their_own',
            'what_a_question_depends_on', 'values_out_of_the_context', 'judgments_that_ask_each_other',
            'doubt_of_earlier_questions', 'doubt_behind_a_rule', 'first_answers_that_left_others', 'all_proofs',
            'derivations_cut',
            'absence_with_an_output', 'absence_read_back', 'absence_read_back_open', 'absence_read_back_endless',
            'absence_read_back_short', 'absence_read_back_unread', 'allowances',
            'inferences_that_keep_sorts', 'atoms_that_a_question_lacks', 'answers_that_wait_for_a_sort',
            'inputs_that_wait_for_an_output', 'circles_with_all_answers', 'circles_with_first_answers', 'circles_that_end_together', 'circles_beside_endless_work',
            'questions_that_only_an_assumption_answers', 'inferences_that_differ_in_one_place',
            'first_answers_of_closed_questions', 'several_ways_to_an_answer', 'atoms_that_an_allowance_meets',
            'atoms_that_the_queue_meets',
            'assumptions_that_are_taken_back', 'second_search', 'answers_of_both_searches', 'values_that_no_text_has',
            'terms_that_no_text_has', 'parts_that_stand_many_times', 'answers_of_a_given_form', 'answers_that_come_twice',
            'open_input_after_retry', 'open_output_after_retry',
            'computed_numbers', 'questions_with_unknowns', 'unknowns_below_binders', 'conditions_that_wait',
            'unknowns_of_any_value', 'unsettled_guard', 'unassigned_in_absence')
BESIDES = {'tcalc_inference_index_test': [], 'tcalc_binder_test': [], 'tcalc_frame_values_test': [], 'tcalc_dropped_terms_test': [],
           'tcalc_digits_test': [], 'tcalc_names_test': [], 'tcalc_text_test': [],
           'tcalc_session_main': ['check_session_terms.py', 'check_session_sequents.py', 'check_question_sizes.py',   # a program, and what runs it
                                  'check_question_terms.py --pages', 'check_session_answers.py', 'check_plain_order.py']}
PLANS = sorted((HERE / 'plans').glob('*.tcalc'))
UNIT = {STORE: 'native/tcalc/tcalc_core.export.c', CORE: 'native/tcalc/tcalc_core.export.c', FRAME_VALUES: INFERENCE, CONTEXTS: INFERENCE, DEPENDENCIES: INFERENCE, QUESTIONS: INFERENCE, TURNS: INFERENCE,
        TEXTS: 'native/tcalc/tcalc_memory.c', STACK: INFERENCE, DROPS: INFERENCE, REPLAY: INFERENCE, KEPT: INFERENCE,
        UNKNOWNS: INFERENCE,
        JUDGMENTS: 'native/tcalc/tcalc_syntax.c', SESSIONS: 'native/tcalc/tcalc_syntax.c'}     # the source that includes the changed one
FIRST_ANSWER = '(q->next_rule || q->tasks > 1 || proof.produced || q->doubt || r->undecided || r->chosen)'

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
       'd.given && d.arguments == TC_WHOLE_TERM ? tc_triple_get(&s->behind, at, d.what, d.arguments) : 0;')]),
    (INDEX, 'a question gets the inferences of the one before it', [(' || s->input != input', '')]),
    (INDEX, 'a part that is still to be computed is taken for its value',
     [('TC_INFO_KNOWN | TC_INFO_RANGE_HIGH | TC_INFO_HAS_APPLICATION |', 'TC_INFO_KNOWN | TC_INFO_RANGE_HIGH |')]),
    (CONTEXTS, 'an assumption is left out where the question lacks a name of its answer',
     [('tc_numbers_covered(t->numbers, fact->input_names, s->counts, &missing)',
       'tc_numbers_covered(t->numbers, fact->names, s->counts, &missing)')]),
    (CONTEXTS, 'an assumption is left out where the question gets a name only from another assumption',
     [('  tc_numbers_put(t->numbers, fact->names, s->counts);\n', '')]),
    # the assumptions that a question can use
    (CONTEXTS, 'a context tells the judgment of its last assumption only',
     [('tc_numbers_add(t->numbers, outer->judgments, a->judgment)', 'tc_numbers_add(t->numbers, 0, a->judgment)')]),
    (CONTEXTS, 'an assumption that waits for a second name of the question is left out',
     [('    s->next[place] = s->waiting[missing];\n    s->waiting[missing] = place + 1;\n', '')]),
    (CONTEXTS, 'an assumption under other names is looked up without them',
     [('  TcTermMemo *memo = placed ? &t->placed : &t->ranked;\n  uint64_t key = (uint64_t)names << 32 | number;',
       '  TcTermMemo *memo = placed ? &t->placed : &t->ranked;\n  uint64_t key = number; (void)names;')]),
    (INFERENCE, 'what a cited step asks keeps the names of that step',
     [('    asked[i + 1] = names && names[i] ? tc_names_placed(r->contexts->names, names[i], cited) : cited;',
       '    asked[i + 1] = cited;')]),
    # which judgments need all assumptions, and which judgments they ask
    (DEPENDENCIES, 'a computed judgment is asked without the assumptions',
     [('.whole = rule->producer != NULL, .chooses', '.whole = false, .chooses')]),
    (DEPENDENCIES, 'an answer is computed although something is assumed that the inferences for it ask',
     [('return of->whole || tc_numbers_shared(r->contexts->numbers, context->judgments, r->index->numbers, of->calls);',
       'return of->whole;')]),
    (DEPENDENCIES, 'an empty family is asked without the assumptions',
     [('of.whole |= g->kind == TC_CALL_ABSENT || g->kind == TC_CALL_EMPTY;', 'of.whole |= g->kind == TC_CALL_ABSENT;')]),
    (DEPENDENCIES, 'a value is chosen without the assumptions',
     [('  of.whole |= r->whole || (of.chooses && values_offered(r));', '  of.whole |= r->whole;')]),
    (DEPENDENCIES, 'the context of a question is the one that it had before values were offered',
     [('uint32_t how = values_offered(r) | ', 'uint32_t how = ')]),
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
     [('      add_call(x, rule->judgment, p->calls[i]);\n', '')]),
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
     [('(q->ended && !q->answered && q->doubt) || ', '')]),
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
    (STACK, 'an inference that has reached its limit in the queue goes on when its premise is asked on the stack',
     [('  if (limit_reached(r)) return false;\n', '')]),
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
     [('  if (!tc_numbers_has(t->numbers, context->judgments, asked)) return true;\n', '  return true;\n')]),
    (DEPENDENCIES, 'an inference is left out although its first premise asks about a part of the input only',
     [('  if (!input || first->as.call.input != rule->input) return false;\n', '  if (!input) return false;\n')]),
    (DEPENDENCIES, 'an inference is left out although its question has been asked under a new assumption',
     [('  if (!input || first->as.call.input != rule->input) return false;\n  index_facts(t);\n',
       '  if (!input || first->as.call.input != rule->input) return false;\n')]),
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
     [('        const TcNode *an = t->node + anchor;\n'
       '        akind = an->kind;\n'
       '        parent = (TcTerm)an->value;\n'
       '    }\n'
       '    if (akind == TC_EXPRESSION) {\n'
       '        if (!parent) return new_expression_direct(t, items, count, anchor);\n'
       '        TcTerm p = parent & ~TC_PARENT_HAS_SLOT;\n'
       '        if (p != anchor && has_items_in(t->node + p, t->item, items, count)) return p;\n',
       '        const TcNode *an = t->node + anchor;\n'
       '        akind = an->kind;\n'
       '        parent = (TcTerm)an->value;\n'
       '    }\n'
       '    if (akind == TC_EXPRESSION) {\n'
       '        if (!parent) return new_expression_direct(t, items, count, anchor);\n'
       '        TcTerm p = parent & ~TC_PARENT_HAS_SLOT;\n'
       '        if (p != anchor) return p;\n')]),
    (CORE, 'an expression is taken for one that goes on behind its items',
     [('    if (n->kind != TC_EXPRESSION || n->length != count) return false;\n',
       '    if (n->kind != TC_EXPRESSION || n->length < count) return false;\n')]),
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
     [('  if (q->first) s->answers[q->last - 1].next = number & (BY_STACK - 1);\n  else q->first = number;\n  q->last = number;\n',
       '  s->answers[number - 1].next = q->first & (BY_STACK - 1);\n  if (!q->first) q->last = number;\n  q->first = number;\n')]),
    (STACK, 'an open question has all its answers',
     [('if (asked->ended || asked->leaning) return HOLDS;', 'if (!asked->given_back) return HOLDS;')]),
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
     [('q->by_inferences), q->input, q->context};', 'q->by_inferences), q->input, 1};')]),
    (STACK, 'what an inference assumes on the stack is lost',
     [('    facts = changed_facts(r->contexts, facts, g->as.call.scope, g->as.call.nscope, s->made);\n', '')]),
    (STACK, 'the steps on the stack keep the sorts', [('  if (!f->formed || !text_keeps_sorts(r, f->rule - 1)) {', '  if (false) {')]),
    (STACK, 'an atom that is met below an inference on the stack comes too late for it',
     [('if (!f->formed || !text_keeps_sorts(r, f->rule - 1)) {', 'if (!f->formed) {')]),
    (STACK, 'what is asked on the stack is formed', [('  bool formed = question_formed(r, &q);\n', '  bool formed = true;\n')]),
    (STACK, 'what is assumed beside an absence is formed', [('  if (g->kind == TC_CALL_ABSENT && !goal_formed(', '  if (false && !goal_formed(')]),
    (STACK, 'what was taken back is stated for an absence', [('    if (known && g->kind == TC_CALL_ABSENT) {\n', '    if (false) {\n')]),
    (STACK, 'the stack keeps the turn of others', [('    if (others_wait(r)) return false;\n', '')]),
    (STACK, 'an inference with an allowance is taken on the stack as if it had none', [('  f->limit = try_limit(r, q);\n', '')]),
    (STACK, 'the try of an inference is not one for what it asks', [('  size_t outer = s->nframes > 1 ? f[-1].limit : 0;\n', '  size_t outer = 0;\n')]),
    (STACK, 'the try of an inference hides one further out',
     [('  return units >= r->work ? outer : r->work - units > outer ? r->work - units : outer;\n',
       '  return units >= r->work ? outer : r->work - units;\n')]),
    # questions with unknowns
    (UNKNOWNS, 'the first answer to a question with unknowns is taken for all',
     [('*every = q->goal && shown == q->unknowns && shown == n.count && !made.reach;', '*every = q->goal != TR_NONE;'),
      ('    for (uint32_t i = 0; *every && i < q->unknowns; ++i) *every = tr_term_arg(ctx, said, i) == tr_local(ctx, i);\n', '')]),
    (UNKNOWNS, 'what is expected of an output does not belong to the question',
     [('  if (child->expected) key[parts++] = child->expected;\n', '')]),
    (UNKNOWNS, 'a condition that some values can break is taken to hold',
     [('return verdict == TR_ADMITTED ? CONDITION_HOLDS : CONDITION_WAITS;', 'return CONDITION_HOLDS;')]),
    (UNKNOWNS, 'a condition that has waited to the end is forgotten', [('  else r->undecided |= waits;\n', '  else (void)waits;\n')]),
    (INFERENCE, 'an absence fails for all values because it fails for some',
     [('found && question->goal && !question->answered &&', 'false &&')]),
    (UNKNOWNS, 'an absence is not asked of all values',
     [('  if (ask_absence_of_all(r, f)) return LACKS_VALUE;\n', '')]),
    (UNKNOWNS, 'a value is chosen for which something is absent', [('.kind == TC_CALL_ABSENT) return NO_ANSWER;', '.kind == TC_CALL_ABSENT && !r) return NO_ANSWER;')]),
    (UNKNOWNS, 'a derivation does not say what a condition was about',
     [('  if (!known || (f->world && question_of(f)->expected)) note_condition(r, f, g);\n', '')]),
    (UNKNOWNS, 'what is expected of an output gives a value to the pattern of an absence', [(' || has_free_pattern(r, f)) return true;', ') return true;')]),
    (UNKNOWNS, 'the pattern of an absence waits for a value',
     [('bool waits = value && (tc_numbers_has(r->index->numbers, determined, tr_term_index(ctx, term)) || left_by_answer(f, value));',
       'bool waits = value; (void)determined;')]),
    (UNKNOWNS, 'an unknown that has the sort of a parameter is taken for one without a sort',
     [('  for (uint32_t i = 0; values->domain && rule->check_parameters', '  for (uint32_t i = 0; false && rule->check_parameters')]),
    (UNKNOWNS, 'an unknown that an answer has left open is taken for one without a sort',
     [('  for (size_t i = 0; f->given && !sort && i < f->nparents; ++i) {', '  for (size_t i = 0; false && i < f->nparents; ++i) {')]),
    (UNKNOWNS, 'the names of a question are no values', [('  if (at <= tc_numbers_count(n, names)) {', '  if (false) {')]),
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
     [('record_answer(r, at, proof, NULL, NULL, at->sorts == FORMED, uplain, true);', 'record_answer(r, at, proof, NULL, NULL, true, uplain, true);')]),
    (INFERENCE, 'what a cited answer asks for is lost',
     [('    f->formed = f->formed && note_of(r, m->answer).asks == r->views.asks_nothing;\n', '')]),
    (STACK, 'an answer of the queue is found again without the assumptions under which it holds',
     [('q->goal ? q->goal : q->input, q->context->number};', 'q->goal ? q->goal : q->input, 1};')]),
    (INFERENCE, 'an assumption that a cited answer lacks is not looked at',
     [('    tell_unseen(t, names ? names[use->parent] : 0, cited->facts, use->declarations, use->ndecls, &facts, &n, &cap);\n', '    (void)cited;\n')]),
    (INFERENCE, 'an unknown without a value is taken for formed',
     [('  for (uint32_t i = 0; formed && i < r->rules[f->rule].parameters; ++i) formed = f->locals[i] != TR_NONE;\n', '')]),
    (INFERENCE, 'the second search takes first answers as well',
     [('  r->views.first = NULL;\n', '  r->views.again = 0;\n')]),
    (INFERENCE, 'the second search has no answer for the question itself until it has them all',
     [('  r->first_answer = one;\n', '  (void)one;\n')]),
    (STACK, 'on the stack the second search has every answer for the question itself',
     [('  s->questions[id - 1].wants_first |= q->first;\n', '')]),
    (INFERENCE, 'the second search ends with the first answer when another one is expected',
     [('bool one = !r->target && r->views.first(', 'bool one = r->views.first(')]),
    (INFERENCE, 'the assumptions of a question are not there in the second search',
     [('if (start_under(r, asked.judgment, input, found.report.root_scope, found.report.nroot_scope))',
       'if (start_under(r, asked.judgment, input, NULL, 0))')]),
    (INFERENCE, 'a question that the second search has not decided in time counts as one that met the end of the budget',
     [('  if (budget && r->before) return TR_NO_VERDICT;\n', '')]),
    (INFERENCE, 'a limit that the second search meets counts as the end of its units',
     [('if (budget && r->before) return', 'if (r->before) return')]),
    (INFERENCE, 'what only the first search has found is lost',
     [('if (second.report.verdict != TR_ADMITTED && first->report.nanswers) {', 'if (false) {')]),
    (INFERENCE, 'what only the second search has found is lost when it has not ended',
     [('    if (!tc_memory_short()) add_answers(first, &second);\n', '')]),
    (INFERENCE, 'an answer of both searches is told twice',
     [('    if (bsearch(&key, outputs, known, sizeof *outputs, number_order)) continue;\n', '')]),
    (INFERENCE, 'different instances with identical outputs are lost on the second search',
     [('  if (search->scopes.nasked) return search->scopes.asked[i];\n', '')]),
    (INFERENCE, 'the second search assigns a repeated substitution to its new answer',
     [('    if (from->nasked) from->asked[others] = key;\n', '')]),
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
     [('  free_stack_program(x->stack);\n  forget_owned(x);\n  *x = (TcInferenceIndex){',
       '  forget_owned(x);\n  *x = (TcInferenceIndex){.stack = x->stack, ')]),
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
    (JUDGMENTS, 'nobody is told that a limit has cut the list of derivations',
     [('        selection->cut = answered && query.derive', '        selection->cut = false && query.derive')]),
    (JUDGMENTS, 'a list of derivations is called cut although the search has come to its end',
     [('(unchecked == TR_BUDGET_EXHAUSTED || observed == TR_BUDGET_EXHAUSTED);\n        if (answered)',
       'true;\n        if (answered)')]),
    (REPLAY, 'a derivation has a verdict although the table lacks a term',
     [('if (lacks_terms(&r) || r.cut ', 'if (r.cut ')]),
    # what stays when a call of the stack drops its terms
    (DROPS, 'the question that was asked goes with the others',
     [('wanted = start->questions + i + 1 == e->answered || q[i].request;', 'wanted = q[i].request;')]),
    (DROPS, 'the question that was asked stays without its answers',
     [('keep_question(e, i, wanted, kept)', 'keep_question(e, i, q[i].request, kept)')]),
    (DROPS, 'a question that came from the queue goes', [(' || q[i].request;', ';')]),
    (DROPS, 'a question that is left to the queue goes', [('if ((left || wanted || in_sample) &&', 'if ((wanted || in_sample) &&')]),
    (DROPS, 'the term of an assumption goes', [('if (!keep_term(kept, last->input) || ', 'if (')]),
    (DROPS, 'the output of an assumption goes', [(' || !keep_term(kept, last->output)) return false;', ') return false;')]),
    (DROPS, 'what a context asks goes', [('if (asked != NOTHING_FORMED && !keep_term(kept, asked)) return false;', '(void)asked;')]),
    (DROPS, 'the contexts of other calls are not looked at again',
     [('i < r->context_asks->capacity; ++i) {', 'i < r->context_asks->capacity; ++i) {\n    if (r->context_asks->slots[i].key <= from) continue;')]),
    # numbers of questions and answers
    (DROPS, 'a question keeps its old number', [('cetta_mam_row_move(&r->known, (CettaMamRowKey){judgment, q.input, q.context}, before, now);',
                                                  'if (!now) cetta_mam_row_move(&r->known, (CettaMamRowKey){judgment, q.input, q.context}, before, now);')]),
    (DROPS, 'a question that is gone is still known', [('cetta_mam_row_move(&r->known, (CettaMamRowKey){judgment, q.input, q.context}, before, now);',
                                                         'if (now) cetta_mam_row_move(&r->known, (CettaMamRowKey){judgment, q.input, q.context}, before, now);')]),
    (DROPS, 'an answer that is gone is still known', [('  for (size_t i = older; i < answers; ++i)\n    tc_triple_replace(&r->outputs, s->answers[i].question | BY_STACK, s->answers[i].output, ANYTHING, (uint32_t)i + 1, 0);\n', '')]),
    (DROPS, 'an answer keeps the number of its question', [('    a.question = number & ~WITH_ANSWERS;\n', ''),
                                                             ('*q = &s->questions[a.question - 1];', '*q = &s->questions[(number & ~WITH_ANSWERS) - 1];')]),
    (DROPS, 'the answers of a question that is gone stay', [('    if (!(number & WITH_ANSWERS)) continue;\n', '')]),
    # what stays for the stack while a call goes on
    (DROPS, 'a question that is open loses its answers', [('!keep_for_stack(e, s->frames[i].question, kept) || ', '')]),
    (DROPS, 'the question whose answers are read goes', [(' || !keep_for_stack(e, s->frames[i].asked, kept)) return false;', ') return false;')]),
    (DROPS, 'the answers that a goal goes through go', [(' ||\n        !keep_for_stack(e, c->answer ? s->answers[c->answer - 1].question : 0, kept)) return false;', ') return false;')]),
    # That what a goal looks for in the store stays has no fault here, since no answer can show it: behind its first step the
    # search only asks whether that term has an operation, and in a session every atom is closed.
    (DROPS, 'what a goal has found goes', [('if (!keep_term(kept, c->pattern) || !keep_term(kept, c->value) ||', 'if (!keep_term(kept, c->pattern) ||')]),
    (DROPS, 'the values of an inference under way go', [('  for (size_t i = 0; i < s->nvalues; ++i) if (!keep_term(kept, s->values[i])) return false;\n', '')]),
    (DROPS, 'a frame has the old number of its question', [('    f->question = moved_question(e, f->question);\n', '')]),
    (DROPS, 'a frame has the old number of what it asks', [('    f->asked = moved_question(e, f->asked);\n', '')]),
    (DROPS, 'a goal has the old number of its answer', [('      c->answer = moved_answer(e, c->answer);\n', '')]),
    (DROPS, 'a goal has the old number of its next answer', [('      c->next = moved_answer(e, c->next);\n', '')]),
    (DROPS, 'an inference under way is not read again', [('    if (f->rule) read_for_stack(r, f->rule - 1);\n', '')]),
    (DROPS, 'a goal has the old scheme', [('      c->scheme = goal_schemes(r, f->rule - 1, c->goal).output;\n', '')]),
    (DROPS, 'an open question forgets which answers it has',
     [('    if (!q->ended && !tc_triple_put(&r->outputs, a.question | BY_STACK, a.output, ANYTHING, (uint32_t)s->nanswers))\n      tc_out_of_memory();\n', '')]),
    (DROPS, 'the sample of a call that goes on is lost', [('q[i].given_back && q[i].work;', 'false;')]),
    (DROPS, 'the share of the stack begins again', [('  r->stack->begun += units;\n', '')]),
    (DROPS, 'the units that come back are for the try of an inference that is under way',
     [('  for (size_t i = 0; i < r->stack->nframes; ++i) if (r->stack->frames[i].limit) r->stack->frames[i].limit += units;\n', '')]),
    (DROPS, 'what a call has used before it dropped terms counts again', [('    s->call.spent = units_spent(r);\n', '')]),
    (STACK, 'a call does not drop terms before its end', [(' >= s->full) drop_inside(r);', ' >= SIZE_MAX) drop_inside(r);')]),
    (DROPS, 'a call drops terms each time that a question has ended', [('  if (more < SIZE_MAX - size) s->full = size + more;\n', '  s->full = size;\n')]),
    # when it may be
    (DROPS, 'a run whose steps are read drops terms', [('!room || r->keeps_steps || r->cut', '!room || r->cut')]),
    (DROPS, 'a run whose steps are read drops terms while a call is open', [('  if (!room || r->keeps_steps) return;\n', '  if (!room) return;\n')]),
    # units
    (DROPS, 'a dropped question has used its units',
     [('    share_contexts(r);\n    give_back(r, e.units);\n', '    share_contexts(r);\n')]),
    (DROPS, 'a call gives back all its units, also those of what it leaves to the queue',
     [('    share_contexts(r);\n    give_back(r, e.units);\n', '    share_contexts(r);\n    give_back(r, units_spent(r) - s->call.spent);\n')]),
    (DROPS, 'the units that come back are for the inference that has an allowance',
     [('    for (size_t i = 0; i < of->nlimits; ++i) of->limits[i].at += units;\n', '    if (of != r) for (size_t i = 0; i < of->nlimits; ++i) of->limits[i].at += units;\n')]),
    (DROPS, 'the units that come back are more turns for what is laid aside', [('    of->counted += units;\n', '')]),
    (DROPS, 'the units that come back while something is looked for that is absent are for the inference that has an allowance',
     [('  for (run *of = r; of; of = of->parent) {\n', '  for (run *of = r; of; of = NULL) {\n')]),
    (DROPS, 'the units that come back are not counted', [('  if (used > room->credit) return false;\n', '')]),
    (DROPS, 'what a call has used is not taken from the credit', [('uint64_t used = units_spent(r) - s->call.spent + ', 'uint64_t used = ')]),
    (FORMATION, 'to check again what a collection took away has a price', [('    notes->lost += notes->saves;\n', '')]),
    (FORMATION, 'the first question of an operation spends what the later ones need', [('    if (notes) notes->lost = notes->taken;\n', '    (void)notes;\n')]),
    (SESSIONS, 'an operation finds the credit of the one before',
     [('    session->inside = (TcTermRoom){', '    size_t credit = session->inside.credit;\n    session->inside = (TcTermRoom){'),
      ('    if (session->permanent && tc_terms_size(terms) >= session->room) {', '    if (credit) session->inside.credit = credit;\n    if (session->permanent && tc_terms_size(terms) >= session->room) {')]),
    # how much stays, and how much is done again
    (DROPS, 'what calls leave does not count for the room',
     [('  } else if (stays || !drop_terms(r, answered, made)) room->behind += made;\n',
       '  } else if (!stays) drop_terms(r, answered, made);\n')]),
    (DROPS, 'what calls leave counts as needed',
     [('if (size > room->behind && size - room->behind > room->needed) room->needed = size - room->behind;', 'if (size > room->needed) room->needed = size;')]),
    (DROPS, 'what earlier calls have left is needed by an open call', [('more = size > room->behind ? size - room->behind : 0;', 'more = size;')]),
    (DROPS, 'a call that has made little has a collection as well', [('small = room->bytes && made < size / SMALL_SHARE_OF_TABLE', 'small = false && size / SMALL_SHARE_OF_TABLE')]),
    (DROPS, 'the room stays as small as it was', [('while (room->again > (', 'while (false && room->again > (')]),
    (DROPS, 'the room grows with all that goes', [('while (room->again > (', 'while (room->dropped > (')]),
    (STACK, 'what is asked again does not count', [('  if (q->work) r->views.room->again += q->work;\n', '')]),
    (STACK, 'the terms that a question makes are no work', [(' + (size - s->size) / BYTES_OF_UNIT);', ');')]),
    (DROPS, 'a question of the sample has no answers', [('        q.ended = false;\n        q.given_back = true;\n', '')]),
    (DROPS, 'no question comes into the sample', [('  if (!room->bytes) return true;\n', '  return true;\n')]),
    (DROPS, 'a sample is only of the last questions that went', [('(room->dropped + e->work) / SHARES + 1', 'e->work / SHARES + 1')]),
    # who has to be told
    *((DROPS, f'an answer stays for the next questions, and {what}',
       [('  bool dropped = e.number && e.answer && tc_terms_collect_new(terms, &s->call.terms, keep_for_others, &given);\n',
         '    kept_answers kept = r->index->kept;\n    r->index->kept = (kept_answers){0};\n'
         '  bool dropped = e.number && e.answer && tc_terms_collect_new(terms, &s->call.terms, keep_for_others, &given);\n'
         f'    for (size_t i = 0; dropped && kept.places && i < KEPT_PLACES; ++i)\n      if (kept.places[i].{other} >= s->call.terms.nodes) kept.places[i] = (kept_answer){{0}};\n'
         '    r->index->kept = kept;\n')]) for what, other in (('the term of its question goes', 'output'), ('the term that it gives goes', 'input'))),
    (FRAME_VALUES, 'the contexts of a session stay, and the terms of their assumptions go before the next question',
     [('  let_go_of_contexts(x);\n}\n\n/* What is known of closed terms', '  forget_kept(x);\n}\n\n/* What is known of closed terms')]),
    (FRAME_VALUES, 'what is known of closed terms stays', [('  if (x->closed) tc_closed_clear(x->closed);\n', '')]),
    (FRAME_VALUES, 'the inferences keep the terms that were read for the stack', [('  free_stack_program(x->stack);\n  x->stack = NULL;\n', '')]),
    (FRAME_VALUES, 'the places of conclusions stay', [('  if (x->conclusions) tc_conclusions_forget(x->conclusions);\n', '')]),
    (STACK, 'a question that waits for one that is open is refused at once',
     [('bool leans = f->leans_on < own && !q->answered;', 'bool leans = false;')]),
    (STACK, 'what waited for a question that has an answer goes on waiting',
     [('    if (q->first) let_go(s, f->groups);\n    else {', '    if (!q->first) {')]),
    # That an absence does not take a question that waits for an open one as refused has no fault here, since no answer can show
    # it: an absence only asks a judgment that never comes to ask its own, and each open question does.
    (STACK, 'the doubt of one question in a circle is not told to the others that end with it',
     [('    q->doubt |= all.doubt;\n', '')]),
    (STACK, 'the doubt of a question in a circle is not told to one that asks it',
     [('      q->doubt |= all->doubt;\n', '')]),
    (STACK, 'a question that has asked an open one has all its answers when its inferences have ended',
     [('  if (leans && q->first) return STUCK;\n', '  leans = leans && !q->first;\n')]),
    (STACK, 'an open question that others have asked has another answer, and they do not get it',
     [('return f->needed ? STUCK : MISSES;', 'return MISSES;')]),
    (STACK, 'questions that wait together wait for the last open one of them',
     [('  if (on < all->on) all->on = on;\n', ''), ('    if (s->groups[i].on < all->on) all->on = s->groups[i].on;\n', '')]),
    (STACK, 'a first answer that depends on which question was open is kept for others',
     [('    q->passing |= q->partial && f->leans_on < own;\n', '')]),
    (STACK, 'a try waits for the questions that are open in the queue',
     [('return q->ended ? known : q->on_stack ? q->on_stack | BY_STACK : 0;', 'return known;')]),
    (INFERENCE, 'an inference that comes back to its question keeps it as long as something else goes on', [('    leave_near_knots(r);\n', '')]),
    (QUESTIONS, 'an inference that waits for others in a circle keeps its question as long as something else goes on',
     [('for (const frame *f = r->requests[r->near.items[i]].waiting; f && tasks;', 'for (const frame *f = NULL; f && tasks;')]),
    (QUESTIONS, 'a question with something laid aside waits in a circle as long as something else goes on',
     [('const request *asked = laid_aside(q, f->rule) ? NULL : not_ended(r, f);\n      if (asked && asked->round',
       'const request *asked = not_ended(r, f);\n      if (asked && asked->round')]),
    (QUESTIONS, 'the next inference begins while a question that the present one waits for goes on',
     [('if (q->tasks > *tasks || moves(q)) return false;', 'if (q->tasks > *tasks || (q->first && moves(q))) return false;')]),
    (DROPS, 'a question that is open is not found again when terms have gone', [('if (q.first) q.first = q.last = 0;', 'q.first = q.last = 0;')]),
    (STACK, 'a try has no share where much was given back before it', [('return !r->stack->until && r->stack->lost', 'return r->stack->lost')]),
    (DROPS, 'a question that is open in the queue is taken for another one in a try',
     [('      if (q.request && r->requests[q.request - 1].on_stack == from + i + 1) r->requests[q.request - 1].on_stack = (uint32_t)s->nquestions + 1;\n', '')]),
    (DROPS, 'the units that come back prolong a try', [('  if (r->stack->until) r->stack->until += units;\n', '')]),
    (DROPS, 'another question ends in place of one that leans', [('      if (q.leaning) s->leaning[q.place] = (uint32_t)s->nquestions + 1;\n', '')]),
    (TURNS, 'what is laid aside has no try in the plain order', [('  if (id == SIZE_MAX) {', '  id = SIZE_MAX;\n  if (id == SIZE_MAX) {')]),
    (TURNS, 'each try has as many units as the first one', [('longer ? 2 * units : NO_TRY', 'longer ? units : NO_TRY')]),
    (TURNS, 'the tries take as many units as they can use',
     [('possible ? UNITS_OF_OTHERS * (r->tried + units) : SIZE_MAX', 'possible ? 0 : SIZE_MAX')]),
    (STACK, 'an inference is not read again before its steps are written', [('  read_for_stack(r, by - 1); /* again, if a collection has taken it back */\n', '')]),
    (NAMES, 'the names of dropped terms stay', [('    if (sets[i] && !stays(terms, (TcTerm)(first + i))) sets[i] = 0;\n', '    (void)terms, (void)first;\n')]),
    (NAMES, 'the ranks of dropped terms stay', [('  keep_notes(n->terms, &n->ranked);\n', '')]),
    (NAMES, 'the places of dropped terms stay', [('  keep_notes(n->terms, &n->placed);\n', '')]),
    (NAMES, 'a note leads to a term that is gone', [(' && stays(terms, of.value))\n', ')\n')]),
    (FORMATION, 'a dropped term is still formed', [('    forget_rows(notes);\n    free_pairs(&notes->binders);', '    free_pairs(&notes->binders);')]),
    (FORMATION, 'the computed form of a dropped sort stays', [('    free(notes->computed.slots);\n    notes->computed = (TcTermMemo){0};\n', '')]),
    # the collection among new terms
    (POOL, 'an entry behind a free slot is not found any more', [('        gap = true;\n', '        gap = false;\n')]),
    (POOL, 'a term has two entries, since its first part had lost its first parent',
     [('                if (parent == (TcTerm)i || parent >= extent || !marked(&r, parent)) {\n'
       '                    TcTerm next_p = (raw & TC_PARENT_HAS_SLOT)\n'
       '                        ? ((TcTerm)i | TC_PARENT_HAS_SLOT)\n'
       '                        : ((t->extra_indexed || t->digits) ? (TcTerm)i : 0u);\n',
       '                if (parent == (TcTerm)i || parent >= extent || !marked(&r, parent)) {\n'
       '                    TcTerm next_p = 0u;\n'),
      ('                if (parent == id || parent >= extent || !marked(&r, parent)) {\n'
       '                    TcTerm next_p = (raw & TC_PARENT_HAS_SLOT)\n'
       '                        ? (id | TC_PARENT_HAS_SLOT)\n'
       '                        : ((t->extra_indexed || t->digits) ? id : 0u);\n',
       '                if (parent == id || parent >= extent || !marked(&r, parent)) {\n'
       '                    TcTerm next_p = 0u;\n'),
      ('                    if (parent == a || parent >= extent || !marked(&r, parent)) {\n'
       '                        TcTerm next_p = (raw & TC_PARENT_HAS_SLOT)\n'
       '                            ? (a | TC_PARENT_HAS_SLOT)\n'
       '                            : ((t->extra_indexed || t->digits) ? a : 0u);\n',
       '                    if (parent == a || parent >= extent || !marked(&r, parent)) {\n'
       '                        TcTerm next_p = 0u;\n'),
      ('                    if (parent == (TcTerm)i || parent >= extent || !marked(&r, parent)) {\n'
       '                        TcTerm next_p = (raw & TC_PARENT_HAS_SLOT)\n'
       '                            ? ((TcTerm)i | TC_PARENT_HAS_SLOT)\n'
       '                            : ((t->extra_indexed || t->digits) ? (TcTerm)i : 0u);\n',
       '                    if (parent == (TcTerm)i || parent >= extent || !marked(&r, parent)) {\n'
       '                        TcTerm next_p = 0u;\n'),
      ('                    /* ParentIndex.Siblings.sweep: keep tombstone when TC_PARENT_HAS_SLOT is set\n'
       '                     * (or when extra/digit keys may shadow), otherwise vacate cleanly to 0. */\n'
       '                    TcTerm next_p = (raw & TC_PARENT_HAS_SLOT)\n'
       '                        ? ((TcTerm)i | TC_PARENT_HAS_SLOT)\n'
       '                        : ((t->extra_indexed || t->digits) ? (TcTerm)i : 0u);\n',
       '                    TcTerm next_p = 0u;\n'),
      ('    TcTerm next = (raw & TC_PARENT_HAS_SLOT) ? (anchor | TC_PARENT_HAS_SLOT)\n'
       '                    : ((t->extra_indexed || t->digits) ? anchor : 0u);\n',
       '    TcTerm next = 0u;\n')]),
    (POOL, 'a surviving anchor in the unlogged suffix still points at a reclaimed parent',
     [('size_t i = first ? first : 1; i < extent; ++i)',
       'size_t i = first ? extent : 1; i < extent; ++i)')]),
    (POOL, 'the last term before a question counts as new', [('node->start >= mark->items :', 'node->start + 1 >= mark->items :')]),
    (POOL, 'the first term of a question counts as old', [('node->start >= mark->items :', 'node->start > mark->items :')]),
    (POOL, 'free numbers are not given in their order', [('for (size_t i = extent; i-- > first;) {', 'for (size_t i = first; i < extent; ++i) {')]),
    (POOL, 'nobody hears of a collection inside a question',
     [('    for (TcTermReader *reader = t->readers; reader; reader = reader->next) reader->collected(reader);\ndone:\n    free(r.reused_map.slots);', 'done:\n    free(r.reused_map.slots);')]),
    (POOL, 'a mark is good after a collection of all terms', [('!enumerate || t->collections != mark->collections || mark->nodes > t->nodes ||', '!enumerate || mark->nodes > t->nodes ||')]),
    (POOL, 'a mark is good for one collection', [('mark->collections = ++t->collections;', '++t->collections;')]),
    (DIGITS, 'the size of a table does not count the digits of numbers', [('return t->digits ? digits_in(t)->bytes : 0;', 'return 0 * (size_t)!t->digits;')]),
    (DIGITS, 'the size of a table counts digits that are gone', [('    d->bytes -= run_bytes(n->digits.run);\n', '')]),
    (DIGITS, 'a number that is gone still has its size', [('            d->bytes -= sizeof *n;\n', '')]),
    (DIGITS, 'digits count again for each number that has them', [('    run->counted = digits_in(t)->counts;\n', '')]),
    (POOL, 'a count that has failed goes on in the next one', [('    tc_digits_begin_count(t);\n', '')]),
    (POOL, 'the digits of older numbers do not count', [('    count_digits(&r, t, mark->nodes);\n', '    count_digits(&r, t, 0);\n')]),
    (POOL, 'the numbers of dropped digits stay', [('    if (t->digits) tc_digits_collected(t);\n    if (t->measure) t->copied_bytes += (ni * sizeof *items + nb) * 2;', '')]),
    (TEXTS, 'a text goes on behind a part that has found no room',
     [("""        if (!grown) {
            free(*s->text);
            *s->length = 0;
        }
        *s->text = grown;
""", '        if (!grown) return (ssize_t)length;\n        *s->text = grown;\n')]),
    (TEXTS, 'nobody is told that a text has found no room',
     [('    if (!*s->text) return 0;\n', '    if (!*s->text) return (ssize_t)length;\n'),
      ('    int status = *s->text ? 0 : EOF;\n', '    int status = 0;\n')]),
    (INFERENCE, 'what stays open with kept answers is not asked without them',
     [('return r->relies && !r->by_itself && ', 'return false && ')]),
    (INFERENCE, 'a search that comes to the end of its units with kept answers is not done without them',
     [('(found == TR_NO_VERDICT || found == TR_BUDGET_EXHAUSTED) &&', 'found == TR_NO_VERDICT &&')]),
    (INFERENCE, 'a search without kept answers has only the units that the one with them has left',
     [('*r = same_question(r, r->units);', '*r = same_question(r, r->work);')]),
    (INFERENCE, 'a search without kept answers reuses the candidate terms of the discarded search',
     [('    if (r->arguments.restart) r->arguments.restart(r->candidate_data);\n', '')]),
    (INFERENCE, 'the assumptions of a question are not there in a search without kept answers',
     [('bool begun = start_under(r, asked.judgment, input, found.report.root_scope, found.report.nroot_scope);',
       'bool begun = start_under(r, asked.judgment, input, NULL, 0);')]),
    (KEPT, 'a search that has to do without kept answers takes them',
     [('if (r->by_itself || ', 'if (')]),
    (INFERENCE, 'a search that has to do without kept answers takes them where it looks for an absence',
     [('.by_itself = r->by_itself, ', '')]),
    (INFERENCE, 'that an absence was looked for with kept answers is not noted',
     [('  parent->relies |= probe->relies;\n', '')]),
    (KEPT, 'an inference comes that can answer a question that was asked, and the answer of before stays',
     [('                         was_asked(x, terms, rule->judgment, rule->input))) forget_kept(x);', '                         false)) forget_kept(x);')]),
    (KEPT, 'an inference with an unknown answers only questions with the same input as far as kept answers go',
     [('(!tc_conclusions_value(terms, input) ||\n', '(false ||\n')]),
    (KEPT, 'a line in which something is left to compute answers only a question that is written in the same way',
     [('(!tc_conclusions_value(terms, input) ||\n',
       '((!tc_conclusions_value(terms, input) && !(terms->node[input].binder_flags & TC_INFO_HAS_APPLICATION)) ||\n')]),
    (KEPT, 'what was looked for is noted as the text of the inference has it, computed or not',
     [('  return tr_term_is_rigid(ctx, part) && ', '  return ')]),
    (KEPT, 'the first inference for a judgment comes, and what was found without it stays',
     [('(!of.concluded || ', '(')]),
    (KEPT, 'the first line for a judgment that is computed comes, and what was computed stays',
     [('(x->kept.computed && !of.given) ||', '')]),
    (KEPT, 'an atom comes that was looked for, and the answer of before stays',
     [('same = !was_sought(x, tr_state_ctx(s), atom);', 'same = true;')]),
    (KEPT, 'what was looked for with an unknown as its first argument is noted with this unknown',
     [(' || tc_memo_get(&k->sought, sought_key(ctx, atom, false));', ';')]),
    (KEPT, 'what was looked for with a closed first argument is not found',
     [('  return k->everything || !key || tc_memo_get(&k->sought, key) || tc', '  return k->everything || !key || tc')]),
    (KEPT, 'that every atom was looked for is not noted',
     [('  else x->kept.everything = true;\n', '')]),
    (KEPT, 'that an atom without arguments was looked for is not noted',
     [('  if (key) remember(&x->kept.sought, key, 1);\n', '  if (key >> 32) remember(&x->kept.sought, key, 1);\n  else if (key) return;\n')]),
    (KEPT, 'an atom with an unknown is something that nobody has looked for',
     [('  return k->everything || !key || tc', '  return k->everything || tc')]),
    (KEPT, 'an atom goes that is not the last one, and answers stay',
     [('  if (!same || k->atoms != tr_present_count(s)) forget_kept(x);', '  if (!same) forget_kept(x);')]),
    (KEPT, 'another atom has the number of the last one, and answers stay',
     [('(tr_present(s, k->last, &atom) && atom == k->last_atom)', 'tr_present(s, k->last, &atom)')]),
    (KEPT, 'the last atom goes, and answers stay',
     [('(!k->last || (tr_present(s, k->last, &atom) && atom == k->last_atom))', 'true')]),
    (STACK, 'what rests on an answer of the queue is kept',
     [('    q->passing |= asked->passing;\n', '')]),
    (STACK, 'what is in doubt is kept as refused',
     [('(q->answered ? q->partial && !r->views.first : q->doubt)', '(q->answered ? q->partial && !r->views.first : false)')]),
    (STACK, 'a first answer is kept for questions that want all',
     [('(q->answered ? q->partial && !r->views.first : q->doubt)', '(q->answered ? false : q->doubt)')]),
    (STACK, 'a kept first answer does not tell that others are hidden',
     [('.answered = q->answered, .partial = q->partial});', '.answered = q->answered});')]),
    (KEPT, 'a question that wants all answers takes the first one that was kept',
     [(' | (r->views.first != NULL) << 1', '')]),
    (STACK, 'one of two answers is kept as the only one',
     [('q->first != q->last || ', '')]),
    (KEPT, 'a question that is for the inferences takes what was computed',
     [('(uint8_t)(by_inferences | (r', '(uint8_t)((r')]),
    (SESSIONS, 'a constructor comes, and answers stay',
     [('        ++session->sites.edition;', '        ;')]),
    (JUDGMENTS, 'answers are kept beside a free atom',
     [('views.index && !in_order && !tc_free_atoms_met(sites->formation.terms)', 'views.index && !in_order')]),
    (STACK, 'what rests on an absence is kept',
     [(' || r->index->of[q->judgment].whole ||', ' ||')]),
    (DEPENDENCIES, 'the contexts of the questions are gone, and their answers stay',
     [('static void let_go_of_contexts(TcInferenceIndex *x) {\n  forget_kept(x);\n', 'static void let_go_of_contexts(TcInferenceIndex *x) {\n')]),
    (DEPENDENCIES, 'an inference comes that asks for more, and the context that a question had stays',
     [('  if (x->nchanged) forget_owned(x);\n', '')]),
    (DEPENDENCIES, 'the table of contexts is gone, and the contexts that questions had stay',
     [('  x->contexts = NULL;\n  forget_owned(x);\n', '  x->contexts = NULL;\n')]),
    (DEPENDENCIES, 'the table of contexts is gone, and which assumptions a question can come to stays',
     [('  for (size_t i = 0; i < x->judgments; ++i) x->of[i].used = x->of[i].among = 0;\n', '')]),
    (DEPENDENCIES, 'an inference comes that asks for more, and which assumptions a question can come to stays',
     [('  if (of->calls != before.calls) of->used = of->among = 0;\n', '')]),
    (DEPENDENCIES, 'something new is assumed, and which assumptions a question can come to stays',
     [('  if (of->among != t->judgments) {', '  if (!of->among) {')]),
    (DEPENDENCIES, 'a question that is not compared as it is written has the context of one that is',
     [(' | (uint32_t)r->whole << 1;', ';')]),
    (KEPT, 'a question whose steps are asked for takes a kept answer',
     [(' || r->keeps_steps || ', ' || ')]),
    (KEPT, 'the kept answer of another judgment is taken',
     [('a->input == input && a->judgment == judgment && ', 'a->input == input && '),
      (' ^ judgment << 4 ^ how)', ' ^ how)')]),
    (KEPT, 'a kept answer is taken under other assumptions',
     [(' && a->context == context && ', ' && '),
      (' ^ context * UINT32_C(0xc2b2ae3d);', ';')]),
    (KEPT, 'a kept answer is taken where the views say something else',
     [('  if (x->kept.edition != r->views.edition) forget_kept(x);\n', '')]),
    (DEPENDENCIES, 'inferences go, and answers stay',
     [('static void forget_inferences(TcInferenceIndex *x) {\n  forget_kept(x);\n', 'static void forget_inferences(TcInferenceIndex *x) {\n')]),
    (STACK, 'searches over different stores take answers from each other',
     [('{ return r->stack->kept && r->stack->kept == r->index->kept.changes; }', '{ return r->stack->kept; }')]),
    (KEPT, 'a state that borrows its atoms is taken for the one of before',
     [(' || !tr_state_capture(r->snapshot).lifetime || ', ' || ')]),
    (KEPT, 'a question that does not ask what is formed takes the answer of one that does',
     [(' | (r->views.asks != NULL) << 2', '')]),
    (KEPT, 'a kept answer is taken by a context of a table that is gone',
     [(' || r->contexts != x->contexts) return 0;', ') return 0;')]),
    (KEPT, 'the atoms of one store are taken for those of another',
     [('bool same = now.lifetime == before.lifetime && (', 'bool same = ('),
      ('if (now.lifetime == before.lifetime && now.revision', 'if (now.revision')]),
    (INFERENCE, 'a refused question in a circle is not told',
     [(' : !all_done || q->round == WANTED(r)) continue;', ' : true) continue;')]),
    (INFERENCE, 'a question that can still get an answer is told as a refused one',
     [('  if (all_done) mark_unsettled(r);\n', '')]),
    (QUESTIONS, 'a question in a circle is told as a refused one, and an inference for it stayed undecided',
     [('if (!q->ended && (!q->open || q->next_rule || q->doubt)) mark(', 'if (!q->ended && (!q->open || q->next_rule)) mark(')]),
    (INFERENCE, 'a question is told as a refused one, and an inference for it stayed undecided',
     [('    if (q->ended ? q->partial || q->doubt : ', '    if (q->ended ? q->partial : '),
      (' || q->first || q->partial || q->doubt) continue;\n    const tc_context *context = context_on_stack(r, q);',
       ' || q->first || q->partial) continue;\n    const tc_context *context = context_on_stack(r, q);')]),
    (INFERENCE, 'a refused question is told as often as it was asked',
     [('  if (tc_triple_get(&all->known, judgment, input, number)) return;\n', '')]),
    (INFERENCE, 'a refused question is told without its assumptions',
     [('add_refused(r, q->judgment, q->input, q->context->number, q->ctx, q->nctx);', 'add_refused(r, q->judgment, q->input, q->context->number, NULL, 0);'),
      ('context->number, context->entries, context->count);', 'context->number, NULL, 0);')]),
    (STACK, 'a question that was left leaves that it has no answer',
     [('static void leave_questions(run *r) {', 'static void leave_questions(run *r) {\n  for (size_t i = 0; i < r->stack->nquestions; ++i) if (!r->stack->questions[i].ended) leave_answer(r, &r->stack->questions[i]);')]),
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
        """Build the unit with the changed include at its original relative position."""
        unit, directory = UNIT.get(source, source), place / 'changed'
        directory.mkdir()
        original = Path(source)
        # Some translation units include other C files. Preserve all local
        # source includes, without linking the objects of every build.
        for file in Path(unit).parent.iterdir():
            if file.suffix in ('.h', '.c', '.inc') and file != original and file.is_file():
                (directory / file.name).symlink_to(file.resolve())
        (directory / os.path.relpath(original, Path(unit).parent)).write_text(text)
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
            for run in script or [name]:
                if bad: break
                file, *options = run.split()
                command = [sys.executable, '-B', HERE / file, test, *options] if script else [test]
                try: wrong = subprocess.run(command, capture_output=True, timeout=600).returncode and file
                except subprocess.TimeoutExpired: wrong = f'{file} does not end'
                if wrong: bad.append(wrong)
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
        """Keep each mutant and its includes only while its checks run."""
        with TemporaryDirectory(dir=work, prefix=f'fault-{number}-') as scratch:
            place = Path(scratch)
            return failing(place, *compile_changed(*texts[number], place))

    unnoticed = 0
    workers = fixture_jobs(max(1, min(8, (os.cpu_count() or 1) // 2)))
    with ThreadPoolExecutor(workers) as faults:
        for (_, name, _), bad in zip(FAULTS, faults.map(failing_with, range(len(FAULTS)))):
            print(f'{"noticed" if bad else "NOT NOTICED"}: {name} ({", ".join(bad)})', flush=True)
            unnoticed += not bad
    if unnoticed: sys.exit(f'FAIL: {unnoticed} planted faults are not noticed')
    print(f'PASS: {len(FAULTS)} planted faults in what the checker leaves out are noticed')


if __name__ == '__main__': main()
