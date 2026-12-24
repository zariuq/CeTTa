"""Plant one fault at a time where the judgment checker leaves something out. The tests have to notice each.

Inferences and assumptions that cannot answer a question are left out. So is everything behind the first answer where one is
enough, and a question that ends without an answer is refused only if no doubt is left. A fault there makes the checker
refuse what has a proof, or accept an absence that is not one, and only for some forms of a question.

    check_planted_faults.py WORK COMMAND ..

COMMAND compiles and links tests/tcalc/tcalc_main.c with the sources of the checker, without -o. WORK is a directory for the
objects and the changed sources."""
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
INFERENCE, INDEX, STORE = (f'native/tcalc/tcalc_{name}.c' for name in ('inference', 'conclusions', 'store'))
CONTEXTS, DEPENDENCIES, QUESTIONS, TURNS, JUDGMENTS = (
    f'native/tcalc/tcalc_{name}.inc' for name in ('contexts', 'dependencies', 'questions', 'turns', 'judgments'))
FORMATION = 'native/tcalc/tcalc_formation.c'
FIXTURES = ('inferences_by_operation', 'inferences_by_collection', 'inferences_beside', 'inferences_beside_a_name',
            'names_of_a_context',
            'absence_beside_names', 'conclusions_with_computed_parts', 'names_below_binders', 'names_of_their_own',
            'what_a_question_depends_on', 'values_out_of_the_context', 'judgments_that_ask_each_other',
            'doubt_of_earlier_questions', 'doubt_behind_a_rule', 'first_answers_that_left_others', 'all_proofs',
            'absence_with_an_output', 'absence_read_back', 'absence_read_back_open', 'absence_read_back_endless', 'allowances')
UNIT = {STORE: 'native/tcalc/tcalc_core.export.c', CONTEXTS: INFERENCE, DEPENDENCIES: INFERENCE, QUESTIONS: INFERENCE, TURNS: INFERENCE,
        JUDGMENTS: 'native/tcalc/tcalc_syntax.c'}     # the source that includes the changed one
FIRST_ANSWER = '(q->next_rule || q->tasks > 1 || proof.produced || q->doubt || r->undecided || r->chosen)'
WHOLE_CONTEXT = '!compares_as_written(s) || tr_state_rational(s)'

# file, what is wrong with the changed source, the replacements: each has to occur exactly once
FAULTS = [
    (INFERENCE, 'the elements of a collection are compared in their order',
     [('free_comparison(r->snapshot) && !regroups(r)', 'free_comparison(r->snapshot)')]),
    (INDEX, 'an inference whose conclusion is an unknown is left out',
     [('  find_group(s, PART, root, TR_NONE);\n', '')]),
    (INFERENCE, 'an application of an unknown function is taken for an operation',
     [("return *tr_symbol_name(ctx, symbol) == '@';", '(void)ctx; (void)symbol; return false;')]),
    (INFERENCE, 'every inference is tried',
     [('tr_term input = only_compares(r) ? q->input : TR_NONE;', 'tr_term input = TR_NONE;')]),
    (STORE, 'the sorts of fields are lost when their table grows',
     [('for (size_t i = 0; i < p->ports; ++i) {\n        size_t place = tc_head_place(p->port[i].head, slots);',
       'for (size_t i = 1; i < p->ports; ++i) {\n        size_t place = tc_head_place(p->port[i].head, slots);')]),
    (STORE, 'operations are lost when their table grows',
     [('for (size_t i = 0; i < p->constructors; ++i) {\n        size_t place = tc_head_place(p->constructor[i].head, slots);',
       'for (size_t i = 1; i < p->constructors; ++i) {\n        size_t place = tc_head_place(p->constructor[i].head, slots);')]),
    (INDEX, 'a question about a name leaves out the inferences whose conclusion is an unknown',
     [('  find_group(s, PART, root, TR_NONE);\n',
       '  bool named = tr_term_arity(ctx, input) && tr_term_kind(ctx, tr_term_arg(ctx, input, 0)) == TR_NAME;\n'
       '  if (!named) find_group(s, PART, root, TR_NONE);\n')]),
    (INFERENCE, 'a name is not told apart from the value of an operation',
     [('return form == TR_STRING || form == TR_NAME || form == TR_CODE || form == TR_BIGNAT;',
       'return form == TR_STRING || form == TR_CODE || form == TR_BIGNAT;')]),
    (INDEX, 'inferences are not looked for by an operation around unknowns',
     [('if (application) find_group(s, OPERATION, at.place, tr_term_symbol(ctx, at.term));', '')]),
    (INDEX, 'a question gets the inferences of the one before it', [(' && s->input == input', '')]),
    (INDEX, 'a part that is still to be computed is taken for its value',
     [('return tr_term_is_rigid(ctx, t) && tr_term_closed_scope(ctx, t, &names);',
       'return tr_term_closed_scope(ctx, t, &names);')]),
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
     [(f'  of.whole |= {WHOLE_CONTEXT} || (of.chooses && (enumerating(r) || r->candidates.values));',
       f'  of.whole |= {WHOLE_CONTEXT};')]),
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
    # all derivations, and all proofs up to a height
    (INFERENCE, 'one derivation is taken for all', [('    if (r->candidates.derivations) return false;\n', '')]),
    (JUDGMENTS, 'one proof is taken for all', [('        views.nothing = TR_NONE;\n', '')]),
    (JUDGMENTS, 'the proofs of the first answer are taken for all', [('        views.first = NULL;\n', '')]),
    (INFERENCE, 'proofs above the height are taken to be none',
     [('  if (!changed && r->boundary) r->requests[r->root].doubt = true;\n', '')]),
    # absences that are asked, and those of a derivation that is read
    (FORMATION, 'what is asked to be absent is not formed behind an unknown output',
     [('(!omitted || tc_ground(terms, domain))', '!omitted')]),
    (INFERENCE, 'a derivation is wrong where an absence stays open', [('  r->undecided |= doubt;\n', '')]),
    (INFERENCE, 'a derivation is wrong where an absence is not decided within the budget',
     [('  r->cut |= !found && probe.cut;\n', '')]),
    (FORMATION, 'a name gets the sort of its place also where this sort mentions a bound name',
     [('status = tc_indices_within(terms, known, 0) ?\n'
       '                        record_open_name(terms, infer, frame->value, known) : TC_DECIDED_DECLINED;',
       'status = record_open_name(terms, infer, frame->value, known);')]),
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

    def compile_changed(source, text):
        """the unit of a source, with another text for that source and all its neighbours as they are"""
        directory = work / 'changed'
        directory.mkdir(exist_ok=True)
        for file in directory.iterdir(): file.unlink()
        for file in Path(source).parent.iterdir():
            if file.is_file() and file.name != Path(source).name: (directory / file.name).symlink_to(file.resolve())
        (directory / Path(source).name).write_text(text)
        unit = UNIT.get(source, source)
        return unit, compile_one(directory / Path(unit).name, work / 'changed.o', '-O0')     # it runs small programs only

    objects = {s: compile_one(s, work / (Path(s).stem + '.o')) for s in library}
    runner = compile_one(main_file, work / 'runner.o')

    def failing(changed=None, replaced=None):
        """the fixtures that fail when the object of one source is replaced"""
        linkable = [replaced if s == changed else o for s, o in objects.items()]
        subprocess.run([*flags, runner, *linkable, *linked, '-o', work / 'runner'], check=True)
        bad = []
        for fixture in FIXTURES:
            run = subprocess.run([work / 'runner', HERE / f'{fixture}.tcalc'], capture_output=True)
            if run.stdout + run.stderr != (HERE / f'{fixture}.expected').read_bytes(): bad.append(fixture)
        return bad

    if bad := failing(): sys.exit(f'FAIL: without a fault {bad} fail')
    unnoticed = 0
    for source, name, changes in FAULTS:
        text = Path(source).read_text()
        for old, new in changes:
            if text.count(old) != 1: sys.exit(f'FAIL: {source}: {text.count(old)} places for the fault "{name}": {old}')
            text = text.replace(old, new)
        bad = failing(*compile_changed(source, text))
        print(f'{"noticed" if bad else "NOT NOTICED"}: {name} ({", ".join(bad)})', flush=True)
        unnoticed += not bad
    if unnoticed: sys.exit(f'FAIL: {unnoticed} planted faults are not noticed')
    print(f'PASS: {len(FAULTS)} planted faults in what the checker leaves out are noticed')


if __name__ == '__main__': main()
