#!/usr/bin/env python3
"""Memory and time of long Prolog computations below everything that waits.

usage: memory.py CETTA [--answers-only] [CASE...]

Each case of memory.pl, in both profiles, of memory_swi.pl and of
memory_changes.pl runs at N
turns and at eight times as many, and must succeed. Where the live data is
bounded, the peak memory of the longer run may exceed that of the shorter
one by 1 MiB. Where the data grows with N, the peak must grow too, or the
test measures nothing, but eight times the data must take less than 8^1.25
times the memory: a peak lies between one and a few times the live data,
depending on where in its cycle the collector is, so the ratio of two peaks
is not exactly eight. Eight times the turns must take less than 8^1.5 times
the CPU time, the bound of growth.pl. Peaks and times vary with the
allocator and the load of the machine, so a case outside its bounds runs
three times and the least counts. Under a sanitizer, which keeps freed
memory, only the answers are checked."""
import os
import resource
import signal
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PEAK = os.path.join(HERE, '..', 'support', 'peak_rss.py')
FACTOR, SLACK_KIB = 8, 1024
# The GNU C library then overwrites what is freed, so a pointer left behind shows.
ENVIRONMENT = dict(os.environ, MALLOC_PERTURB_='90')

BOUNDED = '''
shared_by_many two_deep state_in_catch
tail waiting in_catch in_three_catches bound_in_catch thrown_term result_thrown result_undone
thrown_outward in_findall in_each_proof in_bagof between_groups between_open_groups in_setof
in_negation in_condition in_disjunction in_once below_one below_many below_clause below_sub_atom
below_atom_concat below_current_op below_retract below_fact two_values two_nested own_parts
shared_part unread unread_in_catch unread_in_findall unread_slot unread_failure unread_below shared_walk renamed_newer
renamed_older ordered older_name older_name_below older_name_in_branch older_name_twice
older_name_elsewhere ordered_again ordered_head joined_head compared compared_apart cyclic
cyclic_two_values cyclic_open cyclic_open_below cyclic_ring cyclic_ring_below cyclic_thrown
cycles open_goal open_variable open_later open_in_catch open_cut open_cut_bound throws
collections updates updates_below updates_below_two updates_below_call updates_in_catch
updates_failing updates_large changing'''.split()
GROWING = '''
recursion recursion_in_catch recursion_below output alternatives handlers open_collections
updates_below_many compared_in_loop compared_at_facts printed_in_loop compared_on_retry
compared_on_throw'''.split()
SWI = '''
bound_catcher_two
bound_catcher bound_catcher_outward between_in_findall printed_name in_forall unread_in_forall
in_soft_condition below_soft_condition below_sub_string in_ignore in_table below_table
below_dropped_table in_nested_tables below_recursive_table table_in_catch globals globals_below
globals_failing assigned assigned_below assigned_in_catch waits_forgotten waits_below
waits_in_stream waits_woken waits_in_failure different attribute_replaced
attribute_replaced_below attributed_parts undo_each snapshots tries mailbox_turns mailbox_cycles query_cycles query_messages'''.split()
CHANGES = '''
changed changed_for_good changed_and_failed changed_and_undone changed_once changed_below
changed_below_two changed_in_catch new_terms older_refers older_refers_below array array_below
queue linked linked_anew linked_and_failed waits_and_changes waits_below_changes'''.split()
SWI_GROWING = '''
waiting_for_loop waiting_for_failures waiting_for_tests waiting_for_answers waiting_in_catch
waiting_below waiting_handlers sources keyed_reads undo_batch allowances nested_snapshots
nested_returns separate_returns scoped_returns
attribute_table indexed_items wide_goals wide_frame selective_mail'''.split()


def cpu():
    used = resource.getrusage(resource.RUSAGE_CHILDREN)
    return used.ru_utime + used.ru_stime


def run(binary, profile, source, case, turns):
    """Peak memory in KiB and CPU seconds of one run, or the reason it failed."""
    before = cpu()
    name = f'{case}({turns}) in {profile}'
    work = subprocess.Popen(
        [sys.executable, PEAK, binary, '--lang', 'prolog', '--profile', profile,
         '--query', f'{case}({turns}),write(ok),nl,halt.', os.path.join(HERE, source)],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True,
        env=ENVIRONMENT)
    try:
        output, errors = work.communicate(timeout=300)
    except subprocess.TimeoutExpired:
        os.killpg(work.pid, signal.SIGKILL)
        work.communicate()
        return f'{name}: over 300 s'
    lines = output.split()
    if work.returncode or lines[:1] != ['ok'] or lines[1:2] != ['peak-rss-kib']:
        return f'{name}: rc {work.returncode}\n{output[-1000:]}{errors[-1000:]}'
    return int(lines[2]), cpu() - before


def main():
    binary, *names = sys.argv[1:]
    answers_only = '--answers-only' in names
    names = [n for n in names if n != '--answers-only']
    programs = [(p, source, c, 5000 if grows else 20000, grows)
                for p, source, cases, grows in (
                    ('iso', 'memory.pl', BOUNDED, False), ('iso', 'memory.pl', GROWING, True),
                    ('swi', 'memory.pl', BOUNDED, False), ('swi', 'memory.pl', GROWING, True),
                    ('swi', 'memory_swi.pl', SWI, False),
                    ('swi', 'memory_changes.pl', CHANGES, False),
                    ('swi', 'memory_swi.pl', SWI_GROWING, True)) for c in cases]
    unknown = set(names) - {program[2] for program in programs}
    if unknown:
        sys.exit('no such case: ' + ' '.join(sorted(unknown)))
    failures = checked = 0
    for profile, source, case, turns, grows in programs:
        if names and case not in names:
            continue
        checked += 1
        least = None
        for _ in range(1 if answers_only else 3):
            pair = [run(binary, profile, source, case, n)
                    for n in ((turns,) if answers_only else (turns, FACTOR * turns))]
            wrong = next((r for r in pair if isinstance(r, str)), None)
            if wrong or answers_only:
                break
            seen = [peak for peak, _ in pair] + [time for _, time in pair]
            least = seen if least is None else [min(a, b) for a, b in zip(least, seen)]
            small, large, short, long = least
            wrong = None
            name = f'{case} in {profile}'
            if not grows and large > small + SLACK_KIB:
                wrong = f'{name}: peak {small} KiB at {turns} turns, {large} KiB at {FACTOR * turns}'
            elif grows and not small + SLACK_KIB < large < FACTOR ** 1.25 * small:
                wrong = f'{name}: peak {small} KiB for {turns} items, {large} KiB for {FACTOR * turns}'
            elif long >= FACTOR ** 1.5 * short:
                wrong = f'{name}: {short:.2f} s for {turns} turns, {long:.2f} s for {FACTOR * turns}'
            if not wrong:
                break
        if wrong:
            failures += 1
            print(f'FAIL: {wrong}', flush=True)
    if failures:
        return 1
    print(f'PASS: {checked} long computations, ' +
          ('answers only' if answers_only else 'memory in proportion to their live data'))
    return 0


if __name__ == '__main__':
    sys.exit(main())
