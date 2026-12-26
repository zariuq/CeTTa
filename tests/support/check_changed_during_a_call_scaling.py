#!/usr/bin/env python3
"""A call during which the program changes costs linear work.

Usage: check_changed_during_a_call_scaling.py CETTA

A function goes through a list of N elements and calls the function it is given
for each.  In the middle of the list that one imports a library, adds an
equation for the function that runs, or adds one for another function.  A list
four times as long costs at most five times as many instructions: the rest of
the call goes on at the same cost for each element.
"""
import sys

from instruction_count import instructions, startup

SIZES = (2000, 8000)
LINEAR = 5
CHANGES = {
    "an import": ("(import! &self (library lib_memo))", "done"),
    "an equation of the function that runs":
        ("(add-atom &self (= (each $do nothing) nothing))", "done"),
    "an equation of another function":
        ("(add-atom &self (= (other $do) nothing))", "done"),
}
PROGRAM = """(= (each $do $list)
   (case $list ((() done) ((cons $x $more) (let $_ ($do $x) (each $do $more))))))
(= (step $k $x) (if (== $x $k) {change} (+ $x 1)))
(= (upto $n $list) (if (== $n 0) $list (upto (- $n 1) (cons $n $list))))
!(each (step {middle}) (upto {n} ()))
"""


def main():
    cetta = sys.argv[1]
    start = startup(cetta)
    wrong = 0
    for name, (change, answer) in CHANGES.items():
        some, more = (
            instructions(cetta, PROGRAM.format(change=change, middle=n // 2, n=n),
                         [answer]) - start for n in SIZES)
        right = more <= LINEAR * some
        wrong += not right
        print(f"{'PASS' if right else 'FAIL'}: {name} in the middle of {SIZES[0]} and "
              f"{SIZES[1]} calls, {more / some:.1f} times the instructions")
    return min(wrong, 1)


if __name__ == "__main__":
    sys.exit(main())
