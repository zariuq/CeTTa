#!/usr/bin/env python3
"""Random programs that change terms in place, on SWI-Prolog and on CeTTa.

  random_assignment.py [--seed N] [--files N] [--tests N] [--show N] [--order] [--hidden] [--attr] BIN...
  random_assignment.py --late [--seed N] [--files N] ... BIN...

Every file holds a few independent tests. A test is one goal with calls to small random
predicates; it is run to exhaustion by failure, and at many points it prints the terms it holds:
their text with variables named by first occurrence, and which of them are one term.
--order    also print the standard order of the free variables (not with --keep: CeTTa gives the
           variables of a program that assigns nothing their places in the order of its text)
--hidden   assign to terms whose constructor cannot be seen in the clause
--attr     also goals that wait for a variable
--free     also setarg/3 with a free variable, which SWI-Prolog does not undo correctly
--link     also nb_linkval/2 and nb_linkarg/3. What a linked term keeps after a failure depends in
           SWI-Prolog on whether its collector has run, so it runs before every store for good
           (see `settled`).
--keep     terms are stored, copied, thrown and collected, and never changed in place. CeTTa builds the
           terms of such a program differently.
--phases   each test runs as several directives. What is stored lives on from one to the next.
--builtins also built-ins whose answers contain terms of the call
--scopes   also goals with an end: cleanups, transactions, mutexes, output to a string
--collect  CeTTa collects at many points. SWI-Prolog doesn't, because its collector can free what a
           cleanup still reads.
--late     what assigns is loaded, or built as a goal, while a test runs, and then changes terms that
           were there before. Every test has a process of its own. A variable whose first use is an
           argument is that very argument in SWI-Prolog: CeTTa no longer knows that when it hears of
           the assignments. So here each variable is used before, and copies are built anew.
"""
import argparse
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
import time

VARS = ["A", "B", "C", "D", "E", "F"]
PHASE = "true"  # among the goals of a test: what follows is another directive
# Before the goals of a test: they all run in one branch, which fails. Then every variable that
# they bound first must be free again, and none was bound before all alternatives.
BRANCH = "true, true"
# To link the very term that is linked already is no store for SWI-Prolog, so another value comes first.
LINK = "nb_setval(n,0), gc, nb_linkval(n,%s)"

PRELUDE = r"""
:- catch(set_prolog_flag(optimise_unify,false),_,true).
:- initialization((catch(main,E,(print(E),nl,halt(1))),writeln(complete),halt)).
s(L) :- nb_getval(shown,N), N1 is N+1, nb_setval(shown,N1),
    ( N1 > 40 -> throw(enough) ; true ),
    ( acyclic_term(L) -> true ; throw(cyclic) ),
    \+ \+ ( copy_term_nat(L,C), numbervars(C,0,_), write_canonical(C) ),
    one(L), nl.
inside(X,T) :- same_term(X,T), !.
inside(X,T) :- compound(T), T =.. [_|L], among(L,X).
among([Y|_],X) :- inside(X,Y), !.
among([_|L],X) :- among(L,X).
one([]).
one([X|L]) :- ( compound(X) -> with(L,X) ; true ), write(.), one(L).
with([],_).
with([Y|L],X) :- ( compound(Y) -> ( same_term(X,Y) -> write(1) ; write(0) ) ; true ), with(L,X).
o(L) :- term_variables(L,Vs), ages(Vs), nl.
ages([]).
ages([X|L]) :- ages(L,X), ages(L).
ages([],_).
ages([Y|L],X) :- compare(O,X,Y), write(O), ages(L,X).
u(X,Y) :- unify_with_occurs_check(X,Y).
v(_).
gc :- garbage_collect.
:- dynamic(collects/0).
:- ( getenv('COLLECT',_) -> assertz(collects) ; true ).
c :- ( collects -> garbage_collect ; true ).
why(E) :- ( var(E) -> print(E) ; functor(E,F,_), print(F) ), nl.
z :- pad(p(0)).
pad(_).
:- catch((dif(_,_),freeze(_,true)),_,true).
:- use_module(library(lists)).
m(1). m(2).
m(1,a). m(2,b). m(3,_).
b.
b :- fail.
run(N,G) :- nb_setval(shown,0), nb_setval(k,none), nb_setval(l,none), nb_setval(n,none), write(N), nl, go(G).
go(G) :- catch((call(G),fail;true),E,( ( E=error(F,_) -> B=err(F) ; B=ball(E) ), copy_term_nat(B,C), numbervars(C,0,_), print(C), nl )).
"""


RENEWED = r"""
n(X,Y) :- compound(X), !, ( acyclic_term(X) -> true ; throw(cyclic) ), X =.. [F|As], ns(As,Bs), Y =.. [F|Bs].
n(X,X).
ns([],[]).
ns([A|As],[B|Bs]) :- n(A,B), ns(As,Bs).
x_copy_term(X,Y) :- copy_term(X,Z), n(Z,Y).
x_copy_term_nat(X,Y) :- copy_term_nat(X,Z), n(Z,Y).
x_duplicate_term(X,Y) :- duplicate_term(X,Z), n(Z,Y).
x_nb_getval(K,X) :- nb_getval(K,Z), n(Z,X).
x_findall(X,G,L) :- findall(X,G,Z), n(Z,L).
x_bagof(X,G,L) :- bagof(X,G,Z), n(Z,L).
x_catch(G,B,R) :- catch(G,Z,true), n(Z,B), call(R).
x_functor(T,F,N) :- functor(Z,F,N), n(Z,T).
x_length(L,N) :- length(Z,N), n(Z,L).
x_term_to_atom(T,A) :- term_to_atom(Z,A), n(Z,T).
"""
# What changes any term, what changes one constructor, and goals that no text shows.
WAYS = [r"""
late :- use_module(assign_any).
x_setarg(I,T,V) :- late, assign_any:put(I,T,V).
x_nb_setarg(I,T,V) :- late, assign_any:nb_put(I,T,V).
""", r"""
late :- use_module(assign_f), use_module(assign_h).
x_setarg(I,T,V) :- library_for(T,M), use_module(M), M:put(I,T,V).
x_nb_setarg(I,T,V) :- library_for(T,M), use_module(M), M:nb_put(I,T,V).
library_for(T,M) :- functor(T,F,_), ( kind(F,K) -> M = K ; M = assign_any ).
kind(f,assign_f).
kind(g,assign_g).
kind(h,assign_h).
kind('[|]',assign_list).
""", r"""
late.
x_setarg(I,T,V) :- G =.. [setarg,I,T,V], call(G).
x_nb_setarg(I,T,V) :- G =.. [nb_setarg,I,T,V], call(G).
"""]
LINKING = r"""
x_nb_linkarg(I,T,V) :- use_module(assign_link), assign_link:put(I,T,V).
x_nb_linkval(K,V) :- use_module(assign_link), assign_link:keep(K,V).
"""
LIBRARIES = {"assign_any": "T", "assign_f": "f(_)", "assign_g": "g(_,_)", "assign_h": "h(_,_,_)",
             "assign_list": "[_|_]"}


def libraries(out):
    for name, term in LIBRARIES.items():
        known = "" if term == "T" else "T = %s, " % term
        (out / (name + ".pl")).write_text(
            ":- module(%s,[]).\nput(I,T,V) :- %ssetarg(I,T,V).\nnb_put(I,T,V) :- %snb_setarg(I,T,V).\n"
            % (name, known, known))
    (out / "assign_link.pl").write_text(
        ":- module(assign_link,[]).\nput(I,T,V) :- nb_linkarg(I,T,V).\nkeep(K,V) :- nb_linkval(K,V).\n")


class Gen:
    def __init__(self, rng, args):
        self.r, self.hidden, self.attr, self.free = rng, args.hidden, args.attr, args.free
        self.link = getattr(args, "link", False)
        self.keep, self.builtins = getattr(args, "keep", False), getattr(args, "builtins", False)
        self.order = args.order and not self.keep
        self.phases = getattr(args, "phases", False)
        self.scopes, self.collect = getattr(args, "scopes", False), getattr(args, "collect", False)
        self.late = getattr(args, "late", False)
        self.preds = []

    def var(self):
        return self.r.choice(VARS)

    def fresh(self):
        self.n = getattr(self, "n", 0) + 1
        return "N%d" % self.n

    def atom(self):
        return self.r.choice(["a", "b", "1", "2", "[]", "2.5"])

    def compound(self, depth):
        name, n = self.r.choice([("f", 1), ("g", 2), ("g", 2), ("h", 3), (".", 2)])
        args = [self.term(depth - 1) for _ in range(n)]
        if name == ".":
            return "[%s|%s]" % tuple(args)
        return "%s(%s)" % (name, ",".join(args))

    def term(self, depth):
        x = self.r.random()
        if depth <= 0 or x < .45:
            return self.var() if self.r.random() < .7 else self.atom()
        return self.compound(depth)

    def global_copy(self, depth):
        """In a program that assigns nothing, CeTTa ties a stored free variable to the original
        only until the next retry, SWI-Prolog longer if the variable was in use before."""
        t = self.term(depth)
        return ("( var(%s) -> true ; nb_setval(k,%s) )" % (t, t) if (self.keep or self.late) and t in VARS
                else "nb_setval(k,%s)" % t)

    def store(self):
        r = self.r
        v, w, x = self.var(), self.var(), self.fresh()
        return r.choice([self.global_copy(2), self.global_copy(1),
                         "b_setval(l,%s)" % self.term(2),
                         "( nb_getval(k,%s) -> true ; true )" % v, "( nb_getval(k,%s) -> true ; true )" % v,
                         "( b_getval(l,%s) -> true ; true )" % v,
                         "( %s(%s,%s) -> true ; true )" % (r.choice(["copy_term", "duplicate_term"]), v, w),
                         "( findall(%s,( v(1) ; v(2) ),%s) -> true ; true )" % (self.term(2), v),
                         "( catch(throw(%s),%s,%s = %s) -> true ; true )" % (self.term(2), x, v, x) if self.attr else
                         "( catch(throw(%s),%s,true) -> true ; true )" % (self.term(2), v),
                         "( nb_getval(k,%s) -> %s ; true )" % (v, self.global_copy(2))])

    def built(self):
        r = self.r
        v, w, x = self.var(), self.var(), self.fresh()
        goal = r.choice(["compound(%s), %s =.. [_|%s]" % (v, v, w), "%s =.. [f,%s]" % (w, self.term(1)),
                         "%s =.. [g,%s,%s]" % (w, v, self.term(1)),
                         "term_variables(%s,%s)" % (self.term(1), w), "msort([b,%s,a],%s)" % (self.compound(1), w),
                         "length(%s,2)" % w, "append(%s,%s,[%s,%s])" % (w, v, self.term(1), self.term(1)),
                         "var(%s), term_to_atom(%s,'g(A,f(B),A)')" % (w, w), "copy_term_nat(%s,%s)" % (v, w),
                         "unifiable(%s,%s,%s)" % (v, self.term(1), w), "%s =@= %s" % (v, self.term(1)),
                         # SWI-Prolog wakes goals although this has undone the bindings.
                         "%s(%s,%s)" % ("?=" if self.attr else "subsumes_term", self.term(1), v), "?=(%s,%s)" % (v, self.term(1)),
                         "bagof(%s,member(%s,[1,%s]),%s)" % (x, x, self.term(1), w),
                         "nth1(%s,[%s,%s],%s)" % (r.choice([x, "2"]), self.term(1), self.term(1), w),
                         "compound(%s), functor(%s,%s,2), functor(%s,%s,2)" % (v, v, x, w, x),
                         "reverse([%s,%s],%s)" % (self.term(1), v, w), "last([%s,%s],%s)" % (v, self.term(1), w)])
        return "( %s -> true ; true )" % goal

    def assign(self):
        r = self.r
        if self.keep:
            return self.store()
        op = r.choice(["setarg", "nb_setarg", "nb_linkarg"] if self.link else ["setarg", "setarg", "nb_setarg"])
        collect = "gc, " if op == "nb_linkarg" else ""
        i = r.choice([1, 1, 2, 3])
        value = self.term(r.choice([0, 0, 1, 2]))
        # SWI-Prolog forgets to undo a free variable's binding to an older place.
        known = "" if self.free or op[0] == "n" else ", nonvar(N0)"
        if self.hidden and r.random() < .6:
            v = self.var()
            return ("( compound(%s), N0 = %s, \\+ inside(%s,N0)%s -> %s%s(%d,%s,N0) ; true )"
                    % (v, value, v, known, collect, op, i, v)).replace("N0", self.fresh())
        v = self.var()
        t = self.compound(1)
        while re.search(r"\b%s\b" % v, t):
            t = self.compound(1)
        n = self.fresh()
        return "( var(%s), %s = %s, %s = %s, \\+ inside(%s,%s)%s -> %s%s(%d,%s,%s) ; true )" % (v, v, t, n, value, v, n, known.replace("N0", n), collect, op, i, v, n)

    def equal(self, depth):
        """A direct unification with a term that doesn't mention its own variable."""
        v = self.var()
        t = self.term(depth)
        while re.search(r"\b%s\b" % v, t):
            t = self.term(depth)
        return "( %s = %s -> true ; true )" % (v, t) if self.keep or self.r.random() < .5 else "%s = %s" % (v, t)

    def scope(self, depth):
        """Whether an alternative is left tells when a cleanup runs, but not every index of
        clauses finds the same ones. So the goal either has one or has none."""
        r = self.r
        body, end, x = self.body(depth - 1), self.body(0, 2), self.fresh()
        body = r.choice(["once(( %s ))", "( %s ; v(0), fail )"]) % body
        return r.choice(["setup_call_cleanup(( %s ),( %s ),( %s ))" % (self.body(depth - 1, 2), body, end),
                         "setup_call_catcher_cleanup(true,( %s ),%s,( why(%s), %s ))" % (body, x, x, end),
                         "call_cleanup(( %s ),( %s ))" % (body, end),
                         "transaction(( %s ))" % body, "snapshot(( %s ))" % body, "with_mutex(m,( %s ))" % body,
                         "with_output_to(string(%s),( %s )), print(%s), nl" % (x, body, x)])

    def wait(self, v, w=None):
        # SWI-Prolog's copy_term/2 keeps variables of a waiting goal that mentions its own variable.
        others = [x for x in VARS if x not in (v, w)]
        goal = self.assign()
        while re.search(r"\b(%s|%s)\b" % (v, w or v), goal):
            goal = self.assign()
        return self.r.choice(["freeze(%s,s([%s,%s]))" % (v, self.r.choice(others), self.r.choice(others)),
                              "freeze(%s,%s)" % (v, goal)])

    def joined(self):
        """Two variables for which something waits become one, and then get a value or none."""
        r = self.r
        v, w = r.sample(VARS, 2)
        goals = [self.wait(v, w), self.wait(w, v), "%s = %s" % (v, w)]
        for i in (3, 2):
            if self.collect and r.random() < .6:
                goals.insert(i, "c")
        return ", ".join(goals + r.choice([[], [], ["%s = %s" % (v, self.atom())]]))

    def goal(self, depth):
        r = self.r
        if self.collect and r.random() < .12:
            return "c"
        if self.attr and r.random() < .08:
            return self.joined()
        if self.scopes and depth > 0 and r.random() < .12:
            return self.scope(depth)
        if self.builtins and r.random() < .2:
            return self.built()
        if self.keep and r.random() < .15:
            return self.show()
        x = r.random()
        if self.link and depth > 0 and r.random() < .25:
            # A branch that builds something, links it and fails; then the term is read.
            v, w = self.var(), self.var()
            t = self.term(2)
            while re.search(r"\b%s\b" % v, t):
                t = self.term(2)
            parts = ["( var(%s), %s = %s -> true ; true )" % (v, v, t)] + [self.goal(depth - 1) for _ in range(r.randint(0, 3))]
            r.shuffle(parts)
            parts.append(LINK % (v if r.random() < .8 else self.compound(1)))
            parts += [self.goal(depth - 1) for _ in range(r.choice([0, 0, 1, 2]))]
            return "( %s, fail ; true ), ( nb_getval(n,%s) -> true ; true ), %s" % (", ".join(parts), w, self.show())
        if x < .20:
            return "( u(%s,%s) -> true ; true )" % (self.var(), self.term(2)) if self.r.random() < .5 else self.equal(2)
        if x < .25:
            return "u(%s,%s)" % (self.var(), self.term(2))
        if x < .47:
            return self.assign()
        if x < .52:
            v = self.var()
            return "( compound(%s), arg(%d,%s,%s) -> true ; true )" % (v, r.choice([1, 2]), v, self.var())
        if x < .56:
            return "%s(%s,%s)" % (r.choice(["copy_term", "duplicate_term"]), self.var(), self.var())
        if x < .60:
            return self.show()
        if x < .63:
            return r.choice(["m(%s)", "m(%s,%s)"]).replace("%s", "@").replace("@", self.var(), 1).replace("@", self.var(), 1)
        if self.link and .63 <= x < .67:
            return r.choice([LINK % self.term(1), LINK % self.term(1),
                             "( nb_getval(n,%s) -> true ; true )" % self.var()])
        if x < .68:
            # SWI-Prolog's b_setval/2 overwrites a free variable that nb_setval/2 has stored,
            # not one that b_setval/2 has: so each has its own key.
            return r.choice(["b_setval(l,%s)" % self.term(1), self.global_copy(1),
                             "( nb_getval(k,%s) -> true ; true )" % self.var(),
                             "( b_getval(l,%s) -> true ; true )" % self.var()])
        if self.attr and x < .72:
            # Linked terms with variables of dif/2 fall apart in SWI-Prolog.
            return self.wait(self.var()) if self.link or r.random() < .67 else "dif(%s,%s)" % (self.var(), self.term(1))
        if depth <= 0:
            return self.show() if r.random() < .3 else self.equal(1)
        if x < .76 and self.preds:
            name, n = r.choice(self.preds)
            return "%s(%s)" % (name, ",".join(self.var() if r.random() < .8 else self.term(1) for _ in range(n)))
        if x < .82:
            return "( %s ; %s )" % (self.body(depth - 1), self.body(depth - 1))
        if x < .86:
            return "( %s, fail ; true )" % self.body(depth - 1)
        if x < .90:
            return "( %s -> %s ; %s )" % (self.body(depth - 1, 2), self.body(depth - 1, 2), self.body(depth - 1, 2))
        if x < .92:
            return "\\+ ( %s )" % self.body(depth - 1, 2)
        if x < .95:
            return "findall(%s,( %s ),%s)" % (self.term(1), self.body(depth - 1, 2), self.var())
        if x < .97:
            if self.attr:  # SWI-Prolog wakes the catcher's goals although the exception has undone them.
                n = self.fresh()
                return "catch(( %s, throw(%s) ),%s,( %s = %s -> true ; true ))" % (
                    self.body(depth - 1, 2), self.term(1), n, self.var(), n)
            return "catch(( %s, throw(%s) ),%s,true)" % (self.body(depth - 1, 2), self.term(1), self.var())
        if x < .985:
            return "once(( %s ))" % self.body(depth - 1, 2)
        return "call(( %s ))" % self.body(depth - 1, 2)

    def show(self):
        vs = self.r.sample(VARS, self.r.choice([2, 3, 4]))
        if self.order and self.r.random() < .5:
            return "o([%s])" % ",".join(vs)
        return "s([%s])" % ",".join(vs)

    def body(self, depth, most=3):
        return ", ".join(self.goal(depth) for _ in range(self.r.randint(1, most)))

    def predicate(self, name):
        r = self.r
        n = r.choice([1, 2, 2, 3])
        out = []
        for _ in range(r.choice([1, 2, 2, 3])):
            head = [self.var() if r.random() < .7 else self.term(1) for _ in range(n)]
            goals = [self.goal(1) for _ in range(r.randint(0, 3))]
            if goals and r.random() < .15:
                goals.insert(r.randint(0, len(goals)), "!")
            if self.late:
                terms = [t for t in head if t not in VARS]
                names = [self.fresh() for _ in terms]
                goals[:0] = ["%s = %s" % x for x in zip(names, terms)]
                head = [t if t in VARS else names.pop(0) for t in head]
            out.append("%s(%s)%s." % (name, ",".join(head), " :- " + ", ".join(goals) if goals else ""))
        self.preds.append((name, n))
        return "\n".join(out)

    def test(self, k):
        self.preds = []
        parts = [self.predicate("p%d_%d" % (k, i)) for i in range(self.r.choice([0, 1, 2]))]
        goals = [self.goal(2) for _ in range(self.r.randint(4, 9))]
        if self.r.random() < .5:  # alternatives that come to nothing, so few bindings lie between two of them
            goals = [x for g in goals for x in ([g, "b"] if self.r.random() < .6 else [g])]
        goals.append("s([%s])" % ",".join(VARS))
        if self.late and self.r.random() < .5:
            goals.insert(self.r.randint(0, len(goals) - 1), "late")
        if self.r.random() < .3:
            goals.insert(0, BRANCH)
        for _ in range(self.r.choice([1, 2]) if self.phases else 0):
            goals += [PHASE, "( nb_getval(k,%s) -> true ; true )" % self.var()]
            goals += [self.goal(1) for _ in range(self.r.randint(1, 5))]
            goals.append("s([%s])" % ",".join(VARS))
        return [c for p in parts for c in p.split("\n")], goals


def mention(clause):
    """SWI-Prolog gives a variable that occurs once in a clause no place in the order of
    variables when a call passes it on. So let each occur twice."""
    if ":-" not in clause:
        return clause
    names = re.findall(r"\b[A-F]\b", clause)
    return clause[:-1] + "".join(", v(%s)" % x for x in sorted(set(names)) if names.count(x) == 1) + "."


RENEWS = re.compile(r"\b(setarg|nb_setarg|nb_linkarg|nb_linkval|copy_term|copy_term_nat|duplicate_term|"
                    r"nb_getval|findall|bagof|catch|functor|length|term_to_atom)\(")


def renewed(clause):
    """Use each variable first by itself, and build each copy anew."""
    if ":-" not in clause:
        return clause
    head, body = RENEWS.sub(r"x_\1(", clause).split(" :- ", 1)
    names = sorted(set(re.findall(r"\b[A-F]\b", clause)))
    return head + " :- " + "".join("v(%s), " % x for x in names) + body


STORE = re.compile(r"\b(?:nb_setarg|nb_linkarg|nb_setval|nb_linkval)\(")


def settled(clause):
    """SWI-Prolog's collector runs before every store for good, and the first cell after a choice
    or a store is never a variable: its collector would take that cell for an older one."""
    out, i = [], 0
    while m := STORE.search(clause, i):
        depth, j = 1, m.end()
        while depth:
            depth += {"(": 1, "[": 1, ")": -1, "]": -1}.get(clause[j], 0)
            j += 1
        out += [clause[i:m.start()], "gc, ", clause[m.start():j], ", z"]
        i = j
    text = "".join(out + [clause[i:]]).replace("gc, gc, ", "gc, ")
    return re.sub(r"\( (?=\S)", "( z, ", text).replace(" :- ", " :- z, ", 1)


def phases(goals):
    out = [[]]
    for g in goals:
        if g == PHASE:
            out.append([])
        else:
            out[-1].append(g)
    return out


def body_of(goals):
    if goals and goals[0] == BRANCH:
        return "( %s,\n      fail\n    ; true ),\n    s([%s])" % (",\n      ".join(goals[1:] or ["true"]), ",".join(VARS))
    return ",\n    ".join(goals or ["true"])


def text_of(k, test, way=None):
    heads = ["t%d%s :- %s." % (k, "abc"[i] if i else "", body_of(p)) for i, p in enumerate(phases(test[1]))]
    clauses = list(map(mention, test[0] + heads))
    if any("nb_link" in c for c in clauses):
        clauses = map(settled, clauses)
    return "\n".join(clauses if way is None else map(renewed, clauses))


def way_of(seed, args):
    return seed % len(WAYS) if getattr(args, "late", False) else None


def program(seed, tests, args):
    tests = [Gen(random.Random(seed * 1000 + k), args).test(k) for k in range(tests)]
    return file_of(tests, way_of(seed, args)), tests


def file_of(tests, way=None):
    text = PRELUDE + "\n".join(text_of(k, t, way) for k, t in enumerate(tests)) + "\n"
    if way is not None:
        text = text.replace("run(N,G)", RENEWED.lstrip("\n") + WAYS[way].lstrip("\n") + LINKING.lstrip("\n") + "run(N,G)", 1)
    if any(PHASE in t[1] for t in tests):
        return text + "".join(":- run(t%d,t%d).\n" % (k, k) if not i else ":- go(t%d%s).\n" % (k, "abc"[i])
                              for k, t in enumerate(tests) for i in range(len(phases(t[1])))) + "main.\n"
    return text + "main :- " + ", ".join("run(t%d,t%d)" % (k, k) for k in range(len(tests))) + ".\n"


def smaller(test, b, out, args, seed):
    """Drop goals and clauses while the two systems still differ."""
    def bad(t):
        file = out / ("small_%s_%d.pl" % (Path(b).name, os.getpid()))
        file.write_text(file_of([t], way_of(seed, args)))
        ref, _, rc = completed(run(["swipl", "--stack-limit=200m", "-q", str(file)], out, 4))
        got, _, code = completed(run(ours(b, file, 4), out, 6))
        x, y = ref.get("t0"), got.get("t0")
        return not rc and not code and x is not None and same(x, y, args.link) == "differ", x, y

    clauses, goals = test[0], test[1]
    rename = lambda c: c
    moved, stop = True, time.time() + 40
    while moved:
        moved = False
        for part in (1, 0):
            i = 0
            while i < len(test[part]) and time.time() < stop:
                t = [list(test[0]), list(test[1])]
                del t[part][i]
                if bad(t)[0]:
                    test, moved = t, True
                else:
                    i += 1
    return test, bad(test)


def ours(b, file, limit=40):
    return ["env", "COLLECT=1", "timeout", "-k", "2", str(limit), b, "--lang", "prolog", "--profile", "swi", str(file)]


def completed(result):
    """A subsequent heading closes the preceding test. A partial final
    observation cannot establish an answer, even if both prefixes agree."""
    text, err, code = result
    out, name = {}, None
    lines = text.splitlines()
    done = bool(lines and lines[-1] == "complete")
    if done:
        lines.pop()
    for line in lines:
        if re.fullmatch(r"t\d+", line):
            name = line
            out[name] = []
        elif name:
            out[name].append(line)
    if not done:
        out.pop(name, None)
        code = code or 1
    return out, err, code


def check_completion():
    prefix = "t0\nfirst\nt1\n"
    for text, code, want, status in (
        (prefix + "complete\n", 0, {"t0": ["first"], "t1": []}, 0),
        (prefix + "last\ncomplete\n", 0, {"t0": ["first"], "t1": ["last"]}, 0),
        (prefix + "last\n", 0, {"t0": ["first"]}, 1),
        (prefix + "last\n", 2, {"t0": ["first"]}, 2),
        ("", 0, {}, 1),
        ("t0\ncomplete\n", 2, {"t0": []}, 2),
    ):
        if completed((text, "", code)) != (want, "", status):
            raise RuntimeError(f"Incorrect completion status for {text!r}, exit {code}")


CYCLIC = "ball(cyclic)"


def same(ref, got, link=False):
    """Equal; or equal up to the first cyclic term, which CeTTa may refuse where SWI goes on.
    A clause's A = f(A) gives SWI-Prolog a term that contains itself and not the variable. When
    the retry frees A, the linked term is still cyclic there, and an open term here."""
    if ref == got:
        return "agree"
    if got == [LATE]:
        return "late"
    if any("resource_error" in x for x in ref):
        return "cyclic"
    if got is None:
        return "differ"
    for i in range(max(len(ref), len(got))):
        x = ref[i] if i < len(ref) else None
        y = got[i] if i < len(got) else None
        if (y and "cyclic_term" in y) or (x == CYCLIC and (link or x == y)):
            return "cyclic"
        if x != y:
            return "differ"
    return "agree"


def run(cmd, cwd, limit=60):
    try:
        r = subprocess.run(cmd, capture_output=True, stdin=subprocess.DEVNULL, timeout=limit, cwd=cwd)
        return r.stdout.decode(errors="replace"), r.stderr.decode(errors="replace"), r.returncode
    except subprocess.TimeoutExpired as e:
        return (e.stdout or b"").decode(errors="replace"), "timeout", -1


LATE = "(out of time)"


def answers_of(b, tests, file, out, way):
    """What a process prints is lost when it is stopped. So if a file takes too long, its tests
    run one by one, and only those that do so themselves are out of time."""
    batch = completed(run(ours(b, file, 20), out))
    if batch[2] not in (124, 137):
        return batch
    got = {}
    err, status = "", 0
    for k, test in enumerate(tests):
        alone = out / ("%s_%d.pl" % (file.stem, k))
        alone.write_text(file_of([test], way))
        answers, message, code = completed(run(ours(b, alone, 20), out))
        got["t%d" % k] = [LATE] if code in (124, 137) else answers.get("t0")
        if code and not status:
            err, status = message, code
    return got, err, status


def one(seed, args, out):
    text, texts = program(seed, args.tests, args)
    file = out / ("z%d.pl" % seed)
    file.write_text(text)
    ref, _, status = completed(run(["swipl", "--stack-limit=200m", "-q", str(file)], out))
    # A test that ends for lack of memory in SWI-Prolog would grow here, too.
    tests = [([], ["true"]) if any("resource_error" in x for x in ref.get("t%d" % k, [])) else t
             for k, t in enumerate(texts)]
    way = way_of(seed, args)
    if tests != texts:
        file.write_text(file_of(tests, way))
    return seed, texts, ref, status, {b: answers_of(b, tests, file, out, way) for b in args.bins}


def main():
    from case_workers import add_jobs, ordered_cases
    check_completion()
    ap = argparse.ArgumentParser()
    ap.add_argument("bins", nargs="+")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--files", type=int, default=40)
    ap.add_argument("--tests", type=int, default=20)
    ap.add_argument("--show", type=int, default=3)
    add_jobs(ap)
    ap.add_argument("--order", action="store_true")
    ap.add_argument("--hidden", action="store_true")
    ap.add_argument("--attr", action="store_true")
    ap.add_argument("--free", action="store_true")
    ap.add_argument("--link", action="store_true")
    ap.add_argument("--keep", action="store_true")
    ap.add_argument("--phases", action="store_true")
    ap.add_argument("--builtins", action="store_true")
    ap.add_argument("--scopes", action="store_true")
    ap.add_argument("--collect", action="store_true")
    ap.add_argument("--late", action="store_true")
    args = ap.parse_args()
    args.bins = [str(Path(b).resolve()) for b in args.bins]
    if args.late:
        args.tests = 1
    counts = {b: dict.fromkeys(["agree", "differ", "alone", "cyclic", "late"], 0) for b in args.bins}
    shown = {b: 0 for b in args.bins}
    lines = 0
    incomplete = False
    with tempfile.TemporaryDirectory(prefix="prolog-assignment-") as directory:
        out = Path(directory)
        if args.late:
            libraries(out)
        seeds = range(args.seed, args.seed + args.files)
        for seed, texts, ref, status, answers in ordered_cases(lambda s: one(s, args, out), seeds, args.jobs):
            if status or len(ref) != len(texts):
                incomplete = True
                print(f"INCOMPLETE swipl seed {seed} status {status}, {len(ref)}/{len(texts)} tests", flush=True)
            lines += sum(map(len, ref.values()))
            for b in args.bins:
                got, err, code = answers[b]
                if code:
                    incomplete = True
                    print(f"INCOMPLETE {Path(b).name} seed {seed} status {code}", flush=True)
                for k, text in enumerate(texts):
                    name = "t%d" % k
                    how = same(ref[name], got.get(name), args.link) if name in ref else "alone"
                    counts[b][how] += 1
                    if how == "late":
                        print("== %s seed %d %s runs out of time" % (Path(b).name, seed, name), flush=True)
                    if how == "differ":
                        if shown[b] < args.show:
                            shown[b] += 1
                            small, (still, x, y) = smaller(text, b, out, args, seed)
                            print("== %s seed %d %s" % (Path(b).name, seed, name), flush=True)
                            print(text_of(k, small, way_of(seed, args)))
                            for i in range(max(len(x or []), len(y or []))):
                                u = x[i] if i < len(x) else "(none)"
                                v = y[i] if y and i < len(y) else "(none)"
                                if u != v:
                                    print("  line %d of %d\n    SWI  %s\n    ours %s" % (i + 1, len(x), u, v))
                                    break
                            if y is None:
                                print("  no answer; rc %s, %s" % (code, err[-300:]))
    for b in args.bins:
        print(("%s: {agree} agree, {differ} differ, {alone} without a reference, {cyclic} end at a cyclic term or "
               "without memory, {late} run out of time; %d lines" % (Path(b).name, lines)).format(**counts[b]))
    return incomplete or any(c["differ"] or c["alone"] or c["late"] for c in counts.values())


if __name__ == "__main__":
    sys.exit(main())
