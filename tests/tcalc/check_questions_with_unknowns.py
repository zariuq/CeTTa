#!/usr/bin/env python3
"""Questions with unknowns, and premises that ask with unknowns, against two references that ask nothing.

usage: check_questions_with_unknowns.py CETTA WORK [--first N] [--count N] [--lie]

FINITE programs have sorts with finitely many terms, and conditions between the premises in any order. The reference
enumerates all closed terms and derives every fact from below, one layer of `absent` after the other. In the output of
an `absent` an unknown that nothing before it has stands for any answer, and so does `$_`.
ENDLESS programs have functions and no conditions. The reference derives general facts from below by unification,
until nothing new comes or the terms get too deep.

Wrong is `refused` where a fact answers, an answer that is no fact at some values of what it leaves unknown, and
`answered` where a fact is missing. Every derivation is read again, for the names that it has. With --lie one fact
of each program is left out, and the script has to fail. What is wrong is kept in WORK."""
import argparse
import collections
import concurrent.futures
import itertools
import pathlib
import random
import re
import subprocess

from fixture_jobs import fixture_jobs

FINITE = {"S": [("a", ()), ("b", ()), ("c", ())], "T": [("d", ()), ("k", ("S",))], "P": [("p", ("S", "T")), ("q", ())]}
ENDLESS = {"S": [("a", ()), ("b", ()), ("f", ("S",)), ("g", ("S", "S")), ("w", ("T",))],
           "T": [("d", ()), ("h", ("T",)), ("k", ("S",))]}
CLOSED = {}
for sort in "STP":
    CLOSED[sort] = [(head, *parts) for head, sorts in FINITE[sort] for parts in itertools.product(*(CLOSED[s] for s in sorts))]


MOST_TEXT = 2000000


# A term is (HEAD, PART, ...), and an unknown ("?", NUMBER, SORT). A substitution is a dictionary.

def unknowns(term):
    if term[0] == "?":
        yield term
    else:
        for part in term[1:]:
            yield from unknowns(part)


def value(term, found):
    while term[0] == "?" and term in found:
        term = found[term]
    return term


def filled(term, found):
    term = value(term, found)
    return term if term[0] == "?" else (term[0], *(filled(part, found) for part in term[1:]))


def occurs(unknown, term, found):
    term = value(term, found)
    return term == unknown or term[0] != "?" and any(occurs(unknown, part, found) for part in term[1:])


def unify(pairs, found):
    pairs = list(pairs)
    while pairs:
        a, b = (value(term, found) for term in pairs.pop())
        if a == b:
            continue
        if a[0] != "?":
            a, b = b, a
        if a[0] == "?":
            if occurs(a, b, found):
                return None
            found = {**found, a: b}
        elif a[0] != b[0] or len(a) != len(b):
            return None
        else:
            pairs.extend(zip(a[1:], b[1:]))
    return found


def numbered(terms, start):
    """The terms with their unknowns numbered in the order in which they come."""
    new = {}

    def walk(term):
        if term[0] == "?":
            return new.setdefault(term, ("?", (start, len(new)), term[2]))
        return (term[0], *map(walk, term[1:]))
    return tuple(map(walk, terms))


def instance(general, special):
    if len(general) != len(special):
        return False
    found, pairs = {}, list(zip(general, special))
    while pairs:
        a, b = pairs.pop()
        if a[0] == "?":
            if found.setdefault(a, b) != b:
                return False
        elif b[0] == "?" or a[0] != b[0] or len(a) != len(b):
            return False
        else:
            pairs.extend(zip(a[1:], b[1:]))
    return True


def same_or_any(pattern, term):
    return pattern[1:2] == ("any",) or pattern[0] == term[0] and all(map(same_or_any, pattern[1:], term[1:]))


def deeper(term, most, found):
    """Whether the filled term has parts below this depth. It is not written out for that: it can be very large."""
    term = value(term, found)
    return term[0] != "?" and len(term) > 1 and (most == 0 or any(deeper(part, most - 1, found) for part in term[1:]))


def show(term):
    return ("$_" if term[1] == "_" else f"$x{term[1]}") if term[0] == "?" else '("%s"%s)' % (term[0], "".join(" " + show(part) for part in term[1:]))


def show_all(name, terms):
    return "(%s)" % " ".join([name, *map(show, terms)])


class Program:
    """Judgments with the sorts of their inputs and outputs, and inferences (CONCLUSION, PREMISES)."""

    def __init__(self, seed, finite):
        self.random, self.finite, self.sorts = random.Random(seed), finite, FINITE if finite else ENDLESS
        pick, self.count, self.judgments, self.layer, self.inferences = self.random, 0, {}, {}, []
        used = "SSTP" if finite else "ST" if pick.random() < .4 else "S"
        self.used = set(used)
        for i in range(pick.choice([2, 3, 3, 4])):
            self.judgments[f"j{i}"] = ([pick.choice(used) for _ in range(pick.choice([1, 1, 2, 2]))],
                                       [pick.choice(used) for _ in range(pick.choice([0, 0, 1, 1, 2]))])
            self.layer[f"j{i}"] = self.layer.get(f"j{i - 1}", 0) + (pick.random() < .6)
        for name in self.judgments:
            for _ in range(pick.choice([1, 2, 2, 3])):
                self.inferences.append(self.inference(name))

    def unknown(self, sort, scope):
        same = [x for x in scope if x[2] == sort]
        if same and self.random.random() < .7:
            return self.random.choice(same)
        self.count += 1
        scope.append(("?", self.count, sort))
        return scope[-1]

    def term(self, sort, scope, deep=2, share=.65):
        if self.random.random() < share:
            return self.unknown(sort, scope)
        head, parts = self.random.choice([c for c in self.sorts[sort] if (self.finite or set(c[1]) <= self.used) and (deep or not c[1])])
        return (head, *(self.term(part, scope, deep - 1, share if deep > 1 or self.finite else 0) for part in parts))

    def inference(self, name):
        pick, scope = self.random, []

        def about(judgment, ports):
            return judgment, tuple(self.term(sort, scope) for sort in ports)
        conclusion = about(name, sum(self.judgments[name], []))
        premises = []
        for _ in range(pick.choice([0, 0, 1, 1, 2, 2, 3])):
            asked = pick.choice([j for j in self.judgments if self.layer[j] <= self.layer[name]] if self.finite else list(self.judgments))
            premises.append(("asks", about(asked, sum(self.judgments[asked], []))))
        for _ in range(pick.choice([0, 0, 1, 1, 2]) if self.finite else 0):
            kind, lower = pick.choice(["apart", "apart", "/=", "=", "equal", "absent", "absent"]), [j for j in self.judgments if self.layer[j] < self.layer[name]]
            if kind != "absent":
                sort = pick.choice("SSTTP")
                premises.append((kind, (self.term(sort, scope), self.term(sort, scope))))
            elif lower:
                asked = pick.choice(lower)
                inputs, outputs = self.judgments[asked]
                premises.append((kind, about(asked, inputs + (outputs if pick.random() < .3 else []))))
        pick.shuffle(premises)
        # What nothing before it determines stands for anything in the output of an `absent`.
        known = {x for t in conclusion[1][:len(self.judgments[name][0])] for x in unknowns(t)}
        for i, (kind, what) in enumerate(premises):
            if kind == "equal":
                left, right = (set(unknowns(t)) for t in what)
                known |= left | right if left <= known or right <= known else set()
            elif kind == "absent":
                inputs = len(self.judgments[what[0]][0])
                known |= {x for t in what[1][:inputs] for x in unknowns(t)}
                any_value = {x: ("?", "any", x[2]) for t in what[1][inputs:] for x in unknowns(t) if x not in known}
                everywhere = [x for t in (*conclusion[1], *(t for k, w in premises for t in (w if k in ("apart", "/=", "=", "equal") else w[1])))
                              for x in unknowns(t)]
                wild = {x: ("?", "_", x[2]) for x in any_value if everywhere.count(x) == 1 and pick.random() < .5}
                premises[i] = kind, (what[0], tuple(filled(t, wild) for t in what[1]), tuple(filled(t, any_value) for t in what[1]))
            else:
                known |= {x for t in (what[1] if kind == "asks" else what) for x in unknowns(t)}
        return conclusion, premises

    def text(self):
        lines = ["(step one)", *(f'(result-sort "{head}" "{sort}")' for sort in self.sorts for head, _ in self.sorts[sort]),
                 *(f'(congruence "{head}" {i} "{part}")' for sort in self.sorts for head, parts in self.sorts[sort] for i, part in enumerate(parts)),
                 "(object-signature)"]
        for name, (inputs, outputs) in self.judgments.items():
            lines.append("(mode %s (in %s) (out %s) (sorts %s))" % (name, " ".join(f"$i{k}" for k in range(len(inputs))),
                         " ".join(f"$o{k}" for k in range(len(outputs))), " ".join(f'"{sort}"' for sort in inputs + outputs)))
        for number, (conclusion, premises) in enumerate(self.inferences):
            terms = [*conclusion[1], *(t for kind, what in premises for t in (what[1] if kind in ("asks", "absent") else what))]
            scope = dict.fromkeys(x for t in terms for x in unknowns(t) if x[1] != "_")
            shown = [show_all(*what) if kind == "asks" else f"(absent {show_all(*what[:2])})" if kind == "absent" else
                     show_all("=", what) if kind == "equal" else f"(check {show_all(kind, what)})" for kind, what in premises]
            given = "(%s) " % " ".join(f'($x{x[1]} "{x[2]}")' for x in scope) if scope else ""
            lines.append(f"(infer R{number} {given}{' '.join(shown)} --- {show_all(*conclusion)})")
        return "\n".join(lines) + "\n"


class Finite:
    """All facts, closed."""

    def __init__(self, program):
        self.facts = {name: set() for name in program.judgments}
        for layer in sorted(set(program.layer.values())):
            own = [i for i in program.inferences if program.layer[i[0][0]] == layer]
            before = -1
            while before != sum(map(len, self.facts.values())):
                before = sum(map(len, self.facts.values()))
                for (name, terms), premises in own:
                    for found in list(self.solutions(premises)):
                        for all_known in self.closings(terms, found):
                            self.facts[name].add(tuple(filled(t, all_known) for t in terms))
        self.whole = True

    def closings(self, terms, found):
        rest = sorted({x for t in terms for x in unknowns(filled(t, found)) if x[1] != "any"}, key=str)
        for values in itertools.product(*(CLOSED[x[2]] for x in rest)):
            yield {**found, **dict(zip(rest, values))}

    def solutions(self, premises):
        found = [{}]
        for kind, what in premises:
            if kind not in ("asks", "equal"):
                continue
            after = {}
            for one in found:
                for pairs in [zip([what[0]], [what[1]])] if kind == "equal" else [zip(what[1], fact) for fact in self.facts[what[0]]]:
                    new = unify(pairs, one)
                    if new is not None:
                        after[tuple(sorted(new.items(), key=str))] = new
            found = list(after.values())
        tests = [p for p in premises if p[0] not in ("asks", "equal")]
        terms = [t for kind, what in tests for t in (what[2] if kind == "absent" else what)]
        for one in found:
            for all_known in self.closings(terms, one) if tests else [one]:
                if all(self.holds(kind, what, all_known) for kind, what in tests):
                    yield all_known

    def holds(self, kind, what, found):
        if kind == "absent":
            asked = tuple(filled(t, found) for t in what[2])
            return not any(all(same_or_any(a, b) for a, b in zip(asked, fact)) for fact in self.facts[what[0]])
        return (filled(what[0], found) == filled(what[1], found)) == (kind == "=")

    def answering(self, name, asked):
        return {fact for fact in self.facts[name] if unify(zip(asked, fact), {}) is not None}

    def fact(self, name, terms):
        """Whether an answer is a fact at all values of its unknowns."""
        return all(tuple(filled(t, found) for t in terms) in self.facts[name] for found in self.closings(terms, {}))

    def covers(self, answers, fact):
        return any(instance(answer, fact) for answer in answers)


class Endless(Finite):
    """General facts, up to some depth."""

    def __init__(self, program):
        self.facts, self.whole = {name: [] for name in program.judgments}, True
        self.clauses = collections.defaultdict(list)
        for (name, terms), premises in program.inferences:
            assert all(kind == "asks" for kind, _ in premises)
            self.clauses[name].append((terms, [goal for _, goal in premises]))
        for _ in range(12):
            new = []
            for (name, terms), premises in program.inferences:
                for chosen in itertools.product(*(self.facts[what[0]] for _, what in premises)):
                    found = {}
                    for k, ((_, what), fact) in enumerate(zip(premises, chosen)):
                        found = unify(zip(what[1], numbered(fact, k)), found) if found is not None else None
                    if found is None:
                        continue
                    if any(deeper(t, 4, found) for t in terms):
                        self.whole = False
                        continue
                    made = numbered([filled(t, found) for t in terms], "f")
                    if not self.covers(self.facts[name], made) and (name, made) not in new:
                        new.append((name, made))
            for name, made in new:
                if not self.covers(self.facts[name], made):
                    self.facts[name] = [f for f in self.facts[name] if not instance(made, f)] + [made]
            if not new:
                return
            if sum(map(len, self.facts.values())) > 140:
                break
        self.whole = False

    def answering(self, name, asked):
        found = [(fact, unify(zip(asked, fact), {})) for fact in (numbered(f, "g") for f in self.facts[name])]
        return {numbered([filled(t, one) for t in fact], "h") for fact, one in found if one is not None}

    def fact(self, name, terms):
        """Check answers deeper than the forward prefix against the source clauses.

        A matching conclusion determines each of its subterms, even when
        it duplicates one of them. Work backwards where these subterms
        supply every premise argument. This stays within the finite graph
        of the answer. A cycle alone cannot justify a fact.
        """
        def justified(name, terms, ancestors):
            if self.covers(self.facts[name], terms):
                return True
            key = name, tuple(map(id, terms))
            if self.whole or key in ancestors:
                return False
            for pattern, premises in self.clauses[name]:
                if not instance(pattern, terms):
                    continue
                subterms = {}
                pairs = list(zip(pattern, terms))
                while pairs:
                    prior, actual = pairs.pop()
                    subterms[prior] = actual
                    if prior[0] != "?":
                        pairs.extend(zip(prior[1:], actual[1:]))
                if all(all(t in subterms for t in args) and
                       justified(head, tuple(subterms[t] for t in args), ancestors | {key})
                       for head, args in premises):
                    return True
            return False

        return justified(name, terms, set())


def read(text):
    """The terms of a line, in tuples; a name @0 is an unknown."""
    stack = [[]]
    for token in re.findall(r'[()]|"[^"]*"|[^\s()"]+', text):
        if token == "(":
            stack.append([])
        elif token == ")":
            done = tuple(stack.pop())
            stack[-1].append(done)
        else:
            stack[-1].append(token.strip('"'))
    return stack[0]


def with_names(term, sorts):
    return ("?", term, sorts[term]) if isinstance(term, str) else (term[0], *(with_names(part, sorts) for part in term[1:]))


def arguments(node):
    if node == "arguments":
        return ()
    assert node[0] == "arguments"
    return node[1:]


def tree_answer(line, judgment):
    """Keep the conclusion and the actual names of this derivation's last step."""
    [(tag, *steps)] = read(line)
    sequent, target, inputs, outputs, (context, *bindings) = steps[-1][1]
    assert (tag, sequent, target, context) == ("derivation", "sequent", judgment, "context")
    sorts = {}
    for kind, variable, sort in bindings:
        assert kind == "binding" and variable not in sorts
        sorts[variable] = sort
    scope = "".join(f' (binding {key} "{sort}")' for key, sort in sorts.items())
    terms = arguments(inputs) + arguments(outputs)
    return tuple(with_names(term, sorts) for term in terms), f"(context{scope})"


def shared_answer(line, root, judgment):
    """Read the conclusion from the shared derivation without unfolding its terms."""
    from guest_derivations import fold_table

    [(tag, (table, *entries), *steps)] = read(line)
    assert (tag, table, len(steps)) == ("derivation", "terms", int(root))
    sequent, target, inputs, outputs, (context, *bindings) = steps[-1][1]
    assert (sequent, target, context) == ("sequent", judgment, "context")
    sorts = {}
    for kind, variable, sort in bindings:
        ref, number = entries[int(variable) - 1]
        assert (kind, ref) == ("binding", "name")
        sorts["@" + number] = entries[int(sort) - 1]

    def term(node):
        if isinstance(node, str):
            return node
        if node[0] == "name":
            key = "@" + node[1]
            return "?", key, sorts[key]
        assert node[0] == "app" and node[1] in ("@tuple", "arguments")
        return node[2:]

    args = fold_table(entries, inputs, term) + fold_table(entries, outputs, term)
    scope = "".join(f' (binding {key} "{sort}")' for key, sort in sorts.items())
    return args, f"(context{scope})"


def loosened(program, term, scope):
    if program.random.random() < .45:
        sort = next(s for s, heads in program.sorts.items() if any(head == term[0] for head, _ in heads))
        return program.unknown(sort, scope)
    return (term[0], *(loosened(program, part, scope) for part in term[1:]))


def ask(cetta, work, label, text, budget):
    """What the engine says, or None if that is very long: endlessly many answers can each have a long derivation."""
    path = work / f"{label}.tcalc"
    path.write_text(text)
    with subprocess.Popen([cetta, "--lang", "tcalc", "--profile", f"budget={budget}", path], stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, text=True) as running:
        out = running.stdout.read(MOST_TEXT)
        if len(out) == MOST_TEXT:
            running.kill()
            out = None
        else:
            said = running.stderr.read()
            assert running.wait() == 0, (label, said[-400:])
    path.unlink()
    return out


def one_program(cetta, work, seed, finite, lie):
    said, count = [], collections.Counter()
    program = Program(seed, finite)
    reference = Finite(program) if finite else Endless(program)
    pick, text = program.random, program.text()
    for number in range(4):
        name = pick.choice(list(program.judgments))
        inputs, outputs = program.judgments[name]
        facts = sorted(reference.facts[name])
        if facts and pick.random() < .65:
            fact, scope = pick.choice(facts), {}
            terms = [filled(t, scope) for t in fact]
            for x in dict.fromkeys(x for t in terms for x in unknowns(t)):
                scope[x] = program.term(x[2], [], 1, 0)
            terms = [filled(t, scope) for t in terms]
        else:
            terms = [program.term(sort, [], 1, 0) for sort in inputs + outputs]
        if pick.random() < .6:
            scope = []
            terms = [loosened(program, t, scope) for t in terms]
        full, word = pick.random() < .4, pick.choice(["query", "derive"])
        asked = terms if full else terms[:len(inputs)]
        question = "(%s %s)" % (word, show_all(name, asked) if full else show_all(name, asked)[1:-1])
        out = ask(cetta, work, f"{seed}-{number}", text + question + "\n", 200000 if finite else 3000)
        # A recursive inference can use a term twice in the next answer.
        # Keep the original question and allowance. Share terms in its
        # printed derivations when the plain tree text grows too large.
        shared = out is None and not finite and word == "derive"
        if shared:
            question = question[:-1] + " (shared))"
            out = ask(cetta, work, f"{seed}-{number}", text + question + "\n", 3000)
            count["questions printed with sharing"] += 1
        if out is None:
            raise AssertionError(f"unmeasured answer for {seed}-{number}: {question}")
        [(target, verdict)] = re.findall(r"^\(queried (\S+) (\S+)\)$", out, re.M)
        assert target == name and verdict in ("answered", "refused", "incomplete", "undecided"), (question, target, verdict)
        named = {f"$x{x[1]}": x for t in asked for x in unknowns(t)}
        answers, proofs = [], []
        lines = iter(out.splitlines())
        for line in lines:
            assert not line.startswith("(derivation "), (question, "derivation without an answer")
            if not line.startswith("(answer "):
                continue
            if shared:
                root = re.fullmatch(rf"\(answer {name} \(root (\d+)\)\)", line)
                assert root, (question, line)
                proof = next(lines)
                answer, context = shared_answer(proof, root[1], name[1:])
                answers.append(answer)
                proofs.append((proof, context))
                continue
            answer_line = re.fullmatch(rf"\(answer {name} (.*) \(evidence \d+\)\)", line)
            assert answer_line, (question, line)
            line = answer_line[1]
            told, *more = read(line)
            parts = {part[0]: part[1:] for part in more}
            sorts = {name: sort for _, name, sort in parts.get("context", ())}
            values = {named[x]: with_names(term, sorts) for x, term in parts.get("instance", ())}
            answers.append(tuple(filled(t, values) for t in terms[:len(inputs)]) +
                           tuple(with_names(t, sorts) for t in arguments(told)))
            if word == "derive":
                proof = next(lines, "")
                assert proof.startswith("(derivation "), (question, "answer without a derivation")
                conclusion, context = tree_answer(proof, name[1:])
                assert numbered(conclusion, 0) == numbered(answers[-1], 0), (question, "wrong derivation conclusion")
                proofs.append((proof, context))
        truth = reference.answering(name, asked)
        if verdict not in ("answered", "refused"):
            domain = "finite" if finite else "recursive"
            missed = [fact for fact in truth if not reference.covers(answers, fact)]
            why = "missing witness" if missed else "all known witnesses" if truth else "no known witness"
            count[f"{domain} {verdict} ({why})"] += 1
            if not lie:
                (work / f"pending-{seed}-{number}.tcalc").write_text(text + question + "\n")
        saved = reference.facts[name]
        if lie and truth and verdict == "answered":
            reference.facts[name] = [f for f in reference.facts[name] if f not in truth]
        wrong = ("finite answer set did not close" if finite and verdict not in ("answered", "refused") else
                 "a fact answers" if verdict == "refused" and (truth or answers) else
                 "no answer printed" if verdict == "answered" and not answers else
                 "answer does not fit the question" if any(len(a) != len(inputs) + len(outputs) or
                     not instance(asked, a[:len(asked)]) for a in answers) else
                 "no fact" if not all(reference.fact(name, answer) for answer in answers) else
                 "an answer is missing" if verdict == "answered" and
                 not all(reference.covers(answers, fact) for fact in truth) else None)
        reference.facts[name] = saved
        if not reference.whole:
            count["answers checked backwards beyond the recursive prefix"] += sum(
                not reference.covers(saved, answer) for answer in answers)
        for line, context in proofs:
            again = f"(read-judgment {line})\n" if context == "(context)" else f"(read-sequent {context} {line})\n"
            checked = ask(cetta, work, f"{seed}-{number}-read", text + again, 10000000)
            count["derivations read"] += 1
            expected = "judgment" if context == "(context)" else "sequent"
            if not checked or not checked.startswith(f"({expected}-proof checked "):
                wrong = "a derivation is not accepted"
        count["questions " + (verdict if verdict in ("answered", "refused") else "left open")] += 1
        if wrong:
            (work / f"wrong-{seed}-{number}.tcalc").write_text(text + question + "\n")
            said.append(f"{wrong}: {question} (wrong-{seed}-{number}.tcalc)")
    return said, count


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("cetta", type=pathlib.Path)
    parser.add_argument("work", type=pathlib.Path)
    parser.add_argument("--first", type=int, default=1)
    parser.add_argument("--count", type=int, default=360)
    parser.add_argument("--lie", action="store_true")
    options = parser.parse_args()
    options.work.mkdir(parents=True, exist_ok=True)
    said, count = [], collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(fixture_jobs(3)) as pool:
        for some, more in pool.map(lambda seed: one_program(options.cetta.resolve(), options.work, seed, seed % 3 != 0, options.lie),
                                   range(options.first, options.first + options.count)):
            said += some
            count += more
    if options.lie:
        assert any(line.startswith("no fact:") for line in said), "a fact that was left out is not noticed"
        assert all(line.startswith("no fact:") for line in said), said[:10]
        print(f"{len(said)} questions show that a fact was left out")
        return
    assert not said, "\n".join(said[:20])
    print(f"{options.count} random programs: " + ", ".join(f"{n} {what}" for what, n in sorted(count.items())))


if __name__ == "__main__":
    main()
