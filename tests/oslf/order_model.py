"""Independent finite multiset oracle for the Transform order proof tests.

Each rule spends at least one occurrence and makes at most one. Two colours
are the entire domain of one field. All reachable multisets therefore fit
in a finite graph, even for programs with self loops and genuine races.
"""
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from itertools import product
from random import Random


@dataclass(frozen=True)
class Clause:
    take: tuple
    read: tuple
    test: tuple
    make: tuple

    def text(self, i):
        parts = [f"(transform action{i}"]
        for role, ports in (("take", self.take), ("read", self.read), ("make", self.make)):
            if ports:
                args = "".join(f" ({head} {colour})" for head, colour in ports)
                parts.append(f" ({role}{args})")
        if self.test:
            n, (head, colour) = self.test
            what = "absent" if n == 0 else f"count {n}"
            parts.append(f" ({what} ({head} {colour}))")
        return "".join(parts) + ")"

    def instances(self):
        for value in (("0", "1") if self.take[0][1] == "$i" else (None,)):
            def instantiate(port):
                key, colour = port
                return key, (value if colour == "$i" else colour)

            take = Counter(map(instantiate, self.take))
            read = Counter(map(instantiate, self.read))
            make = Counter(map(instantiate, self.make))
            test = (self.test[0], instantiate(self.test[1])) if self.test else None
            yield take, read, test, make


def programs(seed, count, sets=False):
    random = Random(seed)
    alphabet = "abc"
    values = tuple(product(alphabet, ("0", "1")))
    for trial in range(count):
        def clause():
            first = (random.choice(alphabet), random.choice(["0", "1", "$i", "$i"]))

            def port(heads=alphabet):
                return random.choice(heads), random.choice(["0", "1", first[1]])

            take = (first,) + ((port(),) if random.randrange(4) == 0 else ())
            remaining = sorted(set(alphabet) - {p[0] for p in take})
            read = (port(remaining),) if remaining and random.randrange(4) == 0 else ()
            test = (random.randrange(3), port()) if random.randrange(4) == 0 else ()
            make = (port("abcd"),) if random.randrange(6) else ()
            return Clause(take, read, test, make)

        rules = [clause() for _ in range(random.randint(1, 5))]
        initial = [random.choice(values) for _ in range(random.randint(1, 5))]
        if trial % 2:
            rules.insert(random.randrange(len(rules) + 1), Clause((("p", "$i"),), (), (), (("q", "$i"),)))
            initial.extend((("p", "0"), ("p", "1")))
        text = "(step one)\n" + ("(space set)\n" if sets else "")
        text += "\n".join(rule.text(i) for i, rule in enumerate(rules))
        text += "\n" + "".join(f"({head} {colour})" for head, colour in initial)
        yield text, rules, tuple(sorted(set(initial) if sets else initial))


def enumerate_graph(rules, start, facts):
    rules = [list(rule.instances()) for rule in rules]
    graph, waiting = {}, deque([start])
    terminals, edge_labels, counts = set(), [], {}
    proof = facts["order_proof"]
    while waiting:
        state = waiting.popleft()
        if state in graph:
            continue
        graph[state] = set()
        bag = Counter(state)
        counts[state] = []
        for i, choices in enumerate(rules):
            row = []
            for take, read, test, make in choices:
                if any(bag[p] < n for p, n in (take + read).items()) or \
                        (test and bag[test[1]] != test[0]):
                    row.append(0)
                    continue
                copies = 1
                for port in take + read:
                    copies *= bag[port]
                row.append(copies)
                updated = bag - take + make
                if facts["store"] == "set":
                    target = tuple(sorted(updated))
                    if target == state:
                        row[-1] = 0
                        continue
                else:
                    target = tuple(sorted(updated.elements()))
                graph[state].add(target)
                edge_labels.append((i, state, target))
                if target not in graph:
                    waiting.append(target)
            counts[state].append(row)
        if not graph[state]:
            terminals.add("(outcome" + "".join(f" ({a} {b})" for a, b in state) + ")")
        if proof and proof.get("at_most_one_firing"):
            assert sum(map(sum, counts[state])) <= 1, (state, counts[state], proof)
        for key in facts["at_most_one_per_key"]:
            fields = [colour for head, colour in state if head == key["head"]]
            assert len(fields) == len(set(fields)), (key, state)

    for i, state, target in edge_labels:
        changed = {j for j in range(len(rules)) if counts[state][j] != counts[target][j]}
        declared = facts["effects"]["rules"][i]["reconsider"]
        assert declared == "all" or changed <= set(declared), (i, state, target, changed, declared)

    # Deleting sources to exhaustion leaves a vertex exactly in the cyclic case.
    degree = defaultdict(int)
    for targets in graph.values():
        for target in targets:
            degree[target] += 1
    waiting = deque(state for state in graph if not degree[state])
    while waiting:
        for target in graph.pop(waiting.popleft()):
            degree[target] -= 1
            if not degree[target]:
                waiting.append(target)
    return sorted(terminals), bool(graph), len(counts)


def interactions(seed, count):
    """All pairings of independently scoped sends and higher-order receivers."""
    random = Random(seed)
    continuations = {
        "keep": ("(arg. (keep arg))", "(keep {})"),
        "twice": ("(x. (twice x x))", "(twice {0} {0})"),
        "below": ("(outer. (inner. (pair outer inner)))", "(inner. (pair {} inner))"),
    }

    def channel(key, sends, receivers):
        def display(left, right, answers):
            return ([f"(send {key} {x})" for x in left] +
                    [f"(receive {continuations[k][0]} {key})" for k in right] +
                    [f"(reply {key} {v})" for v in answers])

        start = (tuple(sorted(sends)), tuple(sorted(receivers)), ())
        pending, states, outcomes = [start], set(), []
        while pending:
            state = pending.pop()
            if state in states:
                continue
            states.add(state)
            left, right, answers = state
            if not left or not right:
                outcomes.append(display(*state))
            for i, x in enumerate(left):
                for j, k in enumerate(right):
                    extra = continuations[k][1].format(x)
                    pending.append((left[:i] + left[i+1:], right[:j] + right[j+1:],
                                    tuple(sorted((*answers, extra)))))
        return display(*start), len(states), outcomes

    for trial in range(count):
        declarations = ("(step one)(space multiset)(observe outcomes)(budget 3000000)\n"
                        "(transform interact (take (send $place $value) (receive (a. (@apply $k a)) $place))"
                        " (read (allowed)) (make (reply $place (@apply $k $value))))\n")
        flags = ["(allowed)"] * random.choice([1, 2])
        initial = flags.copy()
        local = []
        size = 1
        shapes = [(1, 1), random.choice([(2, 1), (1, 2)])]
        shapes += [random.choice([(2, 2), (1, 1), (0, 1), (1, 0), (1, 2)]) for _ in range(trial % 3)]
        for i, (n, m) in enumerate(shapes):
            channel_id = f"(route {i})" if (trial+i) % 3 == 0 else f"k{i}"
            begin, visited, finals = channel(channel_id, random.choices("ab", k=n),
                                             random.choices(list(continuations), k=m))
            initial.extend(begin)
            local.append(finals)
            size *= visited
        random.shuffle(initial)
        expected = ["(outcome " + " ".join(sorted(flags + sum(parts, []))) + ")" for parts in product(*local)]
        yield declarations + "\n".join(initial), size, sorted(expected)
