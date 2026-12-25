"""An inventory-specific plan must preserve answers AND residual bags."""
from itertools import product

from check_sessions import PROJECT, SETUP, answers, emit, fact, nat, options


def compare(r, p, menu, stocks):
    query = PROJECT.replace("(outcome:compile task $session)",
                            "(live-request &basis $session $facts)")
    setup = SETUP + query + f"""
!(import-as! &self mathematics math)
!(import! &self live)
!(bind! &ss (station (quote {emit(p)}) (quote {options(menu)})))
!(bind! &basis (math:freeze))
(= (live-request $m $session $facts)
   (case (live:compile-in $m task $session $facts)
      (((AtStock $stock $plan) $plan)
       ($other $other))))
"""
    expected, forms = [], []
    for bag in stocks:
        visible = set()
        for value, rest in answers(p, bag, menu):
            if rest is not None:
                counts = [rest.count(x) for x in product(range(2), ("pass", "veto"))]
                visible.add(f"(Outcome {nat(value)} {' '.join(map(str, counts))})")
        expected.append(sorted(visible) or "NoLivePath")
        facts = " ".join(map(fact, bag))
        forms.append(f"!(summarize &ss (quote ((Start task) {facts})))")
    r.check(setup + "\n".join(forms), *expected, args=("--quiet",))


def live_paths(r):
    menu = "pass", "veto"
    stocks = [[(0, v) for v, n in zip(menu, ns) for _ in range(n)]
              for ns in product(range(3), repeat=2)]
    for first, last in product(("look", "spend"), repeat=2):
        second = last, 0, 0, 1
        compare(r, (first, 0, second, second), menu, stocks)
    # The answer is the same in both cases. Spending different
    # tokens MUST still leave two possible residual stocks.
    compare(r, ("spend", 0, 1, 1), menu, stocks)
    compare(r, ("look", 0, 1, 1), menu, stocks)
    compare(r, ("choose", ("look", 0, 0, 1), 0), menu, stocks)
    compare(r, ("look", 0, 1, None), ("pass", "pass"), stocks)
    compare(r, ("look", 0, 1, None), (), stocks)
    compare(r, None, menu, stocks)
    compare(r, ("choose", 0, ("choose", 0, 0)), menu, [[]])
    options2 = list(product(range(2), menu))
    # A reply determines the next request.
    observe = ("look", 0, ("look", 1, 0, None), ("spend", 1, None, 1))
    for i in range(2):
        compare(r, observe, menu,
                [[k for k, live in zip(options2, flags) if live]
                 for flags in product(range(2), repeat=4) if flags[0] == i])
