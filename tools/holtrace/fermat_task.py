"""Construct the requested theorem, vocabulary and axiom bounds with no trace input.

The statement is specified in FLT/fermat_last_theorem.ml from
hol-light-family/Fermat 65219203458bc475f762099ebee7ca2dec060843.
The declarations follow bool.ml, class.ml, pair.ml, nums.ml and arith.ml
at jrh13/hol-light 18bf208633d206f69a63d7691630ed5ade0626fb.
"""

from term import A, B, IND, N, Sort, Y, arr, c, eq, lam, var, write_task

entries = []


def definition(n, value):
    entries.append(("DEF", n, value.typ, value))
    return c(n, value.typ)


def quantify(op, bindings, body):
    for x in reversed(bindings):
        body = c(op, arr(arr(x.typ, B), B))(lam(x, body))
    return body


def allof(*args):
    return quantify("!", args[:-1], args[-1])


def exists(*args):
    return quantify("?", args[:-1], args[-1])


def select(x, body):
    return c("@", arr(arr(x.typ, B), x.typ))(lam(x, body))


# Primitive types and choice supplied outside the term-level definitions.
entries.append(("BASIC", "ind", 0))
entries.append(("CONST", "@", arr(arr(A, B), A)))
p, q, r = (var(s, B) for s in ("p", "q", "r"))
f = var("f", arr(B, B, B))
a = var("a", A)
P = var("Condition", arr(A, B))
truth = definition("T", eq(lam(p, p), lam(p, p)))
conj = definition("/\\", lam(p, q, eq(lam(f, f(p, q)), lam(f, f(truth, truth)))))
imp = definition("==>", lam(p, q, eq(conj(p, q), p)))
definition("!", lam(P, eq(P, lam(a, truth))))
definition("?", lam(P, allof(q, imp(allof(a, imp(P(a), q)), q))))
disj = definition("\\/", lam(p, q, allof(r, imp(imp(p, r), imp(imp(q, r), r)))))
false = definition("F", allof(p, p))
neg = definition("~", lam(p, imp(p, false)))


def prod(x, y):
    return Sort("prod", (x, y))


def pair(x, y):
    return c(",", arr(x.typ, y.typ, prod(x.typ, y.typ)))(x, y)


x = var("x", A)
y = var("y", Y)
b = var("b", Y)
mkpair = definition("mk_pair", lam(x, y, a, b, conj(eq(a, x), eq(b, y))))
reprT = arr(A, Y, B)
rep = var("pair", reprT)
predicate = lam(rep, exists(a, b, eq(rep, mkpair(a, b))))
entries.append(
    (
        "TYPE",
        "prod",
        2,
        "ABS_prod",
        "REP_prod",
        arr(reprT, prod(A, Y)),
        arr(prod(A, Y), reprT),
        predicate,
    )
)
absp = c("ABS_prod", arr(reprT, prod(A, Y)))
definition(",", lam(x, y, absp(mkpair(x, y))))

# The functions supporting the infinity axiom are polymorphic.
k = var("k", arr(A, Y))
u, v = var("u", A), var("v", A)
definition("ONE_ONE", lam(k, allof(u, v, imp(eq(k(u), k(v)), eq(u, v)))))
definition("ONTO", lam(k, allof(b, exists(a, eq(b, k(a))))))

funI = arr(IND, IND)
g = var("next", funI)
z = var("zero", IND)
i, j = var("i", IND), var("j", IND)


def successor_properties(g, z):
    return conj(allof(i, j, eq(eq(g(i), g(j)), eq(i, j))), allof(i, neg(eq(g(i), z))))


nextI = definition("IND_SUC", select(g, exists(z, successor_properties(g, z))))
origin = definition("IND_0", select(z, successor_properties(nextI, z)))
# The generated least closed predicate, in the single-premise form of the
# inductive definition package.
predicate = var("closed", arr(IND, B))
point = var("point", IND)
step = disj(eq(point, origin), exists(i, conj(eq(point, nextI(i)), predicate(i))))
closed = allof(point, imp(step, predicate(point)))
numrep = definition("NUM_REP", lam(point, allof(predicate, imp(closed, predicate(point)))))
entries.append(("TYPE", "num", 0, "mk_num", "dest_num", arr(IND, N), arr(N, IND), numrep))
wrap = c("mk_num", arr(IND, N))
unwrap = c("dest_num", arr(N, IND))
zero_raw = definition("_0", wrap(origin))
m, n = var("m", N), var("n", N)
succ = definition("SUC", lam(n, wrap(nextI(unwrap(n)))))
numeral = definition("NUMERAL", lam(n, n))
zero = numeral(zero_raw)
dbl = var("double", arr(N, N))
bit0 = definition(
    "BIT0", select(dbl, conj(eq(dbl(zero), zero), allof(n, eq(dbl(succ(n)), succ(succ(dbl(n)))))))
)
bit1 = definition("BIT1", lam(n, succ(bit0(n))))


def number(k):
    def raw(i):
        if not i:
            return zero_raw
        return (bit1 if i % 2 else bit0)(raw(i // 2))

    return numeral(raw(k))


# A recursive specification is selected once at the code of its operator
# name. Different names have different tags, including the nested pair in EXP.
def specify(symbol, rangeType, clauses):
    digits = [number(i) for i in symbol.encode("ascii")]
    tag = digits.pop()
    while digits:
        tag = pair(digits.pop(), tag)
    equation = var("equation", arr(tag.typ, N, N, rangeType))
    i = var("index", tag.typ)
    return definition(symbol, select(equation, allof(i, clauses(equation(i))))(tag))


plus = specify(
    "+",
    N,
    lambda f: conj(allof(n, eq(f(zero, n), n)), allof(m, n, eq(f(succ(m), n), succ(f(m, n))))),
)
mul = specify(
    "*",
    N,
    lambda f: conj(
        allof(n, eq(f(zero, n), zero)), allof(m, n, eq(f(succ(m), n), plus(f(m, n), n)))
    ),
)
power = specify(
    "EXP",
    N,
    lambda f: conj(
        allof(m, eq(f(m, zero), number(1))), allof(m, n, eq(f(m, succ(n)), mul(m, f(m, n))))
    ),
)
le = specify(
    "<=",
    B,
    lambda f: conj(
        allof(m, eq(f(m, zero), eq(m, zero))),
        allof(m, n, eq(f(m, succ(n)), disj(eq(m, succ(n)), f(m, n)))),
    ),
)

entries.append(("AX", "ETA", allof(k, eq(lam(a, k(a)), k))))
choice = c("@", arr(arr(A, B), A))
entries.append(("AX", "SELECT", allof(P, a, imp(P(a), P(choice(P))))))
inj = c("ONE_ONE", arr(funI, B))
onto = c("ONTO", arr(funI, B))
entries.append(("AX", "INFINITY", exists(g, conj(inj(g), neg(onto(g))))))

x, y, z = (var(s, N) for s in ("first", "second", "third"))
condition = conj(le(number(3), n), conj(neg(eq(x, zero)), conj(neg(eq(y, zero)), neg(eq(z, zero)))))
equation = eq(plus(power(x, n), power(y, n)), power(z, n))
goal = allof(n, x, y, z, imp(condition, neg(equation)))
entries.append(("GOAL", "FERMAT_LAST_THEOREM", goal))
assert sum(1 for line in entries if line[0] == "DEF") == 24
assert sum(1 for line in entries if line[0] == "TYPE") == 2
assert len(set((row[0], row[1]) for row in entries)) == len(entries)
write_task("reference/fermat.task", entries)
