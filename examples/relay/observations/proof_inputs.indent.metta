import!(&self, develop, [by-term, by-cases])
import!(&self, identity, [sym, trans])

# Go from x to y and back.
by-term(&self, @circle(
    [A(Sort(0)), [x, y, `:`, A], p(Id(A, x, y))],
    Id(A, x, x),
    Ref(trans, p, Ref(sym, p))))
type:normal(Ref(circle, Nat, zero, zero, Refl(zero)))
car-atom(type:check(Ref(circle),
    Pi(A, Sort(0), Pi(x, A, Pi(y, A, Pi(p, Id(A, x, y), Id(A, x, x)))))))

# Repeating p would require its endpoints to agree.
car-atom(by-term(&self, @repeat-path(
    [A(Sort(0)), [x, y, `:`, A], p(Id(A, x, y))],
    Id(A, x, x),
    Ref(trans, p, p))))
car-atom(type:infer(Ref(repeat-path)))

by-cases(&self, @choose(
    [[a, b, `:`, Nat], i(Nat)], i, Nat,
    [zero([], a), succ([n, ih], b)]))
type:normal(Ref(choose, 3, 4, 0))
type:normal(Ref(choose, 3, 4, 1))
