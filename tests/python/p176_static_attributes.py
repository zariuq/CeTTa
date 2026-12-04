def deco(c): return c
class A:
    def f(self):
        self.x = 1
        self.y
        del self.z
        self.w += 1
        (self.v, a) = (1, 2)
        self.u: int = 3
        [self.t] = [4]
        for self.s in (): pass
        with open("/dev/null") as self.r: pass
        def g(): self.q = 1
        class Inner:
            def h(self): self.p = 1
        lam = lambda: setattr(self, "o", 1)
    def k(this): this.n = 1
    def m(self, other): other.mm = 1
    self = None
    @staticmethod
    def st(self): self.st_attr = 1
print(A.__static_attributes__, A.__firstlineno__)
@deco
class B:
    pass
print(B.__static_attributes__, B.__firstlineno__, sorted(B.__dict__))
class Outer:
    def meth(self):
        class In:
            self.in_body = 1
        return In
print(Outer.__static_attributes__)

class S: pass
self = S()
class P:
    self = S()
    self.body_level = 1
    g1 = [0 for self.lc in ()]
    g2 = list(0 for self.ge in ())
    class Q:
        self = S()
        self.q_body = 1
        g3 = list(0 for self.q_ge in ())
        def m(self): self.q_m = 1
        class Q2:
            self = S()
            self.q2_body = 1
    def f(self):
        class R:
            self.r_body = 1
            class R2:
                self.r2_body = 1
            def rm(self): self.rm_m = 1
        def gen[T](self): self.gen_m = 1
        return R
print(P.__static_attributes__)
print(P.Q.__static_attributes__, P.Q.Q2.__static_attributes__)
R = P().f()
print(R.__static_attributes__, R.R2.__static_attributes__)
