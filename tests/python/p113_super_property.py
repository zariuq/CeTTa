class Base:
    def __init__(self, v):
        self.v = v
    def describe(self):
        return "Base(" + str(self.v) + ")"
class Child(Base):
    def __init__(self, v, w):
        super().__init__(v)
        self.w = w
    def describe(self):
        return "Child[" + super().describe() + ", " + str(self.w) + "]"
class Grand(Child):
    def describe(self):
        return "Grand<" + super().describe() + ">"
print(Grand(1, 2).describe(), Child(3, 4).w)
class Temp:
    def __init__(self):
        self._c = 0
    @property
    def celsius(self):
        "degrees"
        return self._c
    @celsius.setter
    def celsius(self, v):
        if v < -273:
            raise ValueError("too cold")
        self._c = v
    @property
    def fahrenheit(self):
        return self._c * 9 // 5 + 32
t = Temp()
t.celsius = 100
print(t.celsius, t.fahrenheit, type(Temp.celsius).__name__)
try:
    t.fahrenheit = 5
except AttributeError as e:
    print("AttributeError:", e)
try:
    t.celsius = -300
except ValueError as e:
    print("ValueError:", e)
class D:
    m = lambda self: super()
print(type(D().m()).__name__)
