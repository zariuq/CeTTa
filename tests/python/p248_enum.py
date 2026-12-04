# enum, CPython's own module: Enum, IntEnum, StrEnum, Flag, IntFlag, auto,
# unique, member lookup, iteration, aliases, boundaries and reprs.
import enum
from enum import Enum, IntEnum, StrEnum, Flag, IntFlag, auto, unique


class Color(Enum):
    RED = 1
    GREEN = 2
    BLUE = 3
    CRIMSON = 1


class Num(IntEnum):
    ONE = 1
    TWO = 2


class Tone(StrEnum):
    LOW = auto()
    HIGH = auto()


class Perm(Flag):
    R = 4
    W = 2
    X = 1


class Mode(IntFlag):
    A = 1
    B = 2


print(Color.RED, repr(Color.RED), Color.RED.name, Color.RED.value, Color(2), Color["BLUE"])
print(list(Color), len(Color), Color.CRIMSON is Color.RED, Color.__members__.keys())
print(Num.ONE + 1, Num.TWO * 3, Num(2), repr(Num.ONE), Num.ONE == 1, sorted([Num.TWO, Num.ONE]))
print(Tone.LOW, repr(Tone.HIGH), Tone.LOW.upper(), Tone("high"))
print(Perm.R | Perm.W, repr(Perm.R | Perm.X), Perm(7), Perm.R in (Perm.R | Perm.W), list(Perm(6)))
print(Mode.A | Mode.B, Mode(3), Mode.A | 4, repr(Mode(0)))
print(isinstance(Color.RED, Color), type(Color.RED), Color.RED in Color)
for bad in (lambda: Color(9), lambda: Color["PURPLE"], lambda: Perm(8)):
    try:
        bad()
    except (ValueError, KeyError) as e:
        print(type(e).__name__, e)
try:
    @unique
    class Dup(Enum):
        A = 1
        B = 1
except ValueError as e:
    print("ValueError", e)


class Planet(Enum):
    MERCURY = (3.303e+23, 2.4397e6)
    EARTH = (5.976e+24, 6.37814e6)

    def __init__(self, mass, radius):
        self.mass = mass
        self.radius = radius

    @property
    def gravity(self):
        return 6.673e-11 * self.mass / (self.radius * self.radius)


print(Planet.EARTH.mass, round(Planet.EARTH.gravity, 3), Planet.MERCURY.value)
print(enum.FlagBoundary.STRICT, enum.EnumCheck.UNIQUE, enum.ReprEnum)
Animal = Enum("Animal", "ANT BEE CAT")
print(list(Animal), Animal.BEE.value)
print(Color.RED.__class__.__mro__)
