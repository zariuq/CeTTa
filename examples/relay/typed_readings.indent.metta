warmer :: Nat -> Nat
def warmer($x):
    $x + 1

warmer(7)
type:infer(warmer(7))
type:check(warmer(7), Bool)

atom temperature{north, 8}
atom temperature{south, 5}
atom temperature{east, 8}

[$value for temperature{$place, $value} in &self]
transform &self:
    temperature{$place, $value}
yield warmer($value)
