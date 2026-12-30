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

# So far we know how to correct a reading of 8.
def calibrate(8):
    9

report :: Nat -> Atom
def report($value):
    reading($value)
def report($value):
    audit($value)

report(calibrate(8))
# The caller has a contract, but calibrate has no declared result yet.
bind!(&job, work:live(
    let* $_ = add-atom(&self, started),
         $known = calibrate(8),
         $held = calibrate(3),
         $out = report(calibrate(5)) in
        Samples($known, $held, $out)))
take(&job, 4)

# Adding a different conversion leaves the job at the same step.
bind!(&front, work:view(&job))
def fahrenheit($c):
    $c * 9 / 5 + 32
take(&job, 4)
&front == work:view(&job)

# This one changes calibrate, but leaves all three observations intact.
def calibrate(1):
    2
take(&job, 4)

calibrate :: Nat -> Nat
take(&job, 4)
count(reify([yes for started in &self]))
type:check(calibrate(5), Nat)

def calibrate(5):
    6

report(calibrate(5))
