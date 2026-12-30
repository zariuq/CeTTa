def twice($x):
    $x * 2

# 1. Wrong name (typo)
twise(21)

# 2. One argument too many
twice(21, 99)

# 3. Missing imports (relay:length and region:freeze)
length(cons(1, cons(2, nil)))
region:freeze()

# 4. Unexpectedly auto-imported builtin with reversed argument order
str:split("hello world", " ")

# 5. By contrast, type:check DOES report a rejection
type:check(True, Nat)
