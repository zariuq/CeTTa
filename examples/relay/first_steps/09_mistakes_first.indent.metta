def twice($x):
    $x * 2

# 1. Wrong name (typo)
twise(21)

# 2. One argument too many
twice(21, 99)

# 3. Missing import (calling length / str:split without importing)
length(cons(1, cons(2, nil)))
str:split("hello world", " ")
