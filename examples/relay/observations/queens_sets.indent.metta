# Sets of occupied columns, rising diagonals and falling diagonals.
# Row zero is placed first. Each answer has the newest row at the front.
import!(&self, integer)

def contains($set, $key):
    integer:and($set, integer:shift-left(1, $key)) > 0

def insert($set, $key):
    integer:or($set, integer:shift-left(1, $key))

def pick($n):
    $n
def pick($n):
    if $n > 1:
        pick($n - 1)
    else:
        empty()

def place($row, $n, $cols, $up, $down, $board):
    if $row == $n:
        $board
    else:
        let* $c = pick($n), $u = $c + $row, $d = $c - $row + $n in
            if contains($cols, $c) or contains($up, $u) or contains($down, $d):
                empty()
            else:
                place($row + 1, $n, insert($cols, $c), insert($up, $u),
                      insert($down, $d), cell($c, $board))

place(0, 8, 0, 0, 0, nil)
