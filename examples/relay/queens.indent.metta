# Each answer lists the columns, starting at the last row placed.
def pick($n):
    $n
def pick($n):
    if $n > 1:
        pick($n - 1)
    else:
        empty()

def safe($q, $d, nil):
    True
def safe($q, $d, cell{$r, $rest}):
    if $q == $r or $q == $r + $d or $q == $r - $d:
        False
    else:
        safe($q, $d + 1, $rest)

def place($k, $n, $qs):
    if $k == 0:
        $qs
    else:
        let $q = pick($n) in
            if safe($q, 1, $qs):
                place($k - 1, $n, cell($q, $qs))
            else:
                empty()

place(8, 8, nil)
