Colour :: Inductive{0, Sort{0}, Constructors{red{Colour}, blue{Colour}}}
points :: Colour -> Nat
def points(red):
    2
def points(blue):
    3

Tree :: Inductive{0, Sort{0}, Constructors{leaf{Pi{c, Colour, Tree}}, fork{Pi{l, Tree, Pi{r, Tree, Tree}}}}}
score :: Tree -> Nat
def score(leaf{$c}):
    points($c)
def score(fork{$l, $r}):
    score($l) + score($r)

score(fork(leaf(blue), leaf(red)))
type:infer(score(fork(leaf(blue), leaf(red))))
let Elaborated{$T, $p} = type:elaborate(score(fork(leaf(blue), leaf(red)))) in type:normal($p)

broken :: Colour -> Nat
def broken(red):
    2
def broken(blue):
    True
broken(red)
type:infer(broken(red))
