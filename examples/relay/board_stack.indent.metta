# The newest row comes first.
include("observations/queens_routes.metta")
import!(&self, develop, [develop])

previous :: Board -> Board
def previous(nil):
    nil
def previous(cell{$x, $xs}):
    $xs

undo :: Nat -> Board -> Board
def undo(zero, $xs):
    $xs
def undo(succ{$k}, $xs):
    previous(undo($k, $xs))

height :: Board -> Nat
def height(nil):
    zero
def height(cell{$x, $xs}):
    succ(height($xs))

stack :: Board -> Board -> Board
def stack(nil, $ys):
    $ys
def stack(cell{$x, $xs}, $ys):
    cell($x, stack($xs, $ys))

# The first induction proves the lemma needed by the second.
develop(&self,
    @[known{Nat}, known{Board}, existing{previous}, existing{undo},
      existing{height}, existing{stack},
      theorem{undo-cell, [k, x, `:`, Nat], [ys, `:`, Board],
        previous(undo(k, cell(x, ys))) == undo(k, ys), induction{k}},
      theorem{undo-stack, [xs, ys, `:`, Board],
        undo(height(xs), stack(xs, ys)) == ys, induction{xs}, using{undo-cell}}])

car-atom(type:check(Ref(undo-stack),
    Pi(xs, Board, Pi(ys, Board, Id(Board, undo(height(xs), stack(xs, ys)), ys)))))
let $b = cell(3, cell(1, nil)) in undo(height($b), stack($b, cell(2, nil)))
