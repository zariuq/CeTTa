include("observations/queens_roundtrip.metta")
import!(&self, develop, [by-term])

# Every size, every board. The proof gives both directions.
by-term(&self, @queens-theorem(
    [n(Nat), ys(Board)],
    Ref(Iff, Ref(Reaches, n, ys), Ref(Solution, n, ys)),
    Pair(Ref(sound-board, n, ys), Ref(complete-board, n, ys))))

# Check the same proof at the type read from the live clauses.
def check-queens(Search{$menu, $guard, $push}):
    car-atom(type:check(Ref(queens-theorem),
        Pi(n, Nat, Pi(ys, Board,
            Ref(Iff, Ref(Runs, Nat, Board, App($menu, n), $guard, $push, n, nil, ys),
                     Ref(Solution, n, ys))))))

bind!(&original, search-source(&self))
Universal(check-queens(&original))
board-theorem(&original)
verify-search(&original)
Correspondence(roundtrip(&original))
TwoQueens(count(reify(place(2, 2, nil))))

# Apply completeness to the legal board, then compute the first move.
def reconstruct(Search{$menu, $guard, $push}, $n, $ys):
    let* $path = route(columns($n), nil, $ys, positions($n, $ys, [])),
        $legal = @Ref{route-legal, Ref{standard-columns, $n}, $n, $ys, $path},
        $run = @App{Snd{Ref{queens-theorem, $n, $ys}}, $legal},
        $judged = type:check($run,
        Ref(Runs, Nat, Board, App($menu, $n), $guard, $push, $n, nil, $ys)) in
        case $judged:
            Checked{$_} => if $n == 0:
                EmptyBoard
            else:
                let Normal{Nat, $first} = type:normal(Fst($run)) in
                    Placement($ys, First($first))
            $bad => car-atom($bad)

reconstruct(&original, 0, nil)
let $ys = place(4, 4, nil) in reconstruct(&original, 4, $ys)
reconstruct(&original, 2, cell(1, cell(2, nil)))
let $ys = place(1, 4, cell(2, nil)) in Extended($ys, Original(undo(1, $ys)))
