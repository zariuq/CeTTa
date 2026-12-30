# Return the ordinary board beside the verdict for its own route.
include("queens.metta")
include("observations/queens_routes.metta")

def checked-queens($n):
    let $board = place($n, $n, nil) in
        Solution($board, review($n, $board))

checked-queens(8)
