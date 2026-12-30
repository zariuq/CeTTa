# Two lists can have the same length and different elements.
include("list_views.metta")
import-as!(&self, numerals, nat)

bind!(&rows, @[Cons{1, Cons{2, Nil}}, Cons{2, Cons{1, Nil}}, Nil, Cons{1, Cons{2, Nil}}, Nil])

def display($value):
    case $value:
        Nil => []
        Cons{$head, $tail} => cons-atom(nat:read($head), display($tail))
        $n => nat:read($n)

# Replay each proof against the original question outside the batch.
def replay($view, [$how, $x, $value, $proof]):
    let $claim = math:row-claim($view, $x, $value) in
        Result($how, display($value), car-atom(type:check($proof, $claim)))

def ask($view, $law):
    let Batch{$mode, $answers} = math:batch(&m, $view, $law, &rows) in
        Report($mode, map-atom($answers, $row, replay($view, $row)))

ask(&width-view, NoProof)
ask(&width-view, &width-law)
ask(&lossy, &width-law)
ask(&exact, &exact-law)
