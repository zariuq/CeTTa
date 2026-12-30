# Observe a finite, terminating relation. Alias names the same position as Pair.
import!(&self, oslf)
import!(&self, str)

def smaller(Stop):
    empty()
def smaller(Once):
    Stop
def smaller(Pair):
    Stop
def smaller(Pair):
    Once
atom `=e`{Pair, Alias}

# Only names in the declared domain can appear in the generated rules.
def vertex($x):
    case $x:
        Stop => "Stop"
        Once => "Once"
        Pair => "Pair"
        $other => Unknown

def edge($start, Rows{$before, $i}, $answer):
    let $name = vertex($answer) in
        if $before == Unknown or $name == Unknown:
            Rows(Unknown, $i)
        else:
            Rows(format-args("{}R{}_{}: {} ~> {}; ",
                             [$before, $start, $i, $start, $name]), $i + 1)

def arrows($start, $answers):
    let Rows{$text, $count} = foldl-atom($answers, Rows("", 0), $rows, $answer,
                                           edge($start, $rows, $answer)) in $text

def view():
    let* $zero = collapse(smaller(Stop)),
         $one = collapse(smaller(Once)),
         $two = collapse(smaller(Alias)),
         $a = arrows("Stop", $zero),
         $b = arrows("Once", $one),
         $c = arrows("Pair", $two) in
        if $a == Unknown or ($b == Unknown or $c == Unknown):
            Unknown
        else:
            str:concat("Module M { Theory T { Types { K; } Terms { K ::= \"Stop\" | \"Once\" | \"Pair\"; } Rewrites { ",
                str:concat(format-args("{}{}{}", [$a, $b, $c]), "} } theory T }"))

def ask():
    let* $graph = view(),
         $zero = "(box bot)",
         $one = format-args("(and (dia {}) (box {}))", [$zero, $zero]),
         $two = format-args("(and (and (dia {}) (dia {})) (box (or {} {})))",
                            [$zero, $one, $zero, $one]) in
        if $graph == Unknown:
            Outside
        else:
            let $proof = oslf:evidence($graph, "", $two, "Pair", 4, []) in
                oslf:replay($graph, "", $two, "Pair", $proof, [])

ask()
add-atom(&self, `=`(smaller(Pair), Pair))
ask()
remove-atom(&self, `=`(smaller(Pair), Pair))
ask()
add-atom(&self, `=`(smaller(Pair), New))
ask()
