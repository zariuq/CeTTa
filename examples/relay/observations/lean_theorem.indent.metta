# Give the program a Lean export with --relay-input source FILE.
import-as!(&self, lib_lean, lean)

def inspect($file):
    let $theory = lean:theory(standard) in
        case lean:load-file($theory, $file):
            Checked{Root{$name}, $statement, $proof, $count, $basis} =>
                let $item = lean:theorem($theory, $name) in
                    Lean(lean:kind($item), lean:name($item), $statement, $proof, $basis)
            $other => $other

inspect(&source)
