; Print an Arena patch for C support and the native CeTTa checker.
; Add --with-derived before ARENA for a second entry from the same revision.
;
;   cetta --no-results --lang petta tools/lean_arena/prepare.metta ARENA --local SUBDIR
;   cetta --no-results --lang petta tools/lean_arena/prepare.metta ARENA --ref BRANCH --rev COMMIT

!(import! &self fs)
!(import! &self json)
!(import! &self str)
!(import! &self system)

(= (die $code $msg) (let $_ (system:write stderr (str:concat $msg "\n")) (system:exit $code)))
(= (usage) (die 3 "usage: prepare.metta [--with-derived] ARENA (--local SUBDIR | --ref BRANCH --rev COMMIT)"))
(= (text $ps) (str:join "" (map-atom $ps $p (if (== (get-type $p) Number) (str:number->string $p) (str:concat $p "")))))
(= (join $dir $rel) (if (str:ends-with $dir "/") (str:concat $dir $rel) (text ($dir "/" $rel))))
(= (read-file $p)
   (if (not (fs:exists $p)) (die 1 (str:concat "missing file: " $p))
       (let $t (fs:read-text $p) (if (== (get-type $t) String) $t (die 1 (str:concat "cannot read: " $p))))))

; Slice lines [lo, hi) from an expression tuple in O(hi - lo) using index-atom.
(= (slice-at $xs $i $hi) (if (>= $i $hi) () (cons (index-atom $xs $i) (slice-at $xs (+ $i 1) $hi))))
(= (prefixed $p $ls) (str:join "" (map-atom $ls $l (text ($p $l "\n")))))
(= (rng $a $b) (let $n (- $b $a) (if (== $n 1) (text ((+ $a 1))) (text ((if (== $n 0) $a (+ $a 1)) "," $n)))))

(= (diff-new $name $body)
   (let* (($ls (str:split "\n" (if (str:ends-with $body "\n") (str:byte-slice $body 0 (- (str:byte-length $body) 1)) $body)))
          ($n (size-atom $ls)))
     (text ("--- /dev/null\n+++ b/" $name "\n@@ -0,0 +" (rng 0 $n) " @@\n" (prefixed "+" $ls)))))

; Single-line replacement or insertion at the unique occurrence of $needle (n=3 context).
(= (diff-at $name $content $needle $insert $replacement)
   (let $parts (str:split $needle $content)
     (if (!= (size-atom $parts) 2) (die 1 "review changed Arena language registry")
         (let* ((($pre $post) $parts) ($bl (str:split "\n" (if $insert (str:concat $pre $needle) $pre))) ($al (str:split "\n" $post))
                ($idx (- (size-atom $bl) 1)) ($an (size-atom $al))
                ($aend (if (and (> $an 0) (== (index-atom $al (- $an 1)) "")) (- $an 1) $an))
                ($lo (max 0 (- $idx 3))) ($before (slice-at $bl $lo $idx))
                ($after-from (if $insert 0 1)) ($after-to (min $aend (+ $after-from 3)))
                ($after (slice-at $al $after-from $after-to))
                ($r-old (rng $lo (+ $idx (+ (if $insert 0 1) (size-atom $after)))))
                ($r-new (rng $lo (+ $idx (+ 1 (size-atom $after)))))
                ($old-line (text ((index-atom $bl $idx) $needle (index-atom $al 0))))
                ($mid (if $insert (text ("+" $replacement "\n"))
                          (text ("-" $old-line "\n+" (index-atom $bl $idx) $replacement (index-atom $al 0) "\n")))))
           (text ("--- a/" $name "\n+++ b/" $name "\n@@ -" $r-old " +" $r-new " @@\n"
                  (prefixed " " $before) $mid (prefixed " " $after)))))))

; Parse CLI arguments.
(= (parse-args $argv $a $l $rf $rv)
   (case $argv
     ((() ($a $l $rf $rv))
      ((cons "--local" (cons $v $m)) (if (and (== $l none) (== $rv none)) (parse-args $m $a $v $rf $rv) (usage)))
      ((cons "--ref" (cons $v $m)) (if (== $rf none) (parse-args $m $a $l $v $rv) (usage)))
      ((cons "--rev" (cons $v $m)) (if (and (== $rv none) (== $l none)) (parse-args $m $a $l $rf $v) (usage)))
      ((cons $t $m) (if (or (str:starts-with $t "-") (!= $a none)) (usage) (parse-args $m $t $l $rf $rv))))))

(= (valid-local $s)
   (and (> (str:byte-length $s) 0) (and (str:is-initial-in alnum $s)
        (== (str:trim-chars "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_.-" "both" $s) ""))))
(= (valid-rev $s)
   (and (== (str:byte-length $s) 40) (and (str:is-all-in xdigit $s) (== $s (str:case-map "lower" $s)))))
(= (q $s) (text ("\"" (str:escape json $s) "\"")))

(= (language-patch $arena)
   (let* (($schema (read-file (join $arena "schemas/checker.json")))
          ($table (read-file (join $arena "lka.py")))
          ((JsonArray $langs) (json:get (json:get (json:get (json:parse $schema) "properties") "language") "enum"))
          ($has-c (not (== (collapse (let "c" (superpose $langs) true)) ())))
          ($c-rows (- (size-atom (str:split "\"c\": (\"C\"," $table)) 1)))
     (if $has-c (if (== $c-rows 0) (die 1 "inconsistent language registry") "")
         (let* (($_1 (if (== $c-rows 0) true (die 1 "review changed Arena language registry")))
                ($_2 (if (fs:exists (join $arena "templates/static/lang/c.svg")) (die 1 "review existing C logo") true))
                ($d1 (diff-at "schemas/checker.json" $schema "\"aver\", \"cobol\"" false "\"aver\", \"c\", \"cobol\""))
                ($d2 (diff-at "lka.py" $table "    \"aver\": (\"Aver\", \"aver.svg\"),\n" true "    \"c\": (\"C\", \"c.svg\"),"))
                ($d3 (diff-new "templates/static/lang/c.svg" (read-file (join (system:entry-directory) "c.svg")))))
           (text ($d1 $d2 $d3))))))

(= (checker-patch $arena $source)
   (let* (($_ (if (fs:exists (join $arena "checkers/cetta.yaml")) (die 1 "CeTTa entry already exists") true))
          ($yaml (text ("language: c\n"
                        "description: |\n"
                        "  [CeTTa](https://github.com/zariuq/CeTTa/tree/lean-arena) checks Lean 4\n"
                        "  exports with a native C kernel. Up to eight workers check independent\n"
                        "  declarations in parallel against a read-only prefix of the environment.\n"
                        "  The kernel reconstructs recursor rules from inductive declarations.\n"
                        "\n"
                        "  This entry accepts export formats 3.1.0 and 3.2.0. It permits additional\n"
                        "  axioms declared in the file and checks the standard statements of\n"
                        "  `propext`, `Quot.sound` and `Classical.choice`. The\n"
                        "  [proof guide](https://github.com/zariuq/CeTTa/blob/lean-arena/docs/proofs/README.md)\n"
                        "  includes a small example and instructions for exporting MM0 proofs.\n"
                        "\n"
                        "  CeTTa is written by AI agents (Claude, Gemini, Codex and Kimi) under\n"
                        "  human guidance.\n"
                        "threads: 8\n"
                        $source
                        "build: make -j4 cetta-lean\n"
                        "run: ./cetta-lean --profile open -j 8 \"$IN\"\n"))))
     (diff-new "checkers/cetta.yaml" $yaml)))

; $tree is what the link to the definition shows: the same revision, or the branch.
(= (derived-patch $arena $source $tree)
   (let* (($file "checkers/cetta-derived.yaml")
          ($_ (if (fs:exists (join $arena $file)) (die 1 "the entry cetta-derived already exists") true))
          ($yaml (text ("language: c\n"
                        "description: |\n"
                        "  This checker is derived from a\n"
                        "  [definition of Lean's typing and computation rules](https://github.com/zariuq/CeTTa/tree/" $tree "/langdef/lean).\n"
                        "  CeTTa compiles the definition into a program of its Transform calculus.\n"
                        "  A MeTTa driver reads the export and submits each declaration to that\n"
                        "  program. The native Lean kernel is never called.\n"
                        "\n"
                        "  [Change one inference](https://github.com/zariuq/CeTTa/blob/" $tree "/docs/proofs/definition/README.md)\n"
                        "  to see how it affects two proofs. This entry uses the same open axiom\n"
                        "  policy as `cetta`. It can return an undecided result when search\n"
                        "  cannot establish a verdict.\n"
                        "\n"
                        "  The configuration skips eight libraries and `perf/grind-ring-5`\n"
                        "  because we expect them to exceed the Arena time limits.\n"
                        "\n"
                        "  CeTTa is written by AI agents (Claude, Gemini, Codex and Kimi) under\n"
                        "  human guidance.\n"
                        $source
                        "build: make -j4 BUILD=core ENABLE_LIB_PROLOG=0 ENABLE_HTTP=0 cetta runtime/checkers/lean.inferences.tcalc\n"
                        "run: |\n"
                        "  rc=0\n"
                        "  result=$(./cetta --no-results --lang petta tools/check_lean_export.metta --reader json --compact-input --policy open runtime/checkers/lean.inferences.tcalc \"$IN\") || rc=$?\n"
                        "  printf '%s\\n' \"$result\"\n"
                        "  case \"$rc:$result\" in\n"
                        "    '0:(Checked (Stated '*|'1:(Checked (Invalid '*|'2:(Checked (Undecided '*|'2:(Checked (Declined '*) exit \"$rc\" ;;\n"
                        "    *) exit 3 ;;\n"
                        "  esac\n"
                        "declines:\n"
                        "  # expected to exceed the time limits\n"
                        "  - cedar\n"
                        "  - con-leche\n"
                        "  - cslib\n"
                        "  - init\n"
                        "  - mathlib\n"
                        "  - navier-stokes-euler\n"
                        "  - perf/grind-ring-5\n"
                        "  - reachability\n"
                        "  - std\n"))))
     (diff-new $file $yaml)))

(= (entries $argv $both)
   (let* ((($arena $local $ref $rev) (parse-args $argv none none none none))
          ($_a (if (or (== $arena none) (and (== $local none) (== $rev none))) (usage) true))
          ($src (if (!= $local none)
                    (if (or (!= $ref none) (not (valid-local $local))) (usage) (text ("dir: " (q $local) "\n")))
                    (if (or (== $ref none) (not (valid-rev $rev))) (usage)
                        (text ("url: https://github.com/zariuq/CeTTa.git\nref: " (q $ref) "\nrev: \"" $rev "\"\n")))))
          ($extra (if $both (derived-patch $arena $src (if (== $rev none) "lean-arena" $rev)) ""))
          ($_out (system:write stdout (text ((language-patch $arena) (checker-patch $arena $src) $extra)))))
     (system:exit 0)))

!(case (map-atom (system:args) $x (text ($x)))
   (((cons "--with-derived" $more) (entries $more true))
    ($args (entries $args false))))
