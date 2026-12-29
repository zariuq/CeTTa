; The grammar cache and the ordinary module compiler use one source
; snapshot. Compare whole observations, including spans and raw text.
!(import! &self "../../lib/tcalc_gslt_transform.metta")

(= (reading:require $name $condition)
   (if $condition passed
       (let $_ (system:write stderr (format-args "Module reading failed for {}\n" ($name)))
         (system:exit 1))))

(= (reading:probe $name $parser $source $expected $count)
   (let* (($reference (langdef:parse-authored-text $parser $source))
          ((gslt:module-read $using $value) (gslt:parse-module-text $parser $source))
          ($trees (case $value
                    (((LangDef:AuthoredParseAccepted $lang $grammar $input $values) (size-atom $values))
                     ((LangDef:AuthoredParseRejected $lang $grammar $input $at $words) 0)
                     ((LangDef:AuthoredLexicalRefusedV1 $lang $grammar $input $policy $why) 0)
                     ($_ -1)))))
     (reading:require $name (and (== $using $expected) (and (== $trees $count) (== $reference $value))))))

(= (reading:names $parser $list $path $count)
   (if (== $list ()) passed
       (let* ((($name $rest) (decons-atom $list))
              ($source (str:concat "Module " (str:concat $name " { Theory Test() { Types { A; } } theory Test() }")))
              (passed (reading:probe $name $parser $source $path $count)))
         (reading:names $parser $rest $path $count))))

(= (reading:quoted-source $raw)
   (str:join "" ("Module M { Theory T() { Terms { token Test " $raw "; } } theory T() }")))

; Compare both the original spelling and the decoded code points.
(= (reading:quoted $parser $points $payload)
   (let* (($raw (str:from-codepoints $points))
          ($text (reading:quoted-source $raw))
          (passed (reading:probe literal $parser $text cesta 1))
          ((gslt:module-read cesta (LangDef:AuthoredParseAccepted $_l $_g $_s ($root)))
            (gslt:parse-module-text $parser $text))
          ((LCons $theory $_ts) (gslt:items (gslt:child $root 2)))
          ($block (gslt:child (gslt:child $theory 2) 0))
          ((LCons $row $_rows) (gslt:items (gslt:child $block 0)))
          ((LCons $item $_items) (gslt:items (gslt:child $row 1)))
          ($token (gslt:child $item 0)))
     (reading:require decoded (and (== (gslt:raw-token $token) $raw)
                                   (== (gslt:token $token) (str:from-codepoints $payload))))))

(= (reading:page $parser)
   (let* (($text "Module Paint { Theory Display() { Types { A; } Terms { Alpha . |- \"go\" : A; Next . x:A |- \"next\" x : A; } Rewrites { Advance: next go ~> go; } } theory Display() }")
          ((gslt:module-read $using $first) (gslt:parse-module-text $parser $text))
          ((Ok $tree) (written:page "memory.module" $text $first))
          ((gslt:parsed-document $module $_blocks) (gslt:decode-document $tree))
          ($answer (gslt:elaborate-entry $parser LNil "memory.module" $module "")))
     (case $answer
       (((gslt:theory-value "Display" $_) (reading:require page (== $using authored)))
        ($other (reading:require page False))))))

; A comment changes the source identity even though the productions stay
; the same. A replacement grammar can accept two distinct syntax trees.
(= (reading:reload $sample)
   (let* (($path (gslt:grammar-path))
          ($text (fs:read-text $path))
          ((Cached $_s $changed) (gslt:grammar-reload $path (str:concat $text "\n-- changed") "ModuleFile" parser "bad"))
          (passed (reading:probe invalidated $changed $sample authored 1))
          ($other "entrypoints ModuleFile; Odd . ModuleFile ::= Ident ; Even . ModuleFile ::= Ident ;")
          ((Cached $_t $replacement) (gslt:grammar-reload $path $other "ModuleFile" parser "bad"))
          (passed (reading:probe replaced $replacement "x" authored 2))
          ((gslt:parser $restored) (gslt:module-parser))
          (passed (reading:probe restored $restored $sample cesta 1))
          ($_closed (langdef:close-authored-parser $restored)))
     passed))

; Read the lexical directives and positional edits on the same page as
; the polymorphic path judgment. Repetition is no permutation.
(= (reading:directives $p)
   (let* (($text (str:join ""
                ("Module Notation { "
                 "Theory Words { Types { Bit; Pair; } Terms { On . |- \"on\" : Bit; Off . |- \"off\" : Bit; Make . x:Bit, y:Bit |- x \",\" y : Pair; } Rewrites { Turn: (Make On Off) ~> (Make Off On); } } "
                 "Theory Reversed { Words Replacements { [1,0] Make . Pair => Swap . a:Bit, b:Bit |- a \";\" b : Pair; } } "
                 "Theory Wrong { Words Replacements { [1,1] Make . Pair => Swap . a:Bit, b:Bit |- a \";\" b : Pair; } } "
                 "Theory Notation { Empty Terms { layout indent Line Indent Dedent; layout bracket \"(\" \")\"; layout continue \",\"; interpolation Text Middle End \"f\" \"{\" \"}\"; interpolation \"{\" \"}\"; soft \"check\"; soft \"check\" ends \":\"; soft \"check\" before Ident; } } "
                 "Theory Reach { Types { State; } Terms { State ::= \"Source\" | \"Target\"; } Judgments { walk[A](A) ~>* (A); } Rewrites { Go: Source ~> Target; } } theory Reversed }")))
          (passed (reading:probe notation $p $text cesta 1))
          ((gslt:module-read cesta (LangDef:AuthoredParseAccepted $_a $_b $_c ($tree)))
            (gslt:parse-module-text $p $text))
          ((gslt:parsed-document $module $_blocks) (gslt:decode-document $tree))
          ((gslt:theory-value "Reversed" $value) (gslt:elaborate-entry $p LNil "terms.module" $module "Reversed"))
          ((Presentation $lang $named) (gslt:transform-presentation "Reversed" $value ()))
          ((Compiled 1 0 $program) (gslt:transform-theory $lang $named))
          (passed (reading:require reversal
            (gslt:member "(transform \"Turn\" (take (focus \"Pair\" (scope. (\"Swap\" (\"Off\") (\"On\"))) $resume)) (make (* (@apply $resume (scope. (\"Swap\" (\"On\") (\"Off\")))))))"
              (gslt:tuple-list (str:split "\n" $program)))))
          ((gslt:bad "a replacement needs a permutation of all source positions" $_detail)
            (gslt:elaborate-entry $p LNil "terms.module" $module "Wrong"))
          ((gslt:theory-value "Notation" $_grammar)
            (gslt:elaborate-entry $p LNil "terms.module" $module "Notation"))
          ((gslt:theory-value "Reach" $_reach)
            (gslt:elaborate-entry $p LNil "terms.module" $module "Reach")))
     passed))

(= (reading:check)
   (let* (((gslt:parser $p) (gslt:module-parser))
          ($closed "Module M { Theory T { Types { A; } Terms { C . A ::= \"x\"; } Rewrites { R, S: (C) ~> (C); } Judgments { can(A) -> (A); } } theory T }")
          (passed (reading:probe declarations $p $closed cesta 1))
          (passed (reading:directives $p))
          (passed (reading:probe scoped $p (fs:read-text "tests/tcalc/modules/gslt/CCS.module") cesta 1))
          (passed (reading:probe strategy $p (fs:read-text "tests/tcalc/modules/cek/QuestionStrategies.module") cesta 1))
          (passed (reading:probe relay $p (fs:read-text "langdef/relay/Dependent.module") cesta 1))
          (passed (reading:probe unicode $p " -- before\nModule α { {- inner -} Theory Θ() { Types { A; } Terms { «aλ.ϕ» . |- \"s\\nt\" : A; } } theory Θ() } -- after" cesta 1))
          (passed (reading:probe comments $p "/- outside -/ Module M { /- inside -/ Theory T { Types { A; } } theory T }" cesta 1))
          (passed (reading:quoted $p (34 97 47 92 92 92 34 92 39 92 110 92 116 92 114 92 102 98 34)
                                    (97 47 92 34 39 10 9 13 12 98)))
          (passed (reading:quoted $p (39 955 39) (955)))
          (passed (reading:quoted $p (39 92 110 39) (10)))
          (passed (reading:probe escaped-slash $p (reading:quoted-source (str:from-codepoints (34 92 47 34))) authored 0))
          (passed (reading:probe bad-escape $p (reading:quoted-source (str:from-codepoints (34 92 113 34))) authored 0))
          (passed (reading:probe two-chars $p (reading:quoted-source "'ab'") authored 0))
          (passed (reading:probe syntax-only $p "import \"absent.module\" as M Module N { Theory T() { Types { A; } } theory T() }" cesta 1))
          (passed (reading:probe keyword $p "Module Module { Theory T() { Types { Terms; } } theory T() }" cesta 1))
          (passed (reading:probe late-keyword $p "Module M { theory X {} }" authored 0))
          (passed (reading:names $p
             ("_" "Module" "Theory" "Types" "Moduleα" "α" "À" "Ö" "Ø" "ö" "ø" "ſ"
              "Α" "Ο" "Ρ" "Τ" "Ω" "κ" "μ" "Χ′" "x₀" "xᵢ" "𝒜" "𝖟" "ἀ" "῾" "℀" "⅏" "nⱼ")
             cesta 1))
          (passed (reading:names $p
             ("9x" "×" "÷" "ƀ" "Π" "Σ" "λ" "′x" "₀k" "xλ" "x?" "𝒛" "𝖠" "ỿ" "⅐" "nⱽ")
             authored 0))
          (passed (reading:probe ambiguous $p "Module M { Theory T() { Rewrites { R: (F \"A\" (B)) ~> x; } } theory T() }" authored 2))
          (passed (reading:probe missing-brace $p "Module M { Theory T() { Types { A; }" authored 0))
          (passed (reading:probe bad-token $p "Module M {«}" authored 0))
          (passed (reading:page $p))
          (passed (reading:require position (== (written:position (written:place "memory.module" "α\nABC" 4) "bb\nb" 4) (note:position 3 2))))
          ($_released (langdef:close-authored-parser $p))
          (passed (reading:reload $closed))
          ((gslt:language (language "Clock" $_types $_terms $_eqs $_rules))
             (gslt:read-module "tests/tcalc/modules/gslt/Clock.module")))
     (module-reader passed)))

!(reading:check)
