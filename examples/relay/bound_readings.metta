; A language laboratory for strict bounds. The grammar reads a small,
; explicit fragment of each syntax, and two forms of Informath Prop tree.
; Reading a command does not execute it. See bounds.metta.
!(import! &self reader)
!(import! &self vector-index (at-vector Below))
!(import! &self nat)
!(import! &self empty (Void))
!(import! &self vectors (End end Vec))
!(import! &self langdef)

(= (bounds:reader)
   (reader:compile "bounds" "Bounds" "Utterance"
    "Module Bounds {
       Theory Syntax() {
         Empty Terms {
           Claim . Utterance ::= English ;
           Conditional . Utterance ::= \"if\" English \"then\" \"read\" \"index\" Integer \"of\" Ident \"into\" Ident ;
           Compare . English ::= Integer Comparison Integer ;
           Less . Comparison ::= \"is\" \"less\" \"than\" ;
           Greater . Comparison ::= \"is\" \"greater\" \"than\" ;

           Lojban . Utterance ::= \"li\" Digit Places \"li\" Digit ;
           Direct . Places ::= \"mleca\" ;
           Converse . Places ::= \"se\" \"mleca\" ;
           No . Digit ::= \"no\" ;
           Pa . Digit ::= \"pa\" ;
           Re . Digit ::= \"re\" ;
           Ci . Digit ::= \"ci\" ;
           Vo . Digit ::= \"vo\" ;
           Mu . Digit ::= \"mu\" ;
           Xa . Digit ::= \"xa\" ;
           Ze . Digit ::= \"ze\" ;
           Bi . Digit ::= \"bi\" ;
           So . Digit ::= \"so\" ;

           Pyash . Utterance ::= Condition \"then\" Action ;
           ObjectFirst . Condition ::= \"ob\" \"num\" Integer \"be\" Verb \"from\" \"num\" Integer ;
           FromFirst . Condition ::= \"from\" \"num\" Integer \"ob\" \"num\" Integer \"be\" Verb ;
           Tiny . Verb ::= \"tiny\" ;
           Giant . Verb ::= \"giant\" ;
           ReadAt . Action ::= \"ob\" \"name\" Ident \"at\" \"num\" Integer \"be\" \"read\" \"to\" \"name\" Ident \"do\" ;

           DirectGF . Utterance ::= \"Adj2Prop\" Rel Expr Expr ;
           CurriedGF . Utterance ::= \"AdjProp\" \"(\" \"Adj2Adj\" Rel Expr \")\" Expr ;
           Lt . Rel ::= \"Lt_Adj2\" ;
           Gt . Rel ::= \"Gt_Adj2\" ;
           Number . Expr ::= \"(\" \"TermExp\" \"(\" \"NumberTerm\" Integer \")\" \")\" ;
           Name . Expr ::= \"(\" \"TermExp\" \"(\" \"IdentTerm\" \"(\" \"StrIdent\" String \")\" \")\" \")\" ;
           Macro . Expr ::= \"(\" \"TermExp\" \"(\" \"MacroTerm\" \"(\" \"StringMacro\" String \")\" \")\" \")\" ;
         }
       }
       theory Syntax()
     }"))

; The labels are fixed by the grammar. User names and macro bodies
; remain text; the grammar is the only source of integer tokens.
(= (bounds:codes (bnf-v1:text-nil)) ())
(= (bounds:codes (bnf-v1:text-cons $c $cs))
   (cons-atom $c (bounds:codes $cs)))
(= (bounds:children LNil) ())
(= (bounds:children (LCons $x $xs))
   (cons-atom (bounds:tree $x) (bounds:children $xs)))
(= (bounds:tree (LbnfAstNodeV1 $cat $label $span $cs))
   (cons-atom (str:string->symbol $label) (bounds:children $cs)))
(= (bounds:tree (LbnfAstTokenV1 $cat $kind $value $pos $span $raw))
   (let $s (str:from-codepoints (bounds:codes $value))
      (if (== $cat "Integer") (parse $s) $s)))

(= (bounds:parse $reader $text)
   (case (langdef:parser-parse-text $reader $text)
      (((ParserAcceptedV1 $trees $span) (Readings (map-atom $trees $t (bounds:tree $t))))
       ((ParserRejectedV1 $a $b $why) (NotRead $text))
       ((ParserLexicalRejectedV1 $a $b $why) (NotRead $text))
       ($other (ReaderProblem $other)))))

(= (bounds:digit (No)) 0)
(= (bounds:digit (Pa)) 1)
(= (bounds:digit (Re)) 2)
(= (bounds:digit (Ci)) 3)
(= (bounds:digit (Vo)) 4)
(= (bounds:digit (Mu)) 5)
(= (bounds:digit (Xa)) 6)
(= (bounds:digit (Ze)) 7)
(= (bounds:digit (Bi)) 8)
(= (bounds:digit (So)) 9)

; Curried GF syntax supplies the complement before the subject.
(= (bounds:gf $op $x $y)
   (case ($op $x $y)
     ((((Lt) (Number $a) (Number $b)) (LessThan $a $b))
      (((Gt) (Number $a) (Number $b)) (LessThan $b $a))
      ($other (NeedsContext $op $x $y)))))
; Ask an explicit interpretation about unresolved terms. It must leave
; unknowns alone. Numerals do not consult the name or macro environment.
(= (bounds:resolve $env $arg)
   (case $arg
     (((Number $n) $arg)
      ($open (App $env $open)))))
(= (bounds:under $env $reading)
   (case $reading
     (((NeedsContext $op $x $y)
       (bounds:gf $op (bounds:resolve $env $x) (bounds:resolve $env $y)))
      ($other $other))))

(= (bounds:meaning (DirectGF $op $x $y)) (bounds:gf $op $x $y))
(= (bounds:meaning (CurriedGF $op $y $x)) (bounds:gf $op $x $y))
(= (bounds:guard (Compare $x (Less) $y)) (LessThan $x $y))
(= (bounds:guard (Compare $x (Greater) $y)) (LessThan $y $x))
(= (bounds:meaning (Claim $q)) (bounds:guard $q))
(= (bounds:meaning (Conditional $q $at $box $dest))
   (When (bounds:guard $q) (ReadAt $box $at $dest)))
(= (bounds:meaning (Lojban $x (Direct) $y)) (LessThan (bounds:digit $x) (bounds:digit $y)))
(= (bounds:meaning (Lojban $x (Converse) $y)) (LessThan (bounds:digit $y) (bounds:digit $x)))
(= (bounds:guard (ObjectFirst $x (Tiny) $y)) (LessThan $x $y))
(= (bounds:guard (ObjectFirst $x (Giant) $y)) (LessThan $y $x))
(= (bounds:guard (FromFirst $y $x $op)) (bounds:guard (ObjectFirst $x $op $y)))
(= (bounds:meaning (Pyash $cond $act)) (When (bounds:guard $cond) $act))

(= (bounds:read $reader $text)
   (case (bounds:parse $reader $text)
     (((Readings ($one)) (bounds:meaning $one))
      ((Readings $many) (Ambiguous $many))
      ($other $other))))

; Supply the budget for constructing unary terms explicitly. The
; negative answer has its own proof, not a failed positive check.
(= (bounds:decide $limit $claim)
   (case $claim
     (((LessThan $i $n)
       (if (and (nat:integer? $i) (nat:integer? $n))
           (if (and (nat:integer? $limit) (and (<= $i $limit) (<= $n (- $limit $i))))
               (bounds:check $i $n)
               (Deferred $claim))
           (OutsideNat $claim)))
      ($else (NotAComparison $else)))))
(= (bounds:check $index $length)
   (let* (($claim (LessThan $index $length))
          ($i (nat:term $index)) ($n (nat:term $length)))
     (case (type:normal (Ref Below $n $i))
       (((Normal (Sort 0) End)
         (case (type:check end (Ref Below $n $i))
           (((Checked End) (Proved $claim end))
            ($other (Undecided $claim $other)))))
        ((Normal (Sort 0) Void)
         (case (type:check (fn z z) (Pi z (Ref Below $n $i) Void))
           (((Checked $type) (Refuted $claim (quote (fn z z))))
            ($other (Undecided $claim $other)))))
        ($other (Undecided $claim $other))))))

; Preview the guard, then independently check the actual lookup against
; the supplied vector. A different guard may be true for an unsafe index.
; A proposed binding is data, never a write to the source language.
(= (bounds:preview $limit $command $name $xs)
   (case $command
     (((When $guard (ReadAt $box $at $dest))
       (case (bounds:decide $limit $guard)
         (((Refuted $q $no) (Skipped $q))
          ((Proved $q $yes)
            (if (== $box $name)
               (bounds:fetch $limit $xs $at $dest)
               (NoVector $box)))
          ($other $other))))
      ($other (NotACommand $other)))))
(= (bounds:fetch $limit $xs $at $dest)
   (case (type:infer $xs)
     (((Typed (Vec Nat $size))
       (case (nat:read $size)
         ((Unresolved UnknownLength)
          ($n (case (bounds:decide $limit (LessThan $at $n))
            (((Refuted $q $no) (OutsideVector $q))
             ((Proved $q $proof)
              (let $i (nat:term $at)
                (case (type:normal (Ref at-vector Nat $size $xs (Pair $i $proof)))
                  (((Normal Nat $value)
                    (case (nat:read $value)
                      ((Unresolved UnknownValue) ($x (Propose $dest $x)))))
                   ($other (Unchecked $other))))))
             ($other $other)))))))
      ($other (Unchecked $other)))))

; No rule for projecting a bare claim to an action or vice versa.
(= (bounds:words $target $meaning)
   (case ($target $meaning)
     (((English (LessThan $x $y)) (format-args "{} is less than {}" ($x $y)))
      ((English (When (LessThan $x $y) (ReadAt $box $at $dest)))
       (format-args "if {} is less than {} then read index {} of {} into {}"
          ($x $y $at $box $dest)))
      ((Informath (LessThan $x $y))
       (format-args "Adj2Prop Lt_Adj2 (TermExp (NumberTerm {})) (TermExp (NumberTerm {}))" ($x $y)))
      ((Lojban (LessThan $x $y))
       (if (and (and (nat:integer? $x) (nat:integer? $y)) (and (< $x 10) (< $y 10)))
          (let* (($ds (quote (no pa re ci vo mu xa ze bi so)))
                 ($a (index-atom $ds $x)) ($b (index-atom $ds $y)))
            (format-args "li {} mleca li {}" ($a $b)))
          (NoReading Lojban)))
      ((Pyash (When (LessThan $x $y) (ReadAt $box $at $dest)))
       (format-args "ob num {} be tiny from num {} then ob name {} at num {} be read to name {} do"
         ($x $y $box $at $dest)))
      ($else (NoReading $target)))))
(= (bounds:say $reader $target $meaning)
   (case (bounds:words $target $meaning)
     (((NoReading $t) (NoReading $t))
      ($text (if (== (bounds:read $reader $text) $meaning)
               $text (RoundTripFailed $target))))))
