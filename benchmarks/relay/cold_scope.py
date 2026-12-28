#!/usr/bin/env python3
"""Attribute cold Core proof costs and benchmark a general exact-proof reduction.

Measures cold first-check instructions, peak RSS, peak heap (Massif) and
cumulative heap allocation (Memcheck) on the QTree branch-question course
(args-br2) and a small control (id on zero), attributing costs across actual
host, scope, rule-text, serialization, discovery and replay components.

Constructs a local workspace-level candidate (temporary modules.metta
overriding theory and interface without editing any shared files) that collapses
per-node scope/serialization round-trips into whole-term canonical boundaries:
  1. Whole-term canonical `atoms` AST/string traversal + single root
     `scope:generalize` check for `level-cost`, `question-for`, fused
     `outputs` + `read-result`, and `interface:course-goal` frame/book encoding.
  2. Single-pass `theory:select-shared` reusing lowered input ports, single-line
     mode lookup, and targeted `(first)` splicing while preserving full
     `theory:closed` and independent conclusion-pinned output replay.
  3. Size-adaptive replay command submission: single `source:write` for small
     articles (<= 40 elements) and expression-of-forms `transform:outcomes` for
     large Check/Replay articles (> 40 elements), keeping string-text `Explain`
     untouched so authored rule variable column names stay exact.

Verifies bit-for-bit parity of written questions, returned proofs, independent
baseline replay, and adversarial refusals before timing; executes five concrete
shortcut counterexamples and reports honest small-workload losses.
"""
import argparse
import json
from pathlib import Path
import re
import shutil
from statistics import median
import subprocess
import sys
import tempfile
from time import perf_counter

ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples/relay/branch_questions.metta"
BASE_QTREE = EXAMPLE.read_text().split("; --- SUMMARY ---", 1)[0]

TINY_SETUP = """!(import-as! &self mathematics math)
(: id (Definition (Pi x Nat Nat) (fn x x)))
!(bind! &m (math:freeze))
!(bind! &head (quote (Ref id)))
!(bind! &args-tiny (quote (zero)))
"""

FORBIDDEN_PREFIXES = ("fs:", "system:", "__cetta_", "&")
FORBIDDEN_EXACT = (
    "bind!", "new-space", "add-atom", "remove-atom",
    "import!", "reify", "superpose",
)


def extract_module_forms(modules_text, names):
    """Extract exact top-level (module <name> ...) forms from lib/relay/modules.metta."""
    forms = {}
    cur = []
    depth = 0
    for line in modules_text.splitlines():
        if depth == 0:
            s = line.lstrip()
            if s.startswith("(module "):
                cur = [line]
                depth = line_paren_delta(line)
                if depth == 0:
                    form = "\n".join(cur)
                    mod_name = form.lstrip()[8:].split()[0].rstrip(")")
                    if mod_name in names:
                        forms[mod_name] = form
                    cur = []
        else:
            cur.append(line)
            depth += line_paren_delta(line)
            if depth == 0:
                form = "\n".join(cur)
                mod_name = form.lstrip()[8:].split()[0].rstrip(")")
                if mod_name in names:
                    forms[mod_name] = form
                cur = []
    check(set(forms) == set(names), f"missing module declarations: {set(names) - set(forms)}")
    return forms


def module_source_files(form):
    """Return all .metta file names listed before any nested clause in a (module ...) form."""
    inner = form.strip()
    check(inner.startswith("(module ") and inner.endswith(")"), f"malformed module form: {inner[:80]}")
    body = inner[len("(module "):-1]
    cut = body.find("(")
    head_part = body if cut == -1 else body[:cut]
    tokens = head_part.split()
    check(len(tokens) >= 2, f"module form has no source files: {inner[:80]}")
    return [f"{tok}.metta" for tok in tokens[1:]]


def strip_module_exports(form):
    """Remove any (exports ...) clause from a (module ...) form for probe workspaces."""
    idx = form.find("(exports")
    if idx == -1:
        return form
    depth = 0
    end = idx
    for i in range(idx, len(form)):
        if form[i] == "(":
            depth += 1
        elif form[i] == ")":
            depth -= 1
            if depth == 0:
                end = i + 1
                break
    return form[:idx].rstrip() + form[end:]

FAST_THEORY_EXTRA = r"""
; === General whole-term canonical-boundary helpers (exact semantics) ===

(= (tf:plain $s)
   (and (== (str:find-index "\"" $s) -1)
        (and (== (str:find-index "\\" $s) -1)
             (== (str:find-index "\n" $s) -1))))

(= (tf:atoms-text $val)
   (let $txt (source:write atoms (quote (Source (Record $val))))
     (if (== (get-type $txt) (Typed String)) $txt Fallback)))

; Fast level-cost on canonical atoms text. Only fires when EVERY occurrence of
; (sym "Sort") is a 1-arg ((sym "Sort") (gnd "N")); any other occurrence (bare
; Sort, multi-arg Sort, string literal, non-integer level) falls back to exact
; theory:level-cost.
(= (tf:parse-sort-piece $piece)
   (if (str:starts-with $piece "(gnd \"")
     (let* (($rest (str:byte-slice $piece 6 (str:byte-length $piece)))
            ($parts (str:split "\")" $rest)))
       (if (if (>= (size-atom $parts) 2) (str:starts-with (index-atom $parts 1) ")") False)
         (let $n (str:string->number (car-atom $parts))
           (if (theory:budget $n) $n -1))
         -2))
     -2))

(= (tf:level-cost-from-text $t $txt)
   (if (== $txt Fallback) (theory:level-cost (Contextual 0 $t))
     (if (== (str:find-index "(sym \"Sort\")" $txt) -1) 0
       (let* (($all (str:split "(sym \"Sort\")" $txt))
              ($calls (str:split "((sym \"Sort\") " $txt)))
         (if (not (== (size-atom $all) (size-atom $calls)))
             (theory:level-cost (Contextual 0 $t))
             (let $sum
               (foldl-atom (cdr-atom $calls) 0 $acc $piece
                 (if (< $acc 0) $acc
                   (let $k (tf:parse-sort-piece $piece)
                     (if (< $k 0) $k (+ $acc $k)))))
               (if (== $sum -2) (theory:level-cost (Contextual 0 $t)) $sum)))))))

(= (tf:preflight-with-text $t $budget $txt)
   (if (not (theory:budget $budget)) (Outside budget)
    (if (== $budget 0) (Pending budget)
     (if (not (theory:closed $t)) (Outside open)
      (let $cost (tf:level-cost-from-text $t $txt)
        (if (< $cost 0) (Outside level)
          (if (> $cost $budget) (Pending level) Ok)))))))

; Single-line mode lookup without parsing all mode declarations via source:read.
; Rejects whitespace/punctuation names and checks exact (index-atom $r 1) == $op.
(= (tf:word-ok $s)
   (if (== $s "") False
     (and (== (str:find-index " " $s) -1)
      (and (== (str:find-index "\t" $s) -1)
       (and (== (str:find-index "\n" $s) -1)
        (and (== (str:find-index "\r" $s) -1)
         (and (== (str:find-index "(" $s) -1)
          (and (== (str:find-index ")" $s) -1)
           (and (== (str:find-index "\"" $s) -1)
                (== (str:find-index ";" $s) -1))))))))))

(= (tf:mode-line $modes_text $name_str)
   (let $needle (str:concat "(mode " (str:concat $name_str " "))
     (if (== (str:find-index $needle $modes_text) -1) False
       (foldl-atom (str:split "\n" $modes_text) False $found $line
         (if (str:starts-with $line $needle)
             (if (str:ends-with $line ")") $line Fallback)
             $found)))))

(= (tf:question-mode-fast $name $claim $infer)
   (if (and (== (get-metatype $claim) Expression) (not (== $claim ())))
     (let* ((($op $args) (decons-atom $claim))
            ($op_s (if (== (get-metatype $op) Symbol) (str:symbol->string $op) "")))
       (if (== $op_s "") False
         (if (not (tf:word-ok $op_s))
             (theory:question-mode (theory:records (theory:modes $name)) $claim $infer)
             (let $line (tf:mode-line (theory:modes $name) $op_s)
               (if (== $line False) False
                 (if (== $line Fallback)
                     (theory:question-mode (theory:records (theory:modes $name)) $claim $infer)
                     (case (source:read metta $line)
                       (((Source (Record $r))
                         (if (and (== (index-atom $r 1) $op)
                                  (== (+ (size-atom $args) 2)
                                      (+ (size-atom (index-atom $r 2)) (if $infer 1 (size-atom (index-atom $r 3))))))
                             $r False))
                        ($bad False)))))))))
     False))

; Splice (first) onto the matching (mode <label> ...) line directly.
(= (tf:prefer $label $text)
   (if (str:starts-with $text "(mode ")
     (let $ls (str:symbol->string $label)
       (if (not (tf:word-ok $ls))
           (theory:prefer $label $text)
           (let $needle (str:concat "(mode " (str:concat $ls " "))
             (if (== (str:find-index $needle $text) -1)
                 $text
                 (str:join "\n"
                   (map-atom (str:split "\n" $text) $line
                     (if (and (str:starts-with $line $needle) (str:ends-with $line ")"))
                         (str:concat (str:byte-slice $line 0 (- (str:byte-length $line) 1)) " (first))")
                         $line)))))))
     $text))

(= (tf:one-text $name $label)
   (str:join "" (map-atom (theory:blocks $name) $k (tf:prefer $label (theory:block $k)))))

(= (tf:text $name)
   (str:join "" (map-atom (theory:blocks $name) $k (theory:block $k))))

; Direct-dispatch lowering over the canonical atoms AST (zero per-node scope:view).
(= (tf:var $i)
   (case $i
     ((0 v0) (1 v1) (2 v2) (3 v3) (4 v4) (5 v5) (6 v6) (7 v7)
      (8 v8) (9 v9) (10 v10) (11 v11) (12 v12) (13 v13) (14 v14) (15 v15)
      ($k (str:string->symbol (format-args "v{}" ($k)))))))
(= (tf:bind $i)
   (case $i
     ((0 v0.) (1 v1.) (2 v2.) (3 v3.) (4 v4.) (5 v5.) (6 v6.) (7 v7.)
      (8 v8.) (9 v9.) (10 v10.) (11 v11.) (12 v12.) (13 v13.) (14 v14.) (15 v15.)
      ($k (str:string->symbol (format-args "v{}." ($k)))))))
(= (tf:wrap $n $m $t)
   (if (== $n $m) $t
     (let* (($head (tf:bind $n)) ($body (tf:wrap (+ $n 1) $m $t)))
        (quote ($head $body)))))
(= (tf:ast-const $s)
   (case $s (("zero" ("Zero")) ($other (cons-atom $other ())))))
(= (tf:ast-ctor $s)
   (case $s (("succ" "Succ") ("quote" "Quote") ($other $other))))
(= (tf:ast-is-lam $node)
   (if (== (get-metatype $node) Expression)
     (if (== (size-atom $node) 2) (== (car-atom $node) (sym "Lam")) False)
     False))
(= (tf:ast-disp-motive $m)
   (if (== (get-metatype $m) Expression)
     (case $m
       ((((sym "Lam") $a $b) True)
        (((sym "Lam") $inside)
          (case $inside ((((sym "Lam") $d $e) True) ($other False))))
        ($other False)))
     False))
(= (tf:ast-operand $n $node)
   (if (tf:ast-is-lam $node)
     (let* (($b (index-atom $node 1))
            ($head (tf:bind $n))
            ($body (tf:ast-operand (+ $n 1) $b)))
       (quote ("BareLambda" ($head $body))))
     (tf:ast-term $n $node)))
(= (tf:ast-at-sort $n $d $node $sort)
   (case $sort
     (((Arrow $dom $cod)
        (if (> $d $n)
          (let* (($head (tf:bind $n))
                 ($body (tf:ast-at-sort (+ $n 1) $d $node $cod)))
            (quote ($head $body)))
          (if (tf:ast-is-lam $node)
            (tf:ast-at-sort $n (+ $d 1) (index-atom $node 1) $sort)
            (tf:wrap $n $d (tf:ast-term $d $node)))))
      ("Term" (if (== $n $d) (tf:ast-operand $n $node) (tf:wrap $n $d (tf:ast-term $d $node))))
      ($other (tf:wrap $n $d (tf:ast-term $d $node))))))
(= (tf:ast-bdelta $op $arity $i)
   (case $op
     (("Lam" (if (and (== $arity 1) (== $i 0)) 1 (if (and (== $arity 2) (== $i 1)) 1 0)))
      ("Pi" (if (and (== $arity 2) (== $i 1)) 1 0))
      ("Sigma" (if (and (== $arity 2) (== $i 1)) 1 0))
      ("ABTChainV1" (if (and (== $arity 2) (== $i 1)) 1 0))
      ("ABTLetScopeV1" (if (and (== $arity 1) (== $i 0)) 1 0))
      ($other 0))))
(= (tf:ast-node $n $name $op $tail)
   (if (== $tail ()) (cons-atom $name ())
     (let* (($ports (theory:ports $name)) ($k (size-atom $tail)))
       (if (== (size-atom $ports) $k)
         (cons-atom $name
           (map-atom (range-atom 0 $k) $i
             (let $delta (tf:ast-bdelta $op $k $i)
               (tf:ast-at-sort $n (+ $n $delta) (index-atom $tail $i) (index-atom $ports $i)))))
         InvalidArity))))
(= (tf:ast-term $n $node)
   (case $node
     (((sym $s) (tf:ast-const $s))
      ((gnd $s)
        (case $s (("True" ("Yes")) ("False" ("No")) ($other InvalidConstant))))
      ((str $s) InvalidConstant)
      (() InvalidConstant)
      (((sym "idx") (gnd $s))
        (tf:var (- $n (+ (str:string->number $s) 1))))
      (((sym "App") $f $x)
        (let* (($rf (tf:ast-operand $n $f)) ($rx (tf:ast-operand $n $x)))
          (quote ("App" $rf $rx))))
      (((sym "Pi") $a $b)
        (let* (($ra (tf:ast-operand $n $a))
               ($h (tf:bind $n))
               ($rb (tf:ast-operand (+ $n 1) $b)))
          (quote ("Pi" $ra ($h $rb)))))
      (((sym "Sigma") $a $b)
        (let* (($ra (tf:ast-operand $n $a))
               ($h (tf:bind $n))
               ($rb (tf:ast-operand (+ $n 1) $b)))
          (quote ("Sigma" $ra ($h $rb)))))
      (((sym "Lam") $a $b)
        (let* (($ra (tf:ast-operand $n $a))
               ($h (tf:bind $n))
               ($rb (tf:ast-operand (+ $n 1) $b)))
          (quote ("Lam" $ra ($h $rb)))))
      (((sym "Lam") $b)
        (let* (($h (tf:bind $n)) ($rb (tf:ast-term (+ $n 1) $b)))
          (quote ($h $rb))))
      (((sym "succ") $x)
        (let $rx (tf:ast-operand $n $x) (quote ("Succ" $rx))))
      (((sym "Pair") $a $b)
        (let* (($ra (tf:ast-operand $n $a)) ($rb (tf:ast-operand $n $b)))
          (quote ("Pair" $ra $rb))))
      (((sym "Id") $a $x $y)
        (let* (($ra (tf:ast-operand $n $a)) ($rx (tf:ast-operand $n $x)) ($ry (tf:ast-operand $n $y)))
          (quote ("Id" $ra $rx $ry))))
      (((sym "Refl") $x)
        (let $rx (tf:ast-operand $n $x) (quote ("Refl" $rx))))
      (((sym "Sort") (gnd $s))
        (let $l (theory:level (str:string->number $s)) (quote ("Sort" $l))))
      ($xs
        (let ($op $tail) (decons-atom $xs)
          (case $op
            (((sym "J")
              (case $tail
                ((($a $x $m $dd $y $p)
                  (if (tf:ast-disp-motive $m)
                    (tf:ast-node $n "WrittenJ" "J" $tail)
                    (tf:ast-node $n "J" "J" $tail)))
                 ($other InvalidElimination))))
             ((sym "Case")
              (case $tail
                ((($tag $body)
                  (case $tag
                    (((sym "zero") (tf:ast-node $n "ZeroCase" "Case" (cons-atom $body ())))
                     ((sym "succ") (tf:ast-node $n "NextCase" "Case" (cons-atom $body ())))
                     ($other InvalidCase))))
                 ($bad InvalidCase))))
             ((sym "Sort")
              (case $tail
                ((($arg)
                  (case $arg
                    (((sym $_s) (quote ("Sort" InvalidLevel)))
                     ((str $_s) (quote ("Sort" InvalidLevel)))
                     (() (quote ("Sort" InvalidLevel)))
                     ($other InvalidLevel))))
                 ($other InvalidLevel))))
             ((sym $s) (tf:ast-node $n (tf:ast-ctor $s) $s $tail))
             ((str $s) (tf:ast-node $n $s "" $tail))
             ($bad InvalidHead))))))))

(= (tf:question-for-from-text $profile $claim $mode $txt)
   (if (or (== $profile ScopedEquations) (== $profile ExplicitPaths))
     (if (== $txt Fallback)
       (theory:question-for $profile $claim $mode)
       (case (source:read metta $txt)
         (((Source (Record $ast))
           (let* ((($op_ast $args) (decons-atom $ast))
                  ((sym $op_s) $op_ast)
                  ($op (str:string->symbol $op_s))
                  ($ports (index-atom $mode 4)))
             (cons-atom $op
               (map-atom (range-atom 0 (size-atom $args)) $i
                 (tf:ast-at-sort 0 0 (index-atom $args $i) (index-atom $ports (+ $i 1)))))))
          ($bad (theory:question-for $profile $claim $mode)))))
     (theory:question-for $profile $claim $mode)))

(= (tf:lower-outputs-from-text $profile $results $mode $offset $res_txt)
   (if (or (== $profile ScopedEquations) (== $profile ExplicitPaths))
     (if (== $res_txt Fallback)
       (let $ports (index-atom $mode 4)
         (map-atom (range-atom 0 (size-atom $results)) $i
           (theory:at-sort ExplicitPaths 0 (Contextual 0 (index-atom $results $i))
             (index-atom $ports (+ (+ $offset $i) 1)))))
       (case (source:read metta $res_txt)
         (((Source (Record $wrapped))
           (let* (($args (cdr-atom $wrapped))
                  ($ports (index-atom $mode 4)))
             (map-atom (range-atom 0 (size-atom $args)) $i
               (tf:ast-at-sort 0 0 (index-atom $args $i) (index-atom $ports (+ (+ $offset $i) 1))))))
          ($bad (let $ports (index-atom $mode 4)
                  (map-atom (range-atom 0 (size-atom $results)) $i
                    (theory:at-sort ExplicitPaths 0 (Contextual 0 (index-atom $results $i))
                      (index-atom $ports (+ (+ $offset $i) 1)))))))))
     (map-atom $results $x (theory:term $profile (Contextual 0 $x)))))

; source:write metta already proves canonical round-trip identity in C and
; returns (Unreadable ...) on failure.
(= (tf:command-text-once $program $command)
   (let* (($record (quote (Source (Record $command))))
          ($text (source:write metta $record)))
     (if (== (get-type $text) (Typed String))
         (Command (str:concat $program $text))
         (Outside command))))

(= (tf:cmd-writeable $atom)
   (let $text (source:write metta (quote (Source (Record $atom))))
     (== (get-type $text) (Typed String))))

(= (tf:seq-ctx $seq)
   (case $seq
     (((sequent $_m $g $ctx)
       (if (== (get-type $g) (Typed Number)) $ctx NotPure))
      ((sequent $_m $g $r $ctx)
       (if (and (== (get-type $g) (Typed Number))
                (== (get-type $r) (Typed Number)))
           $ctx NotPure))
      ($other NotPure))))

(= (tf:rule-ctx $rule $seq)
   (if (== (get-metatype $rule) Grounded) (tf:seq-ctx $seq) NotPure))

(= (tf:step-ctx-or-bad $st)
   (case $st
     (((inference $seq $rule) (tf:rule-ctx $rule $seq))
      ((inference $seq $rule $_1) (tf:rule-ctx $rule $seq))
      ((inference $seq $rule $_1 $_2) (tf:rule-ctx $rule $seq))
      ((inference $seq $rule $_1 $_2 $_3) (tf:rule-ctx $rule $seq))
      ((inference $seq $rule $_1 $_2 $_3 $_4) (tf:rule-ctx $rule $seq))
      ((assumption $seq $_pos) (tf:seq-ctx $seq))
      ((computed $seq) (tf:seq-ctx $seq))
      ($other NotPure))))

; For a shared derivation already accepted by transform:outcomes, every step
; passing tf:step-ctx-or-bad consists solely of fixed lowercase keywords,
; non-negative int64s, and its step context. Deduplicating step contexts via
; unique-atom and checking source:write metta on (terms, contexts, uniq-ctxs,
; goal_check) proves full source:write metta identity without serializing
; repeated step bodies.
(= (tf:checked-article-writeable $article $goal_check $cmd)
   (if (>= (size-atom $article) 3)
     (let $terms (index-atom $article 1)
       (if (if (== (get-metatype $terms) Expression)
             (if (not (== $terms ())) (== (car-atom $terms) terms) False)
             False)
         (let* (($e2 (index-atom $article 2))
                ($has_ctx (if (== (get-metatype $e2) Expression)
                            (if (not (== $e2 ())) (== (car-atom $e2) contexts) False)
                            False))
                ($ctxs (if $has_ctx $e2 ()))
                ($steps (if $has_ctx (cdr-atom (cdr-atom (cdr-atom $article))) (cdr-atom (cdr-atom $article))))
                ($uniq_ctxs (unique-atom (map-atom $steps $st (tf:step-ctx-or-bad $st))))
                ($pure (foldl-atom $uniq_ctxs True $ok $c (and $ok (not (== $c NotPure))))))
           (if $pure
               (tf:cmd-writeable (quote (Check $terms $ctxs $uniq_ctxs $goal_check)))
               (tf:cmd-writeable $cmd)))
         (tf:cmd-writeable $cmd)))
     (tf:cmd-writeable $cmd)))

; Size-adaptive Check/Replay command execution. Never used for Explain mode
; because expression-of-forms printing renames rule variable columns.
(= (tf:run-check-command $name $program $article $goal $goal_check $budget)
   (let $cmd (quote (read-judgment $article (conclusion $goal)))
     (if (> (size-atom $article) 40)
       (let* (($forms (theory:records $program))
              ($full_prog (union-atom $forms (cons-atom $cmd ())))
              ($raw (transform:outcomes $full_prog (format-args "budget={}" ($budget)))))
         (case $raw
           ((((judgment-proof checked $conclusion))
             (if (tf:checked-article-writeable $article $goal_check $cmd) $raw (Outside command)))
            (((Error $_call $msg))
             (if (== $msg "a symbol of these atoms is not one word of tcalc's notation")
                 (Outside command)
                 (if (tf:cmd-writeable $cmd) (Outside response) (Outside command))))
            ((Error $_call $msg)
             (if (== $msg "a symbol of these atoms is not one word of tcalc's notation")
                 (Outside command)
                 (if (tf:cmd-writeable $cmd) (Outside response) (Outside command))))
            ($other
             (if (tf:cmd-writeable $cmd) $other (Outside command))))))
       (case (tf:command-text-once $program $cmd)
         (((Command $text) (transform:outcomes $text (format-args "budget={}" ($budget))))
          ($bad $bad))))))

(= (tf:check-article $name $program $goal $goal_check $article $budget)
   (if (and (== (get-metatype $article) Expression) (not (== $article ())))
      (if (and (== (car-atom $article) derivation) (> (size-atom $article) 1))
         (case (tf:run-check-command $name $program $article $goal $goal_check $budget)
           ((((judgment-proof checked $conclusion)) (Checked $name))
            (((judgment-proof invalid)) (Rejected article))
            (((judgment-proof incomplete)) (Pending replay))
            (((judgment-proof incomplete) (limit $which)) (Pending replay))
            ((Outside $why) (Outside $why))
            ($other (Outside response))))
         (Outside article))
      (Outside article)))

; Fused shared-table output readback directly into canonical atoms text +
; single root source:read atoms + scope:generalize check, with exact fuel parity.
(= (tf:atoms-name $label)
   (case $label
     (("Zero" "(sym \"zero\")")
      ("Succ" "(sym \"succ\")")
      ("Yes" "(gnd \"True\")")
      ("No" "(gnd \"False\")")
      ("Quote" "(sym \"quote\")")
      ($s (if (tf:plain $s) (str:concat "(sym \"" (str:concat $s "\")")) Fallback)))))

(= (tf:is-binder-name $s)
   (case $s
     (("Pi" True) ("Lam" True) ("Sigma" True)
      ("ABTChainV1" True) ("ABTLetScopeV1" True) ($other False))))

(= (tf:is-lam-entry $table $bound $bi)
   (if (and (> $bi 0) (< $bi $bound))
     (let $be (index-atom $table $bi)
       (if (== (get-metatype $be) Expression)
         (if (== (size-atom $be) 2) (== (car-atom $be) lam) False)
         False))
     False))

(= (tf:cell-height $table $bound $i $fuel)
   (if (or (< $i 1) (>= $i $bound)) (Outside reference)
     (if (<= $fuel 0) (Pending output)
       (let* (($entry (index-atom $table $i)) ($n (- $fuel 1)))
         (if (== (get-metatype $entry) Expression)
           (let ($op $args) (decons-atom $entry)
             (if (and (== $op app) (if (not (== $args ())) (== (car-atom $args) "@tuple") False))
               (let $xs (cdr-atom $args)
                 (case $xs
                   ((($h)
                     (if (or (< $h 1) (>= $h $i)) (Outside reference)
                       (if (<= $n 0) (Pending output)
                         (if (== (index-atom $table $h) "Base") (Read 0 (- $n 1)) (Read -1 (- $n 1))))))
                    (($h $sub)
                     (if (or (< $h 1) (>= $h $i)) (Outside reference)
                       (if (<= $n 0) (Pending output)
                         (if (== (index-atom $table $h) "Up")
                           (case (tf:cell-height $table $i $sub (- $n 1))
                             (((Read $k $m) (Read (if (< $k 0) -1 (+ 1 $k)) $m)) ($bad $bad)))
                           (Read -1 (- $n 1))))))
                    ($other (Read -1 $n)))))
               (Read -1 $n)))
           (Read -1 $n))))))

(= (tf:cell-list $table $bound $indices $d $fuel)
   (if (== $indices ()) (Read () $fuel)
     (let ($i $rest) (decons-atom $indices)
       (case (tf:cell-atoms $table $bound $i $d $fuel)
         (((Read $s $n)
           (if (or (== $s Bad) (== $s Fallback)) (Read $s $n)
             (case (tf:cell-list $table $bound $rest $d $n)
               (((Read $vs $m)
                 (if (or (== $vs Bad) (== $vs Fallback)) (Read $vs $m)
                     (Read (cons-atom $s $vs) $m)))
                ($bad $bad)))))
          ($bad $bad))))))

(= (tf:cell-atoms $table $bound $i $d $fuel)
   (if (or (< $i 1) (>= $i $bound)) (Outside reference)
     (if (<= $fuel 0) (Pending output)
       (let* (($entry (index-atom $table $i)) ($n (- $fuel 1)))
         (if (== (get-metatype $entry) Expression)
           (let ($op $args) (decons-atom $entry)
             (case $op
               ((lam
                 (if (== (size-atom $args) 1)
                   (case (tf:cell-atoms $table $i (car-atom $args) (+ $d 1) $n)
                     (((Read $b $m)
                       (if (or (== $b Bad) (== $b Fallback)) (Read $b $m)
                           (Read (str:concat "((sym \"Lam\") " (str:concat $b ")")) $m)))
                      ($bad $bad)))
                   (Outside cell)))
                (bound
                 (if (== (size-atom $args) 1)
                   (let $j (car-atom $args)
                     (if (and (>= $j 0) (< $j $d))
                         (Read (str:concat "((sym \"idx\") (gnd \"" (str:concat (str:number->string $j) "\"))")) $n)
                         (Read Bad $n)))
                   (Outside cell)))
                (app
                 (if (if (not (== $args ())) (== (car-atom $args) "@tuple") False)
                     (tf:cell-tuple $table $i (cdr-atom $args) $d $n)
                     (Outside cell)))
                ($other (Outside cell)))))
           (Read Fallback $n))))))

(= (tf:cell-tuple $table $bound $idxs $d $fuel)
   (if (== $idxs ()) (Read Fallback $fuel)
     (let ($h $tail) (decons-atom $idxs)
       (if (or (< $h 1) (>= $h $bound)) (Outside reference)
         (if (<= $fuel 0) (Pending output)
           (let* (($label (index-atom $table $h)) ($n (- $fuel 1)))
             (if (not (== (get-type $label) (Typed String))) (Read Fallback $n)
               (if (== $tail ())
                 (case $label
                   (("Params" (Read "((sym \"Params\"))" $n))
                    ("Indices" (Read "((sym \"Indices\"))" $n))
                    ($other (Read (tf:atoms-name $other) $n))))
                 (case $label
                   (("App"
                     (if (== (size-atom $tail) 2)
                       (let ($a $b) $tail
                         (case (tf:cell-atoms $table $bound $a $d $n)
                           (((Read $sa $n1)
                             (if (or (== $sa Bad) (== $sa Fallback)) (Read $sa $n1)
                               (case (tf:cell-atoms $table $bound $b $d $n1)
                                 (((Read $sb $n2)
                                   (if (or (== $sb Bad) (== $sb Fallback)) (Read $sb $n2)
                                       (Read (str:concat "((sym \"App\") " (str:concat $sa (str:concat " " (str:concat $sb ")")))) $n2)))
                                  ($bad $bad)))))
                            ($bad $bad))))
                       (Read Fallback $n)))
                    ("Succ"
                     (if (== (size-atom $tail) 1)
                       (case (tf:cell-atoms $table $bound (car-atom $tail) $d $n)
                         (((Read $sa $n1)
                           (if (or (== $sa Bad) (== $sa Fallback)) (Read $sa $n1)
                               (Read (str:concat "((sym \"succ\") " (str:concat $sa ")")) $n1)))
                          ($bad $bad)))
                       (Read Fallback $n)))
                    ("Sort"
                     (if (== (size-atom $tail) 1)
                       (case (tf:cell-height $table $bound (car-atom $tail) $n)
                         (((Read $hval $n1)
                           (if (< $hval 0) (Read Fallback $n1)
                               (Read (str:concat "((sym \"Sort\") (gnd \"" (str:concat (str:number->string $hval) "\"))")) $n1)))
                          ($bad $bad)))
                       (Read Fallback $n)))
                    ("BareLambda"
                     (if (== (size-atom $tail) 1)
                       (let $lam_i (car-atom $tail)
                         (if (or (< $lam_i 1) (>= $lam_i $bound)) (Outside reference)
                           (if (<= $n 0) (Pending output)
                             (let $le (index-atom $table $lam_i)
                               (if (and (== (get-metatype $le) Expression) (and (== (size-atom $le) 2) (== (car-atom $le) lam)))
                                 (case (tf:cell-atoms $table $lam_i (index-atom $le 1) (+ $d 1) (- $n 1))
                                   (((Read $sb $n1)
                                     (if (or (== $sb Bad) (== $sb Fallback)) (Read $sb $n1)
                                         (Read (str:concat "((sym \"Lam\") " (str:concat $sb ")")) $n1)))
                                    ($bad $bad)))
                                 (Read Fallback (- $n 1)))))))
                       (Read Fallback $n)))
                    ("ZeroCase"
                     (if (== (size-atom $tail) 1)
                       (case (tf:cell-atoms $table $bound (car-atom $tail) $d $n)
                         (((Read $sb $n1)
                           (if (or (== $sb Bad) (== $sb Fallback)) (Read $sb $n1)
                               (Read (str:concat "((sym \"Case\") (sym \"zero\") " (str:concat $sb ")")) $n1)))
                          ($bad $bad)))
                       (Read Fallback $n)))
                    ("NextCase"
                     (if (== (size-atom $tail) 1)
                       (case (tf:cell-atoms $table $bound (car-atom $tail) $d $n)
                         (((Read $sb $n1)
                           (if (or (== $sb Bad) (== $sb Fallback)) (Read $sb $n1)
                               (Read (str:concat "((sym \"Case\") (sym \"succ\") " (str:concat $sb ")")) $n1)))
                          ($bad $bad)))
                       (Read Fallback $n)))
                    ("WrittenJ"
                     (if (== (size-atom $tail) 6)
                       (case (tf:cell-list $table $bound $tail $d $n)
                         (((Read $xs $n1)
                           (if (or (== $xs Bad) (== $xs Fallback)) (Read $xs $n1)
                               (Read (str:concat "((sym \"J\") " (str:concat (str:join " " $xs) ")")) $n1)))
                          ($bad $bad)))
                       (Read Fallback $n)))
                    ($other
                      (if (if (== (size-atom $tail) 2) (tf:is-lam-entry $table $bound (index-atom $tail 1)) False)
                        (if (== $other "ABTChainV1") (Read Fallback $n)
                          (let* (($ai (index-atom $tail 0)) ($bi (index-atom $tail 1))
                                 ($body (index-atom (index-atom $table $bi) 1))
                                 ($nm (tf:atoms-name $other)))
                            (if (== $nm Fallback) (Read Fallback $n)
                              (case (tf:cell-atoms $table $bound $ai $d $n)
                                (((Read $sa $n1)
                                  (if (or (== $sa Bad) (== $sa Fallback)) (Read $sa $n1)
                                    (if (<= $n1 0) (Pending output)
                                      (case (tf:cell-atoms $table $bi $body (+ $d 1) (- $n1 1))
                                        (((Read $sb $n2)
                                          (if (or (== $sb Bad) (== $sb Fallback)) (Read $sb $n2)
                                            (if (or (== $other "Pi") (or (== $other "Lam") (== $other "Sigma")))
                                              (Read (str:concat "(" (str:concat $nm (str:concat " " (str:concat $sa (str:concat " " (str:concat $sb ")")))))) $n2)
                                              (Read (str:concat "(" (str:concat $nm (str:concat " " (str:concat $sa (str:concat " ((sym \"Lam\") " (str:concat $sb "))")))))) $n2))))
                                         ($bad $bad))))))
                                 ($bad $bad))))))
                        (if (tf:is-binder-name $other) (Read Fallback $n)
                          (let $nm (tf:atoms-name $other)
                            (if (== $nm Fallback) (Read Fallback $n)
                              (case (tf:cell-list $table $bound $tail $d $n)
                                (((Read $xs $n1)
                                  (if (or (== $xs Bad) (== $xs Fallback)) (Read $xs $n1)
                                      (Read (str:concat "(" (str:concat $nm (str:concat " " (str:concat (str:join " " $xs) ")")))) $n1)))
                                 ($bad $bad))))))))))))))))))

(= (tf:outputs-read $proof $budget)
   (let* (($table (index-atom $proof 1)) ($root (theory:last $proof))
          ($i (index-atom (index-atom $root 1) 3)))
      (if (and (> $i 0) (< $i (size-atom $table)))
        (case (index-atom $table $i)
           (((app "arguments") (Read () $budget))
            ($entry (if (and (== (car-atom $entry) app) (== (index-atom $entry 1) "arguments"))
                      (case (tf:cell-list $table $i (cdr-atom (cdr-atom $entry)) 0 $budget)
                        (((Read $strs $n)
                          (if (or (== $strs Bad) (== $strs Fallback))
                              (case (theory:outputs $proof $budget)
                                (((Read $raw $m) (Read (map-atom $raw $x (theory:read-result $x)) $m))
                                 ($bad $bad)))
                              (let $txt (str:concat "(" (str:concat (str:join " " $strs) ")"))
                                (case (scope:generalize (source:read atoms $txt))
                                  (((Contextual 0 (Source (Record $checked))) (Read $checked $n))
                                   ($bad (case (theory:outputs $proof $budget)
                                           (((Read $raw $m) (Read (map-atom $raw $x (theory:read-result $x)) $m))
                                            ($b2 $b2)))))))))
                         ($bad $bad)))
                      (Outside outputs)))))
        (Outside outputs))))

(= (tf:select-shared $name $inputs $budget)
   (if (not (theory:installed $name)) (Outside theory)
     (let $in_txt (tf:atoms-text $inputs)
       (case (tf:preflight-with-text $inputs $budget $in_txt)
         ((Ok
           (let $row (tf:question-mode-fast $name $inputs True)
             (if (== $row False) (Outside judgment)
               (let* (($disc_prog (tf:one-text $name (car-atom $inputs)))
                      ($in_goal (tf:question-for-from-text $name $inputs $row $in_txt))
                      ($disc_cmd (cons-atom derive (union-atom $in_goal (quote ((shared))))))
                      ($disc_raw (case (tf:command-text-once $disc_prog $disc_cmd)
                                   (((Command $t) (transform:outcomes $t (format-args "budget={}" ($budget))))
                                    ($bad $bad)))))
                 (case (theory:from-trace $name $disc_raw)
                   (((Candidates ($proof))
                     (case (tf:outputs-read $proof $budget)
                       (((Read $results $n)
                         (let* (($full (union-atom $inputs $results))
                                ($res_wrap (cons-atom Results $results))
                                ($res_txt (tf:atoms-text $res_wrap))
                                ($out_cost (tf:level-cost-from-text $res_wrap $res_txt))
                                ($in_cost (tf:level-cost-from-text $inputs $in_txt))
                                ($pf_full (if (== (car-atom $inputs) Sort)
                                              (theory:preflight $full $budget)
                                              (if (not (theory:closed $results)) (Outside open)
                                                (if (or (< $out_cost 0) (< $in_cost 0)) (Outside level)
                                                  (if (> (+ $in_cost $out_cost) $budget) (Pending level) Ok))))))
                           (if (not (== $pf_full Ok)) $pf_full
                             (if (not (theory:closed (quote (Replay $proof)))) (Outside open)
                               (if (not (== (size-atom $results) (- (size-atom (index-atom $row 3)) 1)))
                                   (Outside judgment)
                                   (let* (($out_goal (tf:lower-outputs-from-text $name $results $row (- (size-atom $inputs) 1) $res_txt))
                                          ($full_goal (union-atom $in_goal $out_goal))
                                          ($rep_prog (tf:text $name)))
                                     ; $in_goal already passed source:write metta in tf:command-text-once above.
                                     (case (tf:check-article $name $rep_prog $full_goal $out_goal $proof $budget)
                                       (((Checked $ok) (quote (Derived $name $full $proof)))
                                        ($bad $bad)))))))))
                        ($bad $bad))))
                    ((Candidates $other) (Outside selection))
                    ((NotDerived $n) (Pending selection))
                    ($bad $bad)))))))
          ($bad $bad))))))

(= (tf:replay $name $claim $article $budget)
   (if (not (theory:installed $name)) (Outside theory)
     (let $c_txt (tf:atoms-text $claim)
       (case (tf:preflight-with-text $claim $budget $c_txt)
         ((Ok
           (if (not (theory:closed (quote (Replay $article)))) (Outside open)
             (let $row (tf:question-mode-fast $name $claim False)
               (if (== $row False) (Outside judgment)
                 (let* (($prog (tf:text $name))
                        ($goal (tf:question-for-from-text $name $claim $row $c_txt)))
                   (tf:check-article $name $prog $goal $goal $article $budget))))))
          ($bad $bad))))))
"""

FAST_IFACE_EXTRA = r"""
; === General canonical-atoms frame, wrapping and book encoding ===

(= (interface:fi-plain $s)
   (and (== (str:find-index "\"" $s) -1)
        (and (== (str:find-index "\\" $s) -1)
             (== (str:find-index "\n" $s) -1))))

(= (interface:fi-sym $s)
   (if (interface:fi-plain $s) (str:concat "(sym \"" (str:concat $s "\")")) Fallback))

(= (interface:fi-atoms-ast $val)
   (let $txt (source:write atoms (quote (Source (Record $val))))
     (if (== (get-type $txt) (Typed String))
       (case (source:read metta $txt)
         (((Source (Record $ast)) $ast)
          ($bad Fallback)))
       Fallback)))

(= (interface:fi-index $env $name)
   (foldl-atom (range-atom 0 (size-atom $env)) Absent $slot $k
     (let (Slot $label $role $type) (index-atom $env $k)
        (if (== $name $label) (At $k $role) $slot))))

(= (interface:fi-invoke $local $idx $args)
   (foldl-atom $args
     (str:concat "((sym \"idx\") (gnd \"" (str:concat (str:number->string (+ $local $idx)) "\"))"))
     $f $x
     (str:concat "((sym \"App\") " (str:concat $f (str:concat " " (str:concat $x ")"))))))

(= (interface:fi-bdelta $op $arity $i)
   (case $op
     (("Lam" (if (and (== $arity 1) (== $i 0)) 1 (if (and (== $arity 2) (== $i 1)) 1 0)))
      ("Pi" (if (and (== $arity 2) (== $i 1)) 1 0))
      ("Sigma" (if (and (== $arity 2) (== $i 1)) 1 0))
      ("ABTChainV1" (if (and (== $arity 2) (== $i 1)) 1 0))
      ("ABTLetScopeV1" (if (and (== $arity 1) (== $i 0)) 1 0))
      ($other 0))))

(= (interface:fi-reserved $label)
   (if (== (get-metatype $label) Symbol)
     (case (str:symbol->string $label)
       (("App" True) ("Pi" True) ("Sigma" True) ("Lam" True) ("succ" True)
        ("ABTChainV1" True) ("ABTLetScopeV1" True) ("idx" True)
        ("quote" True) ("IndG" True) ("Ref" True) ($other False)))
     False))

(= (interface:fi-indg-op $tail)
   (case $tail
     ((($name $prefix $motive $rows $is $t)
       (case $name
         (((sym $F_s)
           (let* (($F (str:string->symbol $F_s))
                  ($arms (map-atom (cdr-atom $rows) $row
                    (case $row
                      ((((sym "Case") (sym $c_s) $body) (Arm (str:string->symbol $c_s) $body))
                       ($bad BadArm)))))
                  ($bad (filter-atom $arms $a (== $a BadArm))))
             (if (== $bad ())
               (let* (($labels (map-atom $arms (Arm $k $b) $k))
                      ($methods (map-atom $arms (Arm $k $b) $b))
                      ($ps (cdr-atom $prefix))
                      ($iss (cdr-atom $is))
                      ($tail_v (union-atom $iss (cons-atom $t ())))
                      ($vals (union-atom $ps (cons-atom $motive (union-atom $methods $tail_v)))))
                 (Operands (Eliminate $F $labels) $vals))
               Fallback)))
          ($bad Fallback))))
      ($bad Fallback))))

(= (interface:fi-bad-any $xs)
   (foldl-atom $xs False $b $s (or $b (== $s Fallback))))

(= (interface:fi-enc-head $env $local $head_sym $head_str $args)
   (if (== $head_str "Ref")
     (if (== $args ()) Fallback
       (let ($first $rest) (decons-atom $args)
         (case $first
           (((sym $key_s)
             (case (interface:fi-index $env (str:string->symbol $key_s))
               (((At $idx $role)
                 (if (interface:reference $role)
                   (let $rstrs (map-atom $rest $x (interface:fi-enc $env $local $x))
                     (if (interface:fi-bad-any $rstrs) Fallback (interface:fi-invoke $local $idx $rstrs)))
                   Fallback))
                ($other Fallback))))
            ($other Fallback)))))
     (case (interface:fi-index $env $head_sym)
       (((At $idx $role)
         (if (interface:reference $role) Fallback
           (let $astrs (map-atom $args $x (interface:fi-enc $env $local $x))
             (if (interface:fi-bad-any $astrs) Fallback (interface:fi-invoke $local $idx $astrs)))))
        ($other
          (let* (($k (size-atom $args))
                 ($h (interface:fi-sym $head_str)))
            (if (== $h Fallback) Fallback
              (if (== $k 0) (str:concat "(" (str:concat $h ")"))
                (let $astrs (map-atom (range-atom 0 $k) $i
                              (let $delta (interface:fi-bdelta $head_str $k $i)
                                (interface:fi-enc $env (+ $local $delta) (index-atom $args $i))))
                  (if (interface:fi-bad-any $astrs) Fallback
                    (str:concat "(" (str:concat $h (str:concat " " (str:concat (str:join " " $astrs) ")"))))))))))))))

(= (interface:fi-enc $env $local $node)
   (case $node
     (((sym $s)
       (let $sym (str:string->symbol $s)
         (case (interface:fi-index $env $sym)
           (((At $idx $role)
             (if (interface:reference $role) (interface:fi-sym $s) (interface:fi-invoke $local $idx ())))
            ($other (interface:fi-sym $s))))))
      ((gnd $s) (if (interface:fi-plain $s) (str:concat "(gnd \"" (str:concat $s "\")")) Fallback))
      ((str $s) (if (interface:fi-plain $s) (str:concat "(str \"" (str:concat $s "\")")) Fallback))
      (() Fallback)
      (((sym "idx") (gnd $s))
        (str:concat "((sym \"idx\") (gnd \"" (str:concat $s "\"))")))
      (((sym "App") $f $x)
        (let* (($sf (interface:fi-enc $env $local $f)) ($sx (interface:fi-enc $env $local $x)))
          (if (or (== $sf Fallback) (== $sx Fallback)) Fallback
              (str:concat "((sym \"App\") " (str:concat $sf (str:concat " " (str:concat $sx ")")))))))
      (((sym "Pi") $a $b)
        (let* (($sa (interface:fi-enc $env $local $a)) ($sb (interface:fi-enc $env (+ $local 1) $b)))
          (if (or (== $sa Fallback) (== $sb Fallback)) Fallback
              (str:concat "((sym \"Pi\") " (str:concat $sa (str:concat " " (str:concat $sb ")")))))))
      (((sym "Sigma") $a $b)
        (let* (($sa (interface:fi-enc $env $local $a)) ($sb (interface:fi-enc $env (+ $local 1) $b)))
          (if (or (== $sa Fallback) (== $sb Fallback)) Fallback
              (str:concat "((sym \"Sigma\") " (str:concat $sa (str:concat " " (str:concat $sb ")")))))))
      (((sym "Lam") $a $b)
        (let* (($sa (interface:fi-enc $env $local $a)) ($sb (interface:fi-enc $env (+ $local 1) $b)))
          (if (or (== $sa Fallback) (== $sb Fallback)) Fallback
              (str:concat "((sym \"Lam\") " (str:concat $sa (str:concat " " (str:concat $sb ")")))))))
      (((sym "Lam") $b)
        (let $sb (interface:fi-enc $env (+ $local 1) $b)
          (if (== $sb Fallback) Fallback
              (str:concat "((sym \"Lam\") " (str:concat $sb ")")))))
      (((sym "succ") $x)
        (let $sx (interface:fi-enc $env $local $x)
          (if (== $sx Fallback) Fallback
              (str:concat "((sym \"succ\") " (str:concat $sx ")")))))
      ($xs
        (let ($op $args) (decons-atom $xs)
          (case $op
            (((sym "quote") Fallback)
             ((sym "IndG")
              (case (interface:fi-indg-op $args)
                (((Operands $key $vals)
                  (case (interface:fi-index $env $key)
                    (((At $idx $role)
                      (if (interface:reference $role) Fallback
                        (let $vstrs (map-atom $vals $v (interface:fi-enc $env $local $v))
                          (if (interface:fi-bad-any $vstrs) Fallback (interface:fi-invoke $local $idx $vstrs)))))
                     ($other Fallback))))
                 ($bad Fallback))))
             ((sym $s) (interface:fi-enc-head $env $local (str:string->symbol $s) $s $args))
             ($other Fallback))))))))

(= (interface:fi-enc-term $env $term)
   (let $ast (interface:fi-atoms-ast $term)
     (if (== $ast Fallback) Fallback (interface:fi-enc $env 0 $ast))))

(= (interface:fi-enc-accept $env $local $n $ast)
   (if (== $n 0) (interface:fi-enc $env $local $ast)
     (case $ast
       ((((sym "Lam") $body)
         (let $inner (interface:fi-enc-accept $env (+ $local 1) (- $n 1) $body)
           (if (== $inner Fallback) Fallback
             (str:concat "((sym \"Accept\") ((sym \"Lam\") " (str:concat $inner "))")))))
        ($other Fallback)))))

(= (interface:fi-prepare $slots)
   (foldl-atom $slots (FFrame () ()) $frame (Slot $label $role $type)
     (case $frame
       (((FFrame $env $doms)
         (if (interface:fi-reserved $label) Fallback
           (let $ds (interface:fi-enc-term $env $type)
             (if (== $ds Fallback)
                 Fallback
                 (FFrame (cons-atom (quote (Slot $label $role $type)) $env) (cons-atom $ds $doms))))))
        ($bad $bad)))))

(= (interface:fi-wrap-str $doms $op_s $body_s)
   (foldl-atom $doms $body_s $acc $d
     (str:concat "((sym \"" (str:concat $op_s (str:concat "\") " (str:concat $d (str:concat " " (str:concat $acc ")"))))))))

(= (interface:fi-parse-closed $txt)
   (case (scope:generalize (source:read atoms $txt))
     (((Contextual 0 (Source (Record $checked))) (Closed $checked))
      ($bad Fallback))))

(= (interface:fi-rows $env $laws $count)
   (let $depth (foldl-atom (range-atom 0 $count) "(sym \"FirstRow\")"
                 $prev $i (str:concat "((sym \"AfterRow\") " (str:concat $prev ")")))
     (foldl-atom (reverse $laws) "(sym \"EndRows\")"
       $tail (Law $label $n $rule $query)
       (if (== $tail Fallback) Fallback
         (let $ast (interface:fi-atoms-ast $rule)
           (if (== $ast Fallback) Fallback
             (let $acc (interface:fi-enc-accept $env 0 $n $ast)
               (if (== $acc Fallback) Fallback
                 (let $step (str:concat "((sym \"AtIndices\") " (str:concat $depth (str:concat " " (str:concat $acc ")"))))
                   (str:concat "((sym \"Row\") " (str:concat $step (str:concat " " (str:concat $tail ")")))))))))))))

(= (interface:fi-enter $m $env $slot $cut_s)
   (let (Slot $label $role $T) $slot
     (case $label
       (((Eliminate $F $order)
         (let (Layout $p $labels $n $level) $role
           (case (principle:slice $m $F $level $order All)
             (((Equations $type $laws)
               (if (== $type $T)
                 (let $rs (interface:fi-rows $env $laws $n)
                   (if (== $rs Fallback) Fallback
                     (str:concat "((sym \"Operation\") " (str:concat $rs (str:concat " ((sym \"Lam\") " (str:concat $cut_s "))"))))))
                 Fallback))
              ($bad Fallback)))))
        ($ordinary
          (let $body
            (case $role
              (((Visible $value)
                (let $tm (interface:fi-enc-term (cons-atom $slot $env) $value)
                  (if (== $tm Fallback)
                      Fallback
                      (str:concat "((sym \"LocalBody\") ((sym \"idx\") (gnd \"0\")) " (str:concat $tm (str:concat " " (str:concat $cut_s ")")))))))
               ($other $cut_s)))
            (if (== $body Fallback) Fallback
              (str:concat "((sym \"Parameter\") ((sym \"Lam\") " (str:concat $body "))")))))))))

(= (interface:fi-book-str $m $env)
   (foldl-atom $env (BState $env "(sym \"EmptyInterface\")") $st $_
     (case $st
       (((BState $rem $cut_s)
         (if (== $cut_s Fallback) Fallback
           (let ($slot $prev) (decons-atom $rem)
             (let $next (interface:fi-enter $m $prev $slot $cut_s)
               (if (== $next Fallback) Fallback (BState $prev $next))))))
        ($bad $bad)))))

(= (interface:fi-course-goal $m $f $full $judgment $count $reading $used $slots)
   (case (interface:fi-prepare $slots)
     (((FFrame $env $doms)
       (let* (($s_full (interface:fi-enc-term $env $full))
              ($s_f (interface:fi-enc-term $env $f))
              ($s_read (interface:fi-enc-term $env $reading)))
         (if (or (== $s_full Fallback) (or (== $s_f Fallback) (== $s_read Fallback)))
             (interface:orig-course-goal $m $f $full $judgment $count $reading $used $slots)
             (case (interface:fi-book-str $m $env)
               (((BState () $s_book)
                 (let* (($w_val (interface:fi-wrap-str $doms "Lam" $s_full))
                        ($w_hd  (interface:fi-wrap-str $doms "Lam" $s_f))
                        ($w_res (interface:fi-wrap-str $doms "Pi"  $s_read))
                        ($all_txt (str:concat "(" (str:concat $s_book (str:concat " " (str:concat $w_val (str:concat " " (str:concat $w_hd (str:concat " " (str:concat $w_res ")"))))))))))
                   (case (interface:fi-parse-closed $all_txt)
                     (((Closed ($book $value $head $result))
                       (quote (Goal $used $slots ($judgment $book $value $count $head $result))))
                      ($bad (interface:orig-course-goal $m $f $full $judgment $count $reading $used $slots))))))
                ($bad (interface:orig-course-goal $m $f $full $judgment $count $reading $used $slots)))))))
      ($bad (interface:orig-course-goal $m $f $full $judgment $count $reading $used $slots)))))
"""


def check(condition, detail):
    if not condition:
        raise SystemExit(f"FAIL: {detail}")


def line_paren_delta(line):
    delta = 0
    in_str = False
    esc = False
    for ch in line:
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
        else:
            if ch == ";":
                break
            if ch == '"':
                in_str = True
            elif ch == "(":
                delta += 1
            elif ch == ")":
                delta -= 1
    return delta


def audit_relay_source(text, label):
    """Verify balanced parentheses and absence of ambient/effect tokens."""
    depth = 0
    in_str = False
    esc = False
    for lineno, line in enumerate(text.splitlines(), 1):
        if line.startswith("(= (") and depth != 0:
            check(False, f"unclosed form before {label} line {lineno} (depth={depth})")
        code = []
        for ch in line:
            if in_str:
                if esc:
                    esc = False
                elif ch == "\\":
                    esc = True
                elif ch == '"':
                    in_str = False
            else:
                if ch == ";":
                    break
                code.append(ch)
                if ch == '"':
                    in_str = True
                elif ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    check(depth >= 0, f"unmatched ')' in {label} line {lineno}")
        for tok in "".join(code).replace("(", " ").replace(")", " ").split():
            for pref in FORBIDDEN_PREFIXES:
                check(not tok.startswith(pref), f"forbidden token {tok!r} in {label} line {lineno}")
            for bad in FORBIDDEN_EXACT:
                check(tok != bad, f"forbidden token {tok!r} in {label} line {lineno}")
    check(depth == 0 and not in_str, f"unbalanced syntax in {label} (depth={depth})")


def replace_defs(src, replacements):
    out = []
    skip = 0
    seen = set()
    for line in src.splitlines():
        if skip > 0:
            skip += line_paren_delta(line)
            check(skip >= 0, "unbalanced parens while skipping overridden def")
            continue
        s = line.strip()
        if s.startswith("(= ("):
            head = s[4:].split()[0].rstrip(")")
            if head in replacements:
                seen.add(head)
                skip = line_paren_delta(line)
                check(skip >= 0, f"unbalanced override start for {head}")
                continue
        out.append(line)
    check(skip == 0, "unterminated skipped definition")
    check(seen == set(replacements), f"missing overridden heads: {set(replacements) - seen}")
    return "\n".join(out) + "\n" + "\n".join(replacements.values()) + "\n"


class Workspaces:
    """Isolated temporary workspaces for baseline, candidate, and phase probes."""

    def __init__(self):
        audit_relay_source(FAST_THEORY_EXTRA, "FAST_THEORY_EXTRA")
        audit_relay_source(FAST_IFACE_EXTRA, "FAST_IFACE_EXTRA")
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        self.base_dir = self.root / "base"
        self.fast_dir = self.root / "fast"
        self.probe_dir = self.root / "probe"
        mod_forms = extract_module_forms(
            (ROOT / "lib/relay/modules.metta").read_text(),
            ("theory", "judgment", "interface"),
        )
        all_files = []
        for mod_name in ("theory", "judgment", "interface"):
            for fn in module_source_files(mod_forms[mod_name]):
                if fn not in all_files:
                    all_files.append(fn)
        prod_mod_lines = "\n".join(mod_forms[m] for m in ("theory", "judgment", "interface")) + "\n"
        probe_mod_lines = (
            mod_forms["theory"] + "\n"
            + mod_forms["judgment"] + "\n"
            + strip_module_exports(mod_forms["interface"]) + "\n"
        )
        for d in (self.base_dir, self.fast_dir, self.probe_dir):
            d.mkdir()
            for fn in all_files:
                (d / fn).write_text((ROOT / "lib" / fn).read_text())

        (self.base_dir / "modules.metta").write_text(prod_mod_lines)
        (self.fast_dir / "modules.metta").write_text(prod_mod_lines)
        (self.probe_dir / "modules.metta").write_text(probe_mod_lines)

        # Install candidate overrides ONLY inside self.fast_dir.
        rt_fast = replace_defs((ROOT / "lib/relay_theory.metta").read_text(), {
            "theory:replay": "(= (theory:replay $name $claim $article $budget) (tf:replay $name $claim $article $budget))",
        }) + FAST_THEORY_EXTRA
        rs_fast = replace_defs((ROOT / "lib/relay_synthesis.metta").read_text(), {
            "theory:select-shared": "(= (theory:select-shared $name $inputs $budget) (tf:select-shared $name $inputs $budget))",
        })
        ri_fast = (ROOT / "lib/relay_interface.metta").read_text() + "\n" + FAST_IFACE_EXTRA
        rc_src = (ROOT / "lib/relay_courses.metta").read_text()
        check(rc_src.count("(= (interface:course-goal ") == 1,
              "expected unique interface:course-goal definition in relay_courses.metta")
        rc_fast = (
            rc_src.replace("(= (interface:course-goal ", "(= (interface:orig-course-goal ", 1)
            + "\n(= (interface:course-goal $m $f $full $judgment $count $reading $used $slots)\n"
            "   (interface:fi-course-goal $m $f $full $judgment $count $reading $used $slots))\n"
        )
        (self.fast_dir / "relay_theory.metta").write_text(rt_fast)
        (self.fast_dir / "relay_synthesis.metta").write_text(rs_fast)
        (self.fast_dir / "relay_interface.metta").write_text(ri_fast)
        (self.fast_dir / "relay_courses.metta").write_text(rc_fast)

    def close(self):
        self._tmp.cleanup()

    def dir_for(self, mode):
        if mode == "base":
            return self.base_dir
        if mode == "fast":
            return self.fast_dir
        if mode == "probe":
            return self.probe_dir
        raise ValueError(f"unknown workspace mode: {mode}")

    def run(self, binary, mode, source_text, timeout=120):
        prog = self.dir_for(mode) / "driver.metta"
        prog.write_text(source_text)
        p = subprocess.run(
            [str(binary), "--quiet", "--lang", "relay", str(prog)],
            cwd=ROOT, text=True, capture_output=True, timeout=timeout,
        )
        check(p.returncode == 0 and not p.stderr,
              f"{mode} run failed (rc={p.returncode}): {p.stderr[:300]} | {p.stdout[:300]}")
        return p.stdout

    def measure_perf(self, binary, mode, source_text, timeout=180):
        prog = self.dir_for(mode) / "bench.metta"
        prog.write_text(source_text)
        cmd = [
            "perf", "stat", "-x,", "-e", "instructions:u", "--",
            "/usr/bin/time", "-f", "%M,RSS,",
            str(binary), "--quiet", "--lang", "relay", str(prog),
        ]
        t0 = perf_counter()
        p = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True, timeout=timeout)
        secs = perf_counter() - t0
        check(p.returncode == 0,
              f"{mode} perf failed (rc={p.returncode}): {p.stderr[:300]} | {p.stdout[:300]}")
        ins_rows = []
        rss_rows = []
        extra = []
        for ln in p.stderr.splitlines():
            if ",instructions:u," in ln:
                ins_rows.append(int(ln.split(",")[0]))
            elif ",RSS," in ln:
                rss_rows.append(int(ln.split(",")[0]))
            elif ln.strip():
                extra.append(ln)
        check(not extra, f"unexpected stderr in {mode} perf: {extra[:3]}")
        check(len(ins_rows) == 1 and len(rss_rows) == 1,
              f"could not parse perf/time output: {p.stderr[:300]}")
        return ins_rows[0], rss_rows[0], secs, p.stdout

    def measure_memcheck(self, binary, mode, source_text, timeout=300):
        prog = self.dir_for(mode) / "alloc.metta"
        prog.write_text(source_text)
        cmd = [
            "valgrind", "--tool=memcheck", "--leak-check=no", "--undef-value-errors=no",
            str(binary), "--quiet", "--lang", "relay", str(prog),
        ]
        p = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True, timeout=timeout)
        check(p.returncode == 0,
              f"{mode} memcheck failed (rc={p.returncode}): {p.stderr[:300]}")
        m = re.search(
            r"total heap usage:\s*([\d,]+)\s*allocs,\s*([\d,]+)\s*frees,\s*([\d,]+)\s*bytes allocated",
            p.stderr,
        )
        check(m is not None, f"could not parse memcheck heap usage: {p.stderr[:300]}")
        allocs = int(m.group(1).replace(",", ""))
        cum_bytes = int(m.group(3).replace(",", ""))
        return allocs, cum_bytes, p.stdout

    def measure_massif(self, binary, mode, source_text, tag, timeout=300):
        prog = self.dir_for(mode) / f"massif_{tag}.metta"
        prog.write_text(source_text)
        mf = self.root / f"{mode}_{tag}.massif"
        cmd = [
            "valgrind", "--tool=massif", "--detailed-freq=2", "--max-snapshots=200",
            f"--massif-out-file={mf}",
            str(binary), "--quiet", "--lang", "relay", str(prog),
        ]
        p = subprocess.run(cmd, cwd=ROOT, text=True, capture_output=True, timeout=timeout)
        check(p.returncode == 0,
              f"{mode} massif failed (rc={p.returncode}): {p.stderr[:300]}")
        return parse_massif_peak(mf.read_text())


def parse_massif_peak(raw_text):
    """Parse the exact heap_tree=peak snapshot directly from Valgrind Massif output."""
    parts = re.split(r"(?m)^#-----------\nsnapshot=(\d+)\n#-----------\n", raw_text)
    peak_snap = None
    peak_body = None
    for idx in range(1, len(parts), 2):
        snap_n = int(parts[idx])
        body = parts[idx + 1]
        if "\nheap_tree=peak\n" in body:
            peak_snap = snap_n
            peak_body = body
            break
    check(peak_body is not None, "could not find heap_tree=peak snapshot in Massif output")

    def field_int(key):
        m = re.search(rf"(?m)^{key}=(\d+)$", peak_body)
        check(m is not None, f"missing {key} in Massif peak snapshot {peak_snap}")
        return int(m.group(1))

    useful_bytes = field_int("mem_heap_B")
    extra_bytes = field_int("mem_heap_extra_B")
    stacks_bytes = field_int("mem_stacks_B")
    total_bytes = useful_bytes + extra_bytes + stacks_bytes
    tree_lines = peak_body.split("\nheap_tree=peak\n", 1)[1].splitlines()

    top_sites = []
    arena_by_fn = {}
    stack = [(0, False)]
    in_arena = False
    node_re = re.compile(r"^(\s*)n(\d+):\s+(\d+)\s+(?:0x[0-9A-Fa-f]+:\s+([^\s(]+).*|(.*))$")
    for ln in tree_lines[1:]:
        m = node_re.match(ln)
        if not m:
            continue
        depth = len(m.group(1))
        nbytes = int(m.group(3))
        fn = m.group(4)
        while stack and stack[-1][0] >= depth:
            stack.pop()
        parent_is_arena = stack[-1][1] if stack else False
        is_arena_fn = bool(fn) and fn.startswith("arena_")
        if depth == 1:
            in_arena = is_arena_fn
            if fn:
                top_sites.append((100.0 * nbytes / max(1, total_bytes), nbytes, fn))
        elif in_arena and parent_is_arena and fn and not is_arena_fn:
            arena_by_fn[fn] = arena_by_fn.get(fn, 0) + nbytes
        stack.append((depth, is_arena_fn))

    top_sites.sort(key=lambda r: r[1], reverse=True)
    arena_sites = sorted(
        ((100.0 * b / max(1, total_bytes), b, f"arena:{fn}") for fn, b in arena_by_fn.items()),
        key=lambda r: r[1],
        reverse=True,
    )
    return {
        "snapshot": peak_snap,
        "total_bytes": total_bytes,
        "useful_bytes": useful_bytes,
        "sites": top_sites,
        "arena_sites": arena_sites,
    }


def build_stage_probes(prefix, args_var):
    """Build cumulative Relay stages isolating every cold-proof component."""
    imports = (
        "\n!(import! &self interface)\n"
        "!(import! &self theory)\n"
        "!(import! &self judgment)\n"
        "!(import! &self lib_module)\n"
        "!(import! &self relay (reverse))\n"
    )
    p = prefix + imports
    s1a = f"""
!(bind! &s1 (let* (($h &head) ($xs {args_var})
                   ((Judged $key $q (Spine $path $T Done)) (math:review &m (quote (type:spine $h $xs))))
                   ($ds (map-atom $path $s (judgment:domain $s)))
                   ($full (foldl-atom $xs $h $g $x (quote (App $g $x))))
                   ($reading (foldl-atom (reverse $ds) $T $tail $A (quote (Pi $A $tail))))
                   ($count (foldl-atom $xs FirstRow $acc $_ (AfterRow $acc))))
              (quote (S1 $full $reading $count))))
"""
    s1b = s1a + """
!(bind! &s1u (let (S1 $full $reading $count) &s1
               (let* (((Answers ((Uses $names))) (module:query &m (quote (type:uses $full Infer (Opening () (Without ()))))))
                      ((Answers ($all)) (module:query &m (quote (type:declarations)))))
                 (quote (U $names $all)))))
"""
    s1c = s1b + """
!(bind! &s1c (let* (((S1 $full $reading $count) &s1) ((U $names $all) &s1u))
               (interface:chosen &m $all $full $reading $names New)))
"""
    s1d = s1c + """
!(bind! &p-frame (let* (((S1 $full $reading $count) &s1) ((Chosen $used $slots) &s1c) ($h &head))
                   (interface:course-goal &m $h $full courseUnder $count $reading $used $slots)))
"""
    s2a = s1d + """
!(bind! &s2a (let (Goal $used $slots ($rel $book $value $count $head $result)) &p-frame
               (let* (($inputs (quote ($rel $book $value $count)))
                      ($ok (theory:preflight $inputs 2000000)))
                 (quote (PF $ok $inputs)))))
"""
    s2b = s2a + """
!(bind! &s2b (let (PF $ok $inputs) &s2a
               (theory:question-mode (theory:records (theory:modes ScopedEquations)) $inputs True)))
"""
    s2c = s2b + """
!(bind! &s2c (theory:one-text ScopedEquations courseUnder))
"""
    s2d = s2c + """
!(bind! &s2d (let (PF $ok $inputs) &s2a
               (theory:question-for ScopedEquations $inputs &s2b)))
"""
    s3 = s2d + """
!(bind! &s3 (theory:command-text &s2c (cons-atom derive (union-atom &s2d (quote ((shared)))))))
"""
    s4 = s3 + """
!(bind! &s4 (let (Command $text) &s3 (transform:outcomes $text "budget=2000000")))
"""
    s5a = s4 + """
!(bind! &s5p (let (Candidates ($proof)) (theory:from-trace ScopedEquations &s4) $proof))
!(bind! &s5o (theory:outputs &s5p 2000000))
"""
    s5b = s5a + """
!(bind! &s5f (let* (((PF $ok $inputs) &s2a)
                    ((Read $raw $n) &s5o)
                    ($results (map-atom $raw $x (theory:read-result $x))))
               (union-atom $inputs $results)))
"""
    s6a = s5b + """
!(bind! &s6a (theory:preflight &s5f 2000000))
"""
    s6b = s6a + """
!(bind! &s6b (let $pf &s5p (theory:closed (quote (Replay $pf)))))
"""
    s7a = s6b + """
!(bind! &s7a (theory:question-mode (theory:records (theory:modes ScopedEquations)) &s5f False))
"""
    s7b = s7a + """
!(bind! &s7b (theory:text ScopedEquations))
"""
    s7c = s7b + """
!(bind! &s7c (theory:question-for ScopedEquations &s5f &s7a))
"""
    s8 = s7c + """
!(bind! &s8 (let* (($proof &s5p) ($goal &s7c))
              (source:write metta (quote (Source (Record (read-judgment $proof (conclusion $goal))))))))
"""
    s9 = s8 + """
!(bind! &s9 (let* (($proof &s5p)
                   ($goal &s7c)
                   ($record (quote (Source (Record (read-judgment $proof (conclusion $goal))))))
                   ($text &s8))
              (if (== (source:read metta $text) $record)
                  (Command (str:concat &s7b $text))
                  (Outside command))))
"""
    s10 = s9 + """
!(bind! &s10 (let (Command $text) &s9 (transform:outcomes $text "budget=2000000")))
"""
    # Coarse boundaries for allocation attribution + fine boundaries for instruction breakdown.
    fine = [
        ("0_setup",      p + "!(Ok)\n",                                  "[(Ok)]",           True),
        ("1a_spine",     p + s1a + "!(car-atom &s1)\n",                  "[S1]",             False),
        ("1b_uses",      p + s1b + "!(car-atom &s1u)\n",                 "[U]",              False),
        ("1c_chosen",    p + s1c + "!(car-atom &s1c)\n",                 "[Chosen]",         False),
        ("1d_goal",      p + s1d + "!(car-atom &p-frame)\n",             "[Goal]",           True),
        ("2a_d_prefl",   p + s2a + "!(car-atom &s2a)\n",                 "[PF]",             False),
        ("2b_d_modes",   p + s2b + "!(car-atom &s2b)\n",                 "[mode]",           False),
        ("2c_d_1txt",    p + s2c + "!(let $x &s2c (get-type $x))\n",     "[(Typed String)]", False),
        ("2d_d_qfor",    p + s2d + "!(car-atom &s2d)\n",                 "[courseUnder]",    False),
        ("3_d_cmd",      p + s3 + "!(car-atom &s3)\n",                   "[Command]",        True),
        ("4_d_tcalc",    p + s4 + "!(size-atom &s4)\n",                  "[3]",              True),
        ("5a_outputs",   p + s5a + "!(car-atom &s5o)\n",                 "[Read]",           False),
        ("5b_readres",   p + s5b + "!(car-atom &s5f)\n",                 "[courseUnder]",    True),
        ("6a_r_prefl",   p + s6a + "!(let $x &s6a $x)\n",                "[Ok]",             False),
        ("6b_r_clspf",   p + s6b + "!(let $x &s6b $x)\n",                "[True]",           False),
        ("7a_r_modes",   p + s7a + "!(car-atom &s7a)\n",                 "[mode]",           False),
        ("7b_r_text",    p + s7b + "!(let $x &s7b (get-type $x))\n",     "[(Typed String)]", False),
        ("7c_r_qfor",    p + s7c + "!(car-atom &s7c)\n",                 "[courseUnder]",    True),
        ("8_r_swrite",   p + s8 + "!(let $x &s8 (get-type $x))\n",       "[(Typed String)]", False),
        ("9_r_sread",    p + s9 + "!(car-atom &s9)\n",                   "[Command]",        True),
        ("10_r_tcalc",   p + s10 + "!(car-atom (car-atom &s10))\n",      "[judgment-proof]", True),
    ]
    return fine


def verify_parity_and_refusals(ws, binary):
    """Gate all benchmarks on exact bit-for-bit proof, replay and refusal parity."""
    setup_q = BASE_QTREE + "\n!(import! &self interface)\n"
    setup_tiny = TINY_SETUP + "\n!(import! &self interface)\n"

    # 1. Exact bit-for-bit course parity on QTree queries and small controls.
    course_checks = [
        ("QTREE_BR2",       setup_q + "!(interface:course &m &head &args-br2 2000000)\n"),
        ("QTREE_STEP",      setup_q + "!(interface:course &m &head &args-step 2000000)\n"),
        ("QTREE_STEP_CONV", setup_q + "!(interface:course &m &head &args-step-conv 2000000)\n"),
        ("QTREE_BR0",       setup_q + "!(interface:course &m &head &args-br0 2000000)\n"),
        ("QTREE_LEAF",      setup_q + "!(interface:course &m &head &args-leaf 2000000)\n"),
        ("QTREE_NEST",      setup_q + "!(interface:course &m &head &args-nest 2000000)\n"),
        ("TINY_ID",         setup_tiny + "!(interface:course &m &head &args-tiny 2000000)\n"),
        ("TINY_BOOL_ID",    "!(import-as! &self mathematics math)\n(: idb (Definition (Pi b Bool Bool) (fn b b)))\n!(bind! &mb (math:freeze))\n!(import! &self interface)\n!(interface:course &mb (quote (Ref idb)) (quote (True)) 2000000)\n"),
        ("TINY_HAS",        "!(import! &self theory)\n!(theory:select-shared ExplicitPaths (quote (has zero)) 200000)\n"),
        ("TINY_HAS_TRUE",   "!(import! &self theory)\n!(theory:select-shared ExplicitPaths (quote (has True)) 200000)\n"),
        ("TINY_HAS_FALSE",  "!(import! &self theory)\n!(theory:select-shared ExplicitPaths (quote (has False)) 200000)\n"),
        ("TINY_COMP_BOOL",  "!(import! &self theory)\n!(theory:select-shared ExplicitPaths (quote (computes (App (fn x Bool x) True))) 200000)\n"),
        ("TINY_CHECK",      "!(import! &self theory)\n!(let* (($q (quote (proves (Reflexive EmptySet) (Same EmptySet EmptySet)))) ($pf (theory:article (theory:derive Shared $q 60000)))) (theory:replay Shared $q $pf 60000))\n"),
        ("EXPLAIN_SHARED",  "!(import! &self theory)\n!(theory:explain Shared (quote (proves (Reflexive EmptySet) (Same EmptySet EmptySet))) 60000)\n"),
    ]
    saved_packets = {}
    for label, src in course_checks:
        base_out = ws.run(binary, "base", src)
        fast_out = ws.run(binary, "fast", src)
        check(base_out == fast_out,
              f"parity mismatch on {label}:\n  BASE: {base_out[:260]}\n  FAST: {fast_out[:260]}")
        if label in ("QTREE_BR2", "TINY_ID"):
            saved_packets[label] = fast_out.strip().splitlines()[-1]
            check(saved_packets[label].startswith("[(Reviewed "),
                  f"{label} did not return Reviewed: {saved_packets[label][:120]}")

    # 2. Cross-check: replay the EXACT fast-generated Reviewed packet in UNMODIFIED baseline!
    for label, prefix, args_var in [
        ("QTREE_BR2", setup_q, "&args-br2"),
        ("TINY_ID",   setup_tiny, "&args-tiny"),
    ]:
        pkt_line = saved_packets[label]
        check(pkt_line.startswith("[") and pkt_line.endswith("]"), f"malformed {label} packet")
        pkt_atom = pkt_line[1:-1]
        replay_src = (
            prefix
            + f"!(let* (($pkt (quote {pkt_atom})) ($rep (interface:replay-course &m &head {args_var} $pkt 2000000))) (CrossReplay (== $pkt $rep) (car-atom $rep)))\n"
        )
        base_rep = ws.run(binary, "base", replay_src).strip().splitlines()[-1]
        fast_rep = ws.run(binary, "fast", replay_src).strip().splitlines()[-1]
        check(base_rep == "[(CrossReplay True Reviewed)]" and fast_rep == base_rep,
              f"cross-replay failed for {label}: base={base_rep} fast={fast_rep}")

    # 3. Adversarial refusal parity across all guard branches (including both <=40 and >40 article sizes).
    refusal_src = BASE_QTREE + r"""
!(import! &self interface)
!(import! &self theory)
!(let* (
        ($q_sh (quote (proves (Reflexive EmptySet) (Same EmptySet EmptySet))))
        ($pf_sh (theory:article (theory:derive Shared $q_sh 60000)))
        ($pad45 (map-atom (range-atom 0 45) $i (quote (step (proves ("Reflexive" ("EmptySet")) ("Same" ("EmptySet") ("EmptySet"))) Refl))))
        ($bad_sym (str:string->symbol "bad) (derive (proves x y"))
        ($num_sym (str:string->symbol "123"))
        ($dol_sym (str:string->symbol "$x"))
        ($flt_sym (str:string->symbol "1.5"))
        ($pls_sym (str:string->symbol "+1"))
        ($vt_sym  (str:string->symbol "__VT__"))
        ($ff_sym  (str:string->symbol "__FF__"))
        ($sym_true (str:string->symbol "True"))
        ($inj_mode_has (str:string->symbol "has (in $p0)"))
        ($inj_mode_prv (str:string->symbol "proves (in $p0) (out $p1)"))
        ($inj_small (quote (derivation (step (proves $bad_sym $bad_sym) Refl))))
        ($inj_big (cons-atom derivation (cons-atom (quote (step (proves $bad_sym $bad_sym) Refl)) $pad45)))
        ($num_big (cons-atom derivation (cons-atom (quote (step (proves $num_sym $num_sym) Refl)) $pad45)))
        ($dol_big (cons-atom derivation (cons-atom (quote (step (proves $dol_sym $dol_sym) Refl)) $pad45)))
        ($nl_big  (cons-atom derivation (cons-atom (quote (step (proves "a\nb" "a\nb") Refl)) $pad45)))
        ($flt_big (cons-atom derivation (cons-atom (quote (step (proves $flt_sym $flt_sym) Refl)) $pad45)))
        ($pls_big (cons-atom derivation (cons-atom (quote (step (proves $pls_sym $pls_sym) Refl)) $pad45)))
        ($vt_big  (cons-atom derivation (cons-atom (quote (step (proves $vt_sym $vt_sym) Refl)) $pad45)))
        ($ff_big  (cons-atom derivation (cons-atom (quote (step (proves $ff_sym $ff_sym) Refl)) $pad45)))
        ($mal_small (quote (derivation (bogus 1 2))))
        ($mal_big (cons-atom derivation (cons-atom (quote (bogus 1 2)) $pad45)))
        ($sh_step (quote (inference
                            (sequent 0
                              (app "arguments" (app "@tuple" "Reflexive" (app "@tuple" "EmptySet")))
                              (app "arguments" (app "@tuple" "Same" (app "@tuple" "EmptySet") (app "@tuple" "EmptySet")))
                              0)
                            0)))
        ($sh_pad42 (map-atom (range-atom 0 42) $i $sh_step))
        ($sh_nl_step (quote (inference
                              (sequent 0
                                (app "arguments" (app "@tuple" "Reflexive" "a\nb"))
                                (app "arguments" (app "@tuple" "Same" "a\nb" "a\nb"))
                                0)
                              0)))
        ($valid_inline_nl (cons-atom derivation (cons-atom (quote (terms)) (cons-atom $sh_nl_step $sh_pad42))))
        ($open_pf (quote (derivation (step (proves ("Reflexive" $leak) ("Same" $leak $leak)) Refl))))
        ($br0_pkt (interface:course &m &head &args-br0 2000000))
        ((Reviewed $k0 $c0 (Using $u0 $s0 $pf0)) $br0_pkt)
        ((Reviewed $k2 $c2 $art2) (interface:course &m &head &args-br2 2000000))
        ($swapped_pkt (quote (Reviewed $k2 $c2 (Using $u0 $s0 $pf0))))
        ((Derived ExplicitPaths $hfull $hpf) (theory:select-shared ExplicitPaths (quote (has zero)) 200000))
        ((Derived ExplicitPaths $tfull $tpf) (theory:select-shared ExplicitPaths (quote (has True)) 200000))
        ((Derived ExplicitPaths $pifull $pipf) (theory:select-shared ExplicitPaths (quote (has (Pi x Nat Nat))) 200000))
        ((Derived ExplicitPaths $lamfull $lampf) (theory:select-shared ExplicitPaths (quote (has (fn x Nat zero))) 200000))
        ((Derived ExplicitPaths $sigfull $sigpf) (theory:select-shared ExplicitPaths (quote (has (Sigma x Nat Nat))) 200000))
       )
   (Refusals
     (NoTheory     (theory:select-shared NoSuchTheory (quote (has zero)) 1000))
     (NegBudget    (theory:select-shared ExplicitPaths (quote (has zero)) -1))
     (ZeroBudget   (theory:select-shared ExplicitPaths (quote (has zero)) 0))
     (OpenInput    (theory:select-shared ExplicitPaths (quote (has $x)) 1000))
     (OpenProof    (theory:replay Shared $q_sh $open_pf 60000))
     (NegSort      (theory:select-shared ExplicitPaths (quote (has (Sort -1))) 1000))
     (BadSort      (theory:select-shared ExplicitPaths (quote (has (Sort Nat))) 1000))
     (BigSort      (theory:select-shared ExplicitPaths (quote (has (Sort 500))) 100))
     (BareSort     (theory:select-shared ExplicitPaths (quote (has Sort)) 1000))
     (MultiSort    (theory:select-shared ExplicitPaths (quote (has (Sort 0 1))) 1000))
     (EmptySort    (theory:select-shared ExplicitPaths (quote (has (Sort ()))) 1000))
     (EmptyTerm    (theory:select-shared ExplicitPaths (quote (has ())) 1000))
     (StrSort      (theory:select-shared ExplicitPaths (quote (has "(sym \"Sort\")")) 1000))
     (BadJudge     (theory:select-shared ExplicitPaths (quote (noSuchJudge zero)) 1000))
     (BadArity     (theory:select-shared ExplicitPaths (quote (has zero Nat)) 1000))
     (ModeInjHas   (theory:select-shared ExplicitPaths ($inj_mode_has zero) 1000))
     (ModeInjPrv   (theory:replay Shared ($inj_mode_prv (Reflexive EmptySet) (Same EmptySet EmptySet)) $pf_sh 60000))
     (BoolGndOk    (theory:replay ExplicitPaths (quote (has True Bool)) $tpf 200000))
     (BoolSymRej   (theory:replay ExplicitPaths (has $sym_true Bool) $tpf 200000))
     (StrPiRej     (theory:replay ExplicitPaths (quote (has ("Pi" Nat Nat) (Sort 0))) $pipf 200000))
     (StrLamRej    (theory:replay ExplicitPaths (quote (has ("Lam" Nat zero) (Pi x Nat Nat))) $lampf 200000))
     (StrSigRej    (theory:replay ExplicitPaths (quote (has ("Sigma" Nat Nat) (Sort 0))) $sigpf 200000))
     (InjSmall     (theory:replay Shared $q_sh $inj_small 60000))
     (InjBig       (theory:replay Shared $q_sh $inj_big 60000))
     (NumSymBig    (theory:replay Shared $q_sh $num_big 60000))
     (DolSymBig    (theory:replay Shared $q_sh $dol_big 60000))
     (NlStrBig     (theory:replay Shared $q_sh $nl_big 60000))
     (FltSymBig    (theory:replay Shared $q_sh $flt_big 60000))
     (PlsSymBig    (theory:replay Shared $q_sh $pls_big 60000))
     (VtSymBig     (theory:replay Shared $q_sh $vt_big 60000))
     (FfSymBig     (theory:replay Shared $q_sh $ff_big 60000))
     (ValidInlNl   (theory:replay Shared $q_sh $valid_inline_nl 60000))
     (MalSmall     (theory:replay Shared $q_sh $mal_small 60000))
     (MalBig       (theory:replay Shared $q_sh $mal_big 60000))
     (NotDeriv     (theory:replay Shared $q_sh (quote (bogus)) 60000))
     (WrongConcl   (theory:replay ExplicitPaths (quote (has zero Bool)) $hpf 200000))
     (SwappedBr    (interface:replay-course &m &head &args-br2 $swapped_pkt 2000000))
     (TightFuel    (theory:select-shared ExplicitPaths (quote (has zero)) 1))
   ))
""".replace("__VT__", "\x0b").replace("__FF__", "\x0c")
    base_ref = ws.run(binary, "base", refusal_src).strip().splitlines()[-1]
    fast_ref = ws.run(binary, "fast", refusal_src).strip().splitlines()[-1]
    check(base_ref == fast_ref,
          f"refusal parity mismatch:\n  BASE: {base_ref}\n  FAST: {fast_ref}")
    # Also verify canonical expected verdicts for every refusal entry.
    for expected in (
        "(NoTheory (Outside theory))",
        "(NegBudget (Outside budget))",
        "(ZeroBudget (Pending budget))",
        "(OpenInput (Outside open))",
        "(OpenProof (Outside open))",
        "(NegSort (Outside level))",
        "(BadSort (Outside level))",
        "(BigSort (Pending level))",
        "(BareSort (Pending selection))",
        "(MultiSort (Pending selection))",
        "(EmptySort (Outside level))",
        "(EmptyTerm (Pending selection))",
        "(StrSort (Pending selection))",
        "(BadJudge (Outside judgment))",
        "(BadArity (Outside judgment))",
        "(ModeInjHas (Outside judgment))",
        "(ModeInjPrv (Outside judgment))",
        "(BoolGndOk (Checked ExplicitPaths))",
        "(BoolSymRej (Rejected article))",
        "(StrPiRej (Rejected article))",
        "(StrLamRej (Rejected article))",
        "(StrSigRej (Rejected article))",
        "(InjSmall (Outside command))",
        "(InjBig (Outside command))",
        "(NumSymBig (Outside command))",
        "(DolSymBig (Outside command))",
        "(NlStrBig (Outside command))",
        "(FltSymBig (Outside command))",
        "(PlsSymBig (Outside command))",
        "(VtSymBig (Outside command))",
        "(FfSymBig (Outside command))",
        "(ValidInlNl (Outside command))",
        "(MalSmall (Outside response))",
        "(MalBig (Outside response))",
        "(NotDeriv (Outside article))",
        "(WrongConcl (Rejected article))",
        "(SwappedBr (Rejected article))",
        "(TightFuel (Pending search))",
    ):
        check(expected in fast_ref, f"expected refusal {expected} missing from {fast_ref}")


def run_shortcut_counterexamples(ws, binary):
    """Execute 5 concrete counterexamples proving why tempting shortcuts break soundness."""
    results = []

    # C1: Using forms-direct transform:outcomes on Explain mode corrupts authored variable columns.
    c1_src = """!(import! &self theory)
!(let* (($q (quote (proves (Reflexive EmptySet) (Same EmptySet EmptySet))))
        ($pf (theory:article (theory:derive Shared $q 60000)))
        ($prog_txt (theory:text Shared))
        ($forms (theory:records $prog_txt))
        ($cmd (quote (read-judgment $pf (instances))))
        ($by_text (theory:run-command $prog_txt $cmd 60000))
        ($by_forms (transform:outcomes (union-atom $forms (cons-atom $cmd ())) "budget=60000"))
        ($safe_fast (theory:explain Shared $q 60000)))
   (C1 (TextMatchesForms (== $by_text $by_forms))
       (TextCol (index-atom (index-atom (index-atom (index-atom (index-atom $by_text 1) 1) 3) 0) 0))
       (FormsCol (index-atom (index-atom (index-atom (index-atom (index-atom $by_forms 1) 1) 3) 0) 0))
       (SafeExplainPreservesX (== (index-atom (index-atom (index-atom (index-atom (index-atom $safe_fast 4) 1) 3) 0) 0) "x"))))
"""
    c1_out = ws.run(binary, "fast", c1_src).strip().splitlines()[-1]
    check("(TextMatchesForms False)" in c1_out and '(TextCol "x")' in c1_out
          and "(SafeExplainPreservesX True)" in c1_out,
          f"C1 counterexample unexpected: {c1_out}")
    m_fcol = re.search(r'\(FormsCol "([^"]+)"\)', c1_out)
    check(m_fcol is not None and m_fcol.group(1) != "x", f"C1 FormsCol should rename x: {c1_out}")
    results.append((
        "C1_forms_on_explain",
        "PASS",
        f'forms-direct renames authored column "x" -> "{m_fcol.group(1)}"; safe candidate keeps string-text Explain ("x")',
    ))

    # C2: Skipping theory:closed (Replay $proof) allows open logical variables to cross into transform:outcomes.
    c2_src = """!(import! &self theory)
!(let* (($q (quote (proves (Reflexive EmptySet) (Same EmptySet EmptySet))))
        ($open_pf (quote (derivation (step (proves ("Reflexive" $leak) ("Same" $leak $leak)) Refl))))
        ($safe (theory:replay Shared $q $open_pf 60000))
        ($forms (theory:records (theory:text Shared)))
        ($goal (quote (proves ("Reflexive" ("EmptySet")) ("Same" ("EmptySet") ("EmptySet")))))
        ($cmd (quote (read-judgment $open_pf (conclusion $goal))))
        ($bypass (transform:outcomes (union-atom $forms (cons-atom $cmd ())) "budget=60000")))
   (C2 (Safe $safe) (BypassHead (car-atom $bypass))))
"""
    c2_out = ws.run(binary, "fast", c2_src).strip().splitlines()[-1]
    check("(Safe (Outside open))" in c2_out and "(BypassHead Error)" in c2_out,
          f"C2 counterexample unexpected: {c2_out}")
    results.append((
        "C2_skip_closed_proof",
        "PASS",
        "skipping theory:closed leaks open $var into transform:outcomes (Error) instead of (Outside open)",
    ))

    # C3: Skipping conclusion-pinned replay accepts a proof for a different conclusion (args-br0 for args-br2).
    c3_src = BASE_QTREE + """
!(import! &self interface)
!(let* (((Reviewed $k0 $c0 (Using $u0 $s0 $pf0)) (interface:course &m &head &args-br0 2000000))
        ((Reviewed $k2 $c2 (Using $u2 $s2 $pf2)) (interface:course &m &head &args-br2 2000000))
        ($forged (quote (Reviewed $k2 $c2 (Using $u0 $s0 $pf0))))
        ($replayed (interface:replay-course &m &head &args-br2 $forged 2000000)))
   (C3 (SameKind (== $k0 $k2))
       (SameSlots (== $s0 $s2))
       (DifferentClaims (not (== $c0 $c2)))
       (ReplayVerdict $replayed)))
"""
    c3_out = ws.run(binary, "fast", c3_src).strip().splitlines()[-1]
    check("(SameKind True)" in c3_out and "(DifferentClaims True)" in c3_out
          and "(ReplayVerdict (Rejected article))" in c3_out,
          f"C3 counterexample unexpected: {c3_out}")
    results.append((
        "C3_skip_conclusion_replay",
        "PASS",
        "swapping valid args-br0 proof into args-br2 packet is caught as (Rejected article) only by conclusion replay",
    ))

    # C4: Naive Sort substring scan without completeness/shape guard misses malformed (Sort Nat) and (Sort -1).
    c4_src = r"""!(import! &self theory)
(= (naive-sort-sum $t)
   (let $txt (source:write atoms (quote (Source (Record $t))))
     (foldl-atom (cdr-atom (str:split "((sym \"Sort\") (gnd \"" $txt)) 0 $acc $piece
       (let $n (str:string->number (car-atom (str:split "\")" $piece)))
         (if (and (== (get-metatype $n) Grounded) (>= $n 0)) (+ $acc $n) $acc)))))
!(let* (($bad1 (quote (has (Sort Nat))))
        ($bad2 (quote (has (Sort -1))))
        ($n1 (naive-sort-sum $bad1))
        ($n2 (naive-sort-sum $bad2))
        ($s1 (theory:select-shared ExplicitPaths $bad1 100))
        ($s2 (theory:select-shared ExplicitPaths $bad2 100)))
   (C4 (NaiveBadNat $n1) (NaiveNeg $n2) (SafeBadNat $s1) (SafeNeg $s2)))
"""
    c4_out = ws.run(binary, "fast", c4_src).strip().splitlines()[-1]
    check(c4_out == "[(C4 (NaiveBadNat 0) (NaiveNeg 0) (SafeBadNat (Outside level)) (SafeNeg (Outside level)))]",
          f"C4 counterexample unexpected: {c4_out}")
    results.append((
        "C4_unguarded_sort_scan",
        "PASS",
        "naive Sort substring scan returns 0 for (Sort Nat) and (Sort -1); guarded canonical scan refuses (Outside level)",
    ))

    # C5: Skipping bound-depth + pre-bind scope:generalize on source:read atoms silently drops answers on loose (idx 9).
    c5_src = r"""!(import! &self theory)
!(let* (($corrupt (quote (derivation
           (terms (bound 9) (app "arguments" 1))
           (step (has 1 1 2) Dummy))))
        ($base_out (case (theory:outputs $corrupt 100)
                     (((Read $raw $n) (map-atom $raw $x (theory:read-result $x))) ($b $b))))
        ($raw_head (car-atom (source:read atoms "(((sym \"idx\") (gnd \"9\")))")))
        ($checked_raw (scope:generalize (source:read atoms "(((sym \"idx\") (gnd \"9\")))"))))
   (C5 (BaseOut $base_out) (RawAtomsHead $raw_head) (RootScopeCheck $checked_raw)))
"""
    c5_drop_src = r"""!(case (source:read atoms "(((sym \"idx\") (gnd \"9\")))")
   (((Source (Record $v)) Matched) ($b Fallback)))
"""
    c5_out = ws.run(binary, "fast", c5_src).strip().splitlines()[-1]
    c5_drop_out = ws.run(binary, "fast", c5_drop_src).strip()
    check("(BaseOut (InvalidScope))" in c5_out
          and "(RawAtomsHead Source)" in c5_out and "(RootScopeCheck InvalidScope)" in c5_out
          and c5_drop_out == "",
          f"C5 counterexample unexpected: out={c5_out} drop={c5_drop_out!r}")
    results.append((
        "C5_skip_scope_guard_readback",
        "PASS",
        "source:read atoms parses loose (idx 9) as Source and binding it in case silently drops output; pre-bind scope:generalize catches InvalidScope",
    ))

    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--no-alloc", action="store_true",
                        help="skip Valgrind memcheck/massif allocation attribution")
    parser.add_argument("--json-out", type=Path, default=None,
                        help="optional path to write structured JSON results")
    args = parser.parse_args()
    check(args.repeat >= 1, "--repeat must be positive")
    binary = args.binary.resolve(strict=True)
    has_valgrind = (not args.no_alloc) and bool(shutil.which("valgrind"))

    ws = Workspaces()
    try:
        # Gate 1: Full correctness, cross-replay and refusal parity before any timing.
        verify_parity_and_refusals(ws, binary)
        counterexamples = run_shortcut_counterexamples(ws, binary)

        # Part 1: Baseline component attribution on QTree (args-br2) and small control (TINY_ID).
        attribution = {}
        for label, prefix, args_var in [
            ("QTREE_BR2", BASE_QTREE, "&args-br2"),
            ("TINY_ID",   TINY_SETUP, "&args-tiny"),
        ]:
            stages = build_stage_probes(prefix, args_var)
            rows = []
            prev_ins = 0
            prev_rss = 0
            prev_cum = 0
            prev_allocs = 0
            for sname, ssrc, expected_tail, do_alloc in stages:
                ins, rss, secs, out = ws.measure_perf(binary, "probe", ssrc)
                actual_tail = out.strip().splitlines()[-1] if out.strip() else ""
                check(actual_tail == expected_tail,
                      f"attribution probe {label}/{sname} returned {actual_tail!r}, expected {expected_tail!r}")
                d_ins = ins - prev_ins
                d_rss = rss - prev_rss
                prev_ins, prev_rss = ins, rss
                allocs = cum = d_cum = d_allocs = None
                if has_valgrind and do_alloc:
                    allocs, cum, _ = ws.measure_memcheck(binary, "probe", ssrc)
                    d_cum = cum - prev_cum
                    d_allocs = allocs - prev_allocs
                    prev_cum, prev_allocs = cum, allocs
                rows.append({
                    "stage": sname,
                    "ins": ins,
                    "delta_ins": d_ins,
                    "rss_kib": rss,
                    "delta_rss_kib": d_rss,
                    "allocs": allocs,
                    "delta_allocs": d_allocs,
                    "cum_bytes": cum,
                    "delta_cum_bytes": d_cum,
                })
            attribution[label] = rows

        # Part 2: End-to-end baseline vs candidate comparison (alternating order across repeats).
        setup_q = BASE_QTREE + "\n!(import! &self interface)\n"
        setup_tiny = TINY_SETUP + "\n!(import! &self interface)\n"
        bench_cases = [
            ("QTREE_BR2",    "target",  setup_q + "!(interface:course &m &head &args-br2 2000000)\n"),
            ("QTREE_STEP",   "target",  setup_q + "!(interface:course &m &head &args-step 2000000)\n"),
            ("QTREE_LEAF",   "control", setup_q + "!(interface:course &m &head &args-leaf 2000000)\n"),
            ("QTREE_REPLAY", "replay",  setup_q + "!(let $r (interface:course &m &head &args-br2 2000000) (== $r (interface:replay-course &m &head &args-br2 $r 2000000)))\n"),
            ("TINY_ID",      "control", setup_tiny + "!(interface:course &m &head &args-tiny 2000000)\n"),
            ("TINY_HAS",     "loss",    "!(import! &self theory)\n!(theory:select-shared ExplicitPaths (quote (has zero)) 200000)\n"),
            ("TINY_CHECK",   "loss",    "!(import! &self theory)\n!(let* (($q (quote (proves (Reflexive EmptySet) (Same EmptySet EmptySet)))) ($pf (theory:article (theory:derive Shared $q 60000)))) (theory:replay Shared $q $pf 60000))\n"),
        ]

        comparison = {}
        massif_peaks = {}
        for wname, role, wsrc in bench_cases:
            samples = {"base": [], "fast": []}
            outputs = {}
            for rep in range(args.repeat):
                order = ("fast", "base") if rep % 2 else ("base", "fast")
                for mode in order:
                    ins, rss, secs, out = ws.measure_perf(binary, mode, wsrc)
                    samples[mode].append((ins, rss, secs))
                    if mode not in outputs:
                        outputs[mode] = out
                    else:
                        check(outputs[mode] == out, f"nondeterministic output on {wname}/{mode}")
            check(outputs["base"] == outputs["fast"], f"timed parity mismatch on {wname}")

            alloc_info = {}
            if has_valgrind and wname in ("QTREE_BR2", "TINY_ID", "TINY_CHECK"):
                for mode in ("base", "fast"):
                    allocs, cum_bytes, _ = ws.measure_memcheck(binary, mode, wsrc)
                    alloc_info[mode] = {"allocs": allocs, "cum_bytes": cum_bytes}
            if has_valgrind and wname in ("QTREE_BR2", "TINY_ID"):
                massif_peaks[wname] = {
                    mode: ws.measure_massif(binary, mode, wsrc, wname)
                    for mode in ("base", "fast")
                }

            comparison[wname] = {
                "role": role,
                "base": {
                    "ins": int(median(x[0] for x in samples["base"])),
                    "rss_kib": int(median(x[1] for x in samples["base"])),
                    "secs": median(x[2] for x in samples["base"]),
                    **alloc_info.get("base", {}),
                },
                "fast": {
                    "ins": int(median(x[0] for x in samples["fast"])),
                    "rss_kib": int(median(x[1] for x in samples["fast"])),
                    "secs": median(x[2] for x in samples["fast"]),
                    **alloc_info.get("fast", {}),
                },
            }

        # Print clean structured tables.
        print("=== 1. PARITY & REFUSAL GATE ===")
        print("PASS: exact bit-for-bit proof, Bool/binder/mode/writeability, cross-replay (fast packet in unmodified baseline), Explain and 38 refusal checks")

        print("\n=== 2. SHORTCUT COUNTEREXAMPLES ===")
        for cid, status, detail in counterexamples:
            print(f"  {cid:28s} {status}  {detail}")

        print("\n=== 3. BASELINE COMPONENT ATTRIBUTION (STAGED) ===")
        for label in ("QTREE_BR2", "TINY_ID"):
            rows = attribution[label]
            setup_ins = rows[0]["ins"]
            total_ins = rows[-1]["ins"]
            cold_ins = max(1, total_ins - setup_ins)
            print(f"\n[{label}] setup={setup_ins/1e6:.2f}M  staged_total={total_ins/1e6:.2f}M  cold_above_setup={cold_ins/1e6:.2f}M")
            print(f"  {'stage':12s} {'ins_M':>8s} {'d_ins_M':>8s} {'share':>6s} {'rss_MB':>7s} {'cum_MB':>8s} {'d_cum_MB':>9s}")
            for r in rows:
                share = "  base" if r["stage"] == "0_setup" else f"{100.0 * r['delta_ins'] / cold_ins:5.1f}%"
                cum_s = f"{r['cum_bytes']/1e6:8.1f}" if r["cum_bytes"] is not None else "       -"
                dc_s = f"{r['delta_cum_bytes']/1e6:+9.1f}" if r["delta_cum_bytes"] is not None else "        -"
                print(f"  {r['stage']:12s} {r['ins']/1e6:8.2f} {r['delta_ins']/1e6:+8.2f} {share} {r['rss_kib']/1024:7.1f} {cum_s} {dc_s}")
            # Highlight single-episode arena retention: monolithic vs staged RSS.
            mono = comparison[label]["base"]
            staged_rss = rows[-1]["rss_kib"]
            print(f"  monolithic_rss={mono['rss_kib']/1024:.1f}MB vs staged_rss={staged_rss/1024:.1f}MB "
                  f"(ratio={mono['rss_kib']/max(1, staged_rss):.2f}x single-episode arena retention)")

        if massif_peaks:
            print("\n=== 4. MASSIF PEAK HEAP ATTRIBUTION (MONOLITHIC BASE vs FAST) ===")
            for wname in ("QTREE_BR2", "TINY_ID"):
                for mode in ("base", "fast"):
                    mp = massif_peaks[wname][mode]
                    top_str = ", ".join(f"{name}={pct:.1f}%({b/1e6:.1f}MB)" for pct, b, name in mp["sites"][:5])
                    print(f"  {wname:10s} {mode:4s} peak={mp['total_bytes']/1e6:6.1f}MB (useful={mp['useful_bytes']/1e6:5.1f}MB) :: {top_str}")
                    if mp.get("arena_sites"):
                        ar_str = ", ".join(f"{name}={pct:.1f}%({b/1e6:.1f}MB)" for pct, b, name in mp["arena_sites"][:5])
                        print(f"             {'':4s} arena breakdown :: {ar_str}")

        print(f"\n=== 5. END-TO-END BASELINE vs CANDIDATE (median of {args.repeat}) ===")
        print(f"  {'workload':12s} {'role':7s} {'base_M':>8s} {'fast_M':>8s} {'ins_x':>6s} {'b_rss':>7s} {'f_rss':>7s} {'rss_x':>6s} {'b_cum':>7s} {'f_cum':>7s} {'cum_x':>6s}")
        for wname, _, _ in bench_cases:
            c = comparison[wname]
            b, f = c["base"], c["fast"]
            ins_x = b["ins"] / max(1, f["ins"])
            rss_x = b["rss_kib"] / max(1, f["rss_kib"])
            if "cum_bytes" in b and "cum_bytes" in f:
                bc = f"{b['cum_bytes']/1e6:7.1f}"
                fc = f"{f['cum_bytes']/1e6:7.1f}"
                cx = f"{b['cum_bytes']/max(1, f['cum_bytes']):5.2f}x"
            else:
                bc = fc = "      -"
                cx = "     -"
            print(f"  {wname:12s} {c['role']:7s} {b['ins']/1e6:8.1f} {f['ins']/1e6:8.1f} {ins_x:5.2f}x "
                  f"{b['rss_kib']/1024:7.1f} {f['rss_kib']/1024:7.1f} {rss_x:5.2f}x {bc} {fc} {cx}")

        # Measure 1-import QTREE setup in base vs fast to separate cold module-load overhead.
        q_setup_src = setup_q + "!(Ok)\n"
        b_setup_ins, b_setup_rss, _, _ = ws.measure_perf(binary, "base", q_setup_src)
        f_setup_ins, f_setup_rss, _, _ = ws.measure_perf(binary, "fast", q_setup_src)

        # Report net above-setup ratios for QTREE_BR2.
        qb = comparison["QTREE_BR2"]["base"]
        qf = comparison["QTREE_BR2"]["fast"]
        net_ins_x = (qb["ins"] - b_setup_ins) / max(1, qf["ins"] - b_setup_ins)
        net_rss_x = (qb["rss_kib"] - b_setup_rss) / max(1, qf["rss_kib"] - b_setup_rss)
        print(f"\n  QTREE_BR2 1-import setup: base={b_setup_ins/1e6:.1f}M ({b_setup_rss/1024:.1f}MB), "
              f"fast={f_setup_ins/1e6:.1f}M ({f_setup_rss/1024:.1f}MB) "
              f"[+{(f_setup_ins-b_setup_ins)/1e6:.1f}M cold module-load cost explaining tiny-case losses]")
        net_line = (f"  QTREE_BR2 net above base setup: "
                    f"ins {(qb['ins']-b_setup_ins)/1e6:.1f}M -> {(qf['ins']-b_setup_ins)/1e6:.1f}M ({net_ins_x:.2f}x), "
                    f"rss {(qb['rss_kib']-b_setup_rss)/1024:.1f}MB -> {(qf['rss_kib']-b_setup_rss)/1024:.1f}MB ({net_rss_x:.2f}x)")
        if "cum_bytes" in qb and attribution["QTREE_BR2"][0]["cum_bytes"] is not None:
            q_setup_cum = attribution["QTREE_BR2"][0]["cum_bytes"]
            # Also report excluding the 64 MiB static Transform reserve (67,108,864 B).
            reserve = 67_108_864
            nb = qb["cum_bytes"] - q_setup_cum - reserve
            nf = qf["cum_bytes"] - q_setup_cum - reserve
            net_line += f", net_non_reserve_cum {nb/1e6:.1f}MB -> {nf/1e6:.1f}MB ({nb/max(1, nf):.2f}x)"
        print(net_line)

        if args.json_out is not None:
            payload = {
                "counterexamples": counterexamples,
                "attribution": attribution,
                "massif_peaks": massif_peaks,
                "comparison": comparison,
            }
            args.json_out.write_text(json.dumps(payload, indent=2) + "\n")
    finally:
        ws.close()


if __name__ == "__main__":
    main()
