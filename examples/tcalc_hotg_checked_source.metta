; Feed checked declarations from a GSLT-parsed Megalodon .mg document into a
; live mg:tcalc HOTG session without parallel source parsing or unverified grants.
;
; mg:gslt-items parses the .mg text with the compiled langdef/megalodon/ GSLT
; reader; mg:check-document runs that exact same compiled reader (mg_source_next)
; plus Megalodon's elaborator and compiled kernel, producing Mathdata wire
; declarations in (mg:inventory $theory).
;
; Authority contract enforced by hotg-feed-decl:
;   - Megalodon.definition: lowered and submitted to DEFINE under its 64-hex
;     content hash; mg:tcalc re-typechecks, normalizes, and verifies tm_hashroot.
;   - Megalodon.axiom: NEVER minted dynamically; must already exist as a pinned
;     manifest grant in the session whose conclusion is convertible to the claim.
;   - Megalodon.parameter / Megalodon.hole: NEVER minted dynamically; refused
;     unless an opaque parameter already matches the pinned startup signature.
;   - Megalodon.theorem: lowered to a goal claim; must be proved live in mg:tcalc
;     and submitted to PUBLISH under its 64-hex content hash.
!(import! &self megalodon)
!(import! &self tcalc)

(= (hotg-is-true $b)
   (case $b
     ((True True)
      (true True)
      ($other False))))

(= (hotg-is-sealed $x)
   (case $x
     (((tcalc:refused $why) False)
      ((tcalc:incomplete $why) False)
      ((tcalc:unavailable $why) False)
      ($ok True))))

; Match dotted Megalodon wire heads via (repr $head) so the same lowering works
; across he, petta, and prime (where prime normalizes bare '.' to ':').
(= (hotg-lower-tp $s $tp)
   (let ($head $args) (decons-atom $tp)
     (case (repr $head)
       (("Tp.prop" (tcalc:node $s PROP ()))
        ("Tp.base"
           (case $args
             (((0) (tcalc:node $s SET ()))
              ($other (tcalc:refused "unsupported-base-type")))))
        ("Tp.var"
           (case $args
             ((($i) (tcalc:node $s TVAR ($i)))
              ($other (tcalc:refused "malformed-type")))))
        ("Tp.arr"
           (case $args
             ((($a $b)
                 (let* (($la (hotg-lower-tp $s $a)) ($lb (hotg-lower-tp $s $b)))
                   (tcalc:node $s ARR ($la $lb))))
              ($other (tcalc:refused "malformed-type")))))
        ("Tp.all"
           (case $args
             ((($a)
                 (let $la (hotg-lower-tp $s $a)
                   (tcalc:node $s TPALL ($la))))
              ($other (tcalc:refused "malformed-type")))))
        ($other (tcalc:refused "malformed-type"))))))

(= (hotg-lower-tm $s $tm)
   (let ($head $args) (decons-atom $tm)
     (case (repr $head)
       (("Tm.db"
           (case $args
             ((($i) (tcalc:node $s DB ($i)))
              ($other (tcalc:refused "malformed-term")))))
        ("Tm.prim"
           (case $args
             ((($i) (tcalc:node $s PRIM ($i)))
              ($other (tcalc:refused "malformed-term")))))
        ("Tm.named"
           (case $args
             ((($h) (tcalc:inspect $s NAME ($h)))
              ($other (tcalc:refused "malformed-term")))))
        ("Tm.app"
           (case $args
             ((($f $x)
                 (let* (($lf (hotg-lower-tm $s $f)) ($lx (hotg-lower-tm $s $x)))
                   (tcalc:node $s APP ($lf $lx))))
              ($other (tcalc:refused "malformed-term")))))
        ("Tm.lam"
           (case $args
             ((($ty $body)
                 (let* (($lty (hotg-lower-tp $s $ty)) ($lb (hotg-lower-tm $s $body)))
                   (tcalc:node $s LAM ($lty $lb))))
              ($other (tcalc:refused "malformed-term")))))
        ("Tm.imp"
           (case $args
             ((($p $q)
                 (let* (($lp (hotg-lower-tm $s $p)) ($lq (hotg-lower-tm $s $q)))
                   (tcalc:node $s IMP ($lp $lq))))
              ($other (tcalc:refused "malformed-term")))))
        ("Tm.all"
           (case $args
             ((($ty $body)
                 (let* (($lty (hotg-lower-tp $s $ty)) ($lb (hotg-lower-tm $s $body)))
                   (tcalc:node $s ALL ($lty $lb))))
              ($other (tcalc:refused "malformed-term")))))
        ("Tm.typeApp"
           (case $args
             ((($m $ty)
                 (let* (($lm (hotg-lower-tm $s $m)) ($lty (hotg-lower-tp $s $ty)))
                   (tcalc:node $s TAP ($lm $lty))))
              ($other (tcalc:refused "malformed-term")))))
        ("Tm.typeLam"
           (case $args
             ((($m)
                 (let $lm (hotg-lower-tm $s $m)
                   (tcalc:node $s TLAM ($lm))))
              ($other (tcalc:refused "malformed-term")))))
        ("Tm.typeAll"
           (case $args
             ((($m)
                 (let $lm (hotg-lower-tm $s $m)
                   (tcalc:node $s TALL ($lm))))
              ($other (tcalc:refused "malformed-term")))))
        ($other (tcalc:refused "malformed-term"))))))

(= (hotg-feed-def $s $hash $body)
   (case (tcalc:inspect $s NAME ($hash))
     (((tcalc:refused $why)
         (let $lbody (hotg-lower-tm $s $body)
           (tcalc:declare $s DEFINE ($hash $lbody))))
      ($existing $existing))))

(= (hotg-verify-axiom-node $s $hash $lprop)
   (case (tcalc:inspect $s NAMED ($hash))
     (((tcalc:refused $why) (tcalc:refused "unverified-grant"))
      ($grant
         (let* (($empty (tcalc:node $s EMPTY ()))
                ($ok (hotg-is-true (tcalc:inspect $s CHECK ($grant $empty $lprop)))))
           (case $ok
             ((True $grant)
              ($other (tcalc:refused "grant-claim-mismatch")))))))))

(= (hotg-feed-axiom $s $hash $prop)
   (let $lprop (hotg-lower-tm $s $prop)
     (hotg-verify-axiom-node $s $hash $lprop)))

(= (hotg-feed-param $s $hash $tp)
   (case (tcalc:inspect $s NAME ($hash))
     (((tcalc:refused $why) (tcalc:refused "unverified-parameter"))
      ($term
         (let* (($empty (tcalc:node $s EMPTY ()))
                ($ltp (hotg-lower-tp $s $tp))
                ($actual (tcalc:inspect $s TYPEOF ($empty $term))))
           (case (hotg-is-true (tcalc:same $actual $ltp))
             ((True $term)
              ($other (tcalc:refused "parameter-type-mismatch")))))))))

(= (hotg-feed-decl $s $decl)
   (let ($head $args) (decons-atom $decl)
     (case (repr $head)
       (("Megalodon.definition"
           (let ($hash $rest1) (decons-atom $args)
             (let ($tp $rest2) (decons-atom $rest1)
               (let ($body $rest3) (decons-atom $rest2)
                 (hotg-feed-def $s $hash $body)))))
        ("Megalodon.axiom"
           (let ($hash $rest1) (decons-atom $args)
             (let ($prop $rest2) (decons-atom $rest1)
               (hotg-feed-axiom $s $hash $prop))))
        ("Megalodon.parameter"
           (let ($hash $rest1) (decons-atom $args)
             (let ($tp $rest2) (decons-atom $rest1)
               (hotg-feed-param $s $hash $tp))))
        ("Megalodon.hole" (tcalc:refused "hole"))
        ("Megalodon.theorem"
           (let ($hash $rest1) (decons-atom $args)
             (let ($claim $rest2) (decons-atom $rest1)
               (theorem-goal $hash (hotg-lower-tm $s $claim)))))
        ($other (tcalc:refused "unsupported-declaration"))))))

; Feed every declaration in an inventory tail in admission order, collecting
; theorem goals and refusing on the first unauthorized or ill-typed item.
(= (hotg-feed-decls $s $decls $goals)
   (if (== $decls ()) (fed-ok $goals)
       (let* ((($d $rest) (decons-atom $decls))
              ($res (hotg-feed-decl $s $d)))
         (case $res
           (((tcalc:refused $why) $res)
            ((tcalc:incomplete $why) $res)
            ((tcalc:unavailable $why) $res)
            ((theorem-goal $hash $claim)
               (hotg-feed-decls $s $rest (cons-atom (theorem-goal $hash $claim) $goals)))
            ($ok (hotg-feed-decls $s $rest $goals)))))))

(= (hotg-is-head $expr $expected)
   (let ($head $rest) (decons-atom $expr)
     (== (repr $head) $expected)))

!(let* (($gslt-ok (hotg-is-head (mg:gslt-items () "examples/tcalc_hotg_checked_source.mg") "Megalodon.items"))
        ($doc (mg:check-document () "examples/tcalc_hotg_checked_source.mg" ((theory egal) forbid-holes)))
        (($doc-head $doc-rest) (decons-atom $doc)))
   (case (repr $doc-head)
     (("Megalodon.document"
         (case $doc-rest
           ((($theory $auth verified $summary $entries)
               (let* (($inv (mg:inventory $theory))
                      (($inv-head $inv-rest) (decons-atom $inv))
                      (($rev-pair $decls) (decons-atom $inv-rest))
                      ($s (mg:tcalc))
                      ($dag (tcalc:view $s dag))
                      ($flat (tcalc:view $s flat))
                      ($frames (tcalc:view $s frames))
                      ($empty (tcalc:node $s EMPTY ()))
                      ($fed (hotg-feed-decls $s $decls ())))
                 (case $fed
                   (((fed-ok ((theorem-goal $thm-hash $claim)))
                       (let* (($set (tcalc:node $s SET ()))
                              ($ctxX (tcalc:node $s BIND ($empty $set)))
                              ($ctxXx (tcalc:node $s BIND ($ctxX $set)))
                              ($in (tcalc:inspect $s NAME ("73c9efe869770ab42f7cde0b33fe26bbc3e2bd157dad141c0c27d1e7348d60f5")))
                              ($x (tcalc:node $s DB (0)))
                              ($X (tcalc:node $s DB (1)))
                              ($in-x (tcalc:node $s APP ($in $x)))
                              ($mem (tcalc:node $s APP ($in-x $X)))
                              ($ctxH (tcalc:node $s ASSUME ($ctxXx $mem)))
                              ; Prove forall X:set, forall x:set, x :e X -> x :e X across flat/frames/dag
                              ($_r0 (tcalc:reg-set $flat 0 $ctxH))
                              ($_r1 (tcalc:reg-set $flat 1 0))
                              ($p-hyp (tcalc:reg-infer $flat 2 HYP (0 1)))
                              ($_b1 (tcalc:begin $frames PLAM))
                              ($_c1 (tcalc:cite $frames $ctxXx))
                              ($_c2 (tcalc:cite $frames $mem))
                              ($_c3 (tcalc:cite $frames $p-hyp))
                              ($p-imp (tcalc:return $frames))
                              ($p-inner (tcalc:infer $dag TLAM ($ctxX $set $p-imp)))
                              ($p-refl (tcalc:infer $dag TLAM ($empty $set $p-inner)))
                              ; Verify conversion against the Subq_refl claim lowered from mg:inventory
                              ($checks (hotg-is-true (tcalc:inspect $s CHECK ($p-refl $empty $claim))))
                              ; Publish under Megalodon's exact 64-hex theorem content hash
                              ($pub (tcalc:declare $s PUBLISH ($thm-hash $claim $p-refl)))
                              ($known (tcalc:infer $dag KNOWN ($empty $pub)))
                              ($support (tcalc:inspect $s SUPPORT ($known)))
                              ; Negative / pinned-grant controls: forged 64-hex hashes, grant sync, and tampered grant claim
                              ($forged-def (tcalc:declare $s DEFINE ("0000000000000000000000000000000000000000000000000000000000000000" $in)))
                              ($forged-pub (tcalc:declare $s PUBLISH ("0000000000000000000000000000000000000000000000000000000000000000" $claim $p-refl)))
                              ($ax-hash "64ad93d240a001e91d619642c36f7ea8387780b9860b748f282d12bc22d4a677")
                              ($univ (tcalc:inspect $s NAME ("5a50bfe3a33a99c34615616f54f10cc2df28717bcf140147a4c61b78529a8e94")))
                              ($ux (tcalc:node $s APP ($univ $x)))
                              ($ax-body (tcalc:node $s APP ($in-x $ux)))
                              ($ax-lprop (tcalc:node $s ALL ($set $ax-body)))
                              ($grant-sync (hotg-verify-axiom-node $s $ax-hash $ax-lprop))
                              ($empty-set (tcalc:inspect $s NAME ("e2a83319facad3a3d8ff453f4ef821d9da495e56a623695546bb7d7ac333f3fe")))
                              ($in-e (tcalc:node $s APP ($in $empty-set)))
                              ($bad-ax-lprop (tcalc:node $s APP ($in-e $empty-set)))
                              ($grant-tampered (hotg-verify-axiom-node $s $ax-hash $bad-ax-lprop)))
                         (hotg-checked-source
                           (gslt-parsed $gslt-ok)
                           (defs-admitted True)
                           (checks $checks)
                           (published-by-content-hash (hotg-is-sealed $pub))
                           (reused-known (hotg-is-sealed $known))
                           (axiom-support $support)
                           (forged-def $forged-def)
                           (forged-pub $forged-pub)
                           (grant-sync $grant-sync)
                           (grant-tampered $grant-tampered))))
                    ($bad (failed-feed $bad))))))
            ($other (unverified-document $other)))))
      ($other (unexpected-document $other)))))
