; Two desks rely on different parts of a declaration list. The first
; two questions concern the same desk; the last is a repeated request.
!(import! &self interface)
(= (offices $meter $fee)
    (module:install (quote (Source
       (Record (: mark (Definition Nat $meter)))
       (Record (: fare (Definition (Pi n Nat (Pi w (Id Nat (Ref mark) n) Nat))
                  (fn n (fn w $fee)))))
       (Record (: ticket (Definition (Pi n Nat (Pi w (Id Nat n n) Nat))
                  (fn n (fn w n)))))))))
!(bind! &old (offices zero zero))
!(bind! &price (offices zero (quote (succ zero))))
!(bind! &same (offices (quote (App (fn k Nat k) zero)) zero))
!(bind! &changed (offices (quote (succ zero)) zero))

!(bind! &orders (quote (
   (Ask (Ref ticket) (zero (Refl zero)))
   (Ask (Ref ticket) ((succ zero) (Refl zero)))
   (Ask (Ref fare) (zero (Refl zero)))
   (Ask (Ref ticket) (zero (Refl zero))))))
!(bind! &revised (quote (
   (Ask (Ref ticket) ((succ zero) (Refl (succ zero))))
   (Ask (Ref fare) (zero (Refl zero)))
   (Ask (Ref ticket) (zero (Refl zero)))
   (Ask (Ref ticket) ((succ zero) (Ref missing)))
   (Ask (Ref ticket) (zero (Refl zero))))))

; Proofs counts distinct reused and new judgments. A change to the
; price is invisible to the questions. A new expression for the same
; meter changes the required equation. Changing its value stops fare.
!(let* (((Portfolio $initial $obs $again) (interface:portfolio &old &orders 1200000))
        ((Missing $redo) (App $again (At &same &orders)))
        ((Portfolio $price $obs2 $v) (App $again (At &price &orders)))
        ((Portfolio $extra $obs3 $next) (App $v (Revise &price &revised 1200000)))
        ((Portfolio $detour (Current $new $claims $now) $keep)
           (App $next (Revise &changed &revised 1200000)))
        ($record (App $keep Archive))
        ((Portfolio $proofs $view $rest) (interface:open-portfolio &changed &revised $record 1200000)))
  (Edited $initial (Recheck (map-atom $redo (Course $head $args $ds $T) $head)) $price $extra $detour $now $proofs (== $record (App $rest Archive))))

; Keeping a local proof need not force a larger disclosure. Here the
; ticket at one is no longer requested. Its old block has two rows.
!(bind! &visible (quote (
      (Ask (Ref fare) (zero (Refl zero)))
      (Ask (Ref ticket) (zero (Refl zero))))))
(= (widths (Cover $id $ask $pieces))
   (map-atom $pieces (Reviewed $k (Courses $claims) $p) (size-atom $claims)))
!(let* (((Portfolio $_i $all $visit) (interface:portfolio &old &orders 1200000))
        ((Portfolio $cost $current $subset) (App $visit (At &old &visible)))
        ($wide (App $subset Archive))
        ($pending (App $subset (Extract 0)))
        ((Extracted $work $narrow) (App $subset (Extract 1200000)))
        ((Portfolio $cost2 $copy $again) (interface:open-portfolio &old &visible $narrow 1200000))
        ((Extracted $reused $same) (App $again (Extract 0))))
   (Visible $cost (widths $wide) $pending $work (widths $narrow)
     (Replay (== $copy $current)) $reused (== $same $narrow)))
