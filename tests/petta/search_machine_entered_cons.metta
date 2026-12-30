;; Both operands share the caller's variable and publish in written order.
(= (head-visit $x)
  (let $_ (add-atom &self (Receipt head)) (Head $x $x)))
(= (tail-visit $x)
  (let $_ (add-atom &self (Receipt tail)) (quote ($x tail))))
(= (entered-cons $mode $x)
  (if (== (get-metatype $mode) Symbol)
    (cons-atom (head-visit $x) (tail-visit $x))
    (add-atom &self (= (forbidden-cons-branch) wrong))))
!(let $out (entered-cons mode $shared) (let $shared linked $out))
!(collapse (match &self (Receipt $item) $item))

;; The tail must read the function installed by the preceding operand.
(= (cons-installer $x)
  (let $_ (add-atom &self (= (new-cons-tail $y) (Installed $y))) first))
(= (entered-live-tail $mode $x)
  (if (== (get-metatype $mode) Symbol)
    (cons-atom (cons-installer $x) (new-cons-tail $x))
    (add-atom &self (= (forbidden-cons-branch) wrong))))
!(let $out (entered-live-tail mode $payload) (let $payload probe $out))

;; The executing operand contributes both answers and publishes once.
(= (counted-generator $x)
  (let $_ (add-atom &self (Receipt generator)) (superpose ($x other $x))))
(= (entered-duplicate $mode $x)
  (if (== (get-metatype $mode) Symbol)
    (cons-atom (counted-generator $x) (quote (end)))
    (add-atom &self (= (forbidden-cons-branch) wrong))))
!(collapse (let $out (entered-duplicate mode $payload) (let $payload twice $out)))
!(collapse (match &self (Receipt generator) seen))
!(let $out (once (entered-duplicate mode $payload)) (let $payload first-chosen $out))

;; The list is made after its operands, so a destination that rejects it
;; leaves none of their effects out.
(= (inverse-head $x)
  (let $_ (add-atom &self (Receipt inverse)) $x))
(= (entered-inverse $mode $x)
  (if (== (get-metatype $mode) Symbol)
    (cons-atom (inverse-head $x) (quote (end)))
    (add-atom &self (= (forbidden-cons-branch) wrong))))
!(collapse (let () (entered-inverse mode inverse-value) unexpected))
!(collapse (match &self (Receipt inverse) seen))
!(collapse (match &self (= (forbidden-cons-branch) $answer) $answer))
