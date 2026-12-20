(= (prepared-read-head $value) (car-atom $value))
(= (prepared-read-tail $value) (cdr-atom $value))
(= (prepared-read-size $value) (size-atom $value))

;; The result still refers to the caller's variable after it leaves the register.
!(let $out (prepared-read-head (quote ($captured ignored)))
   (let $captured assigned (selected $out)))
!(let $out (prepared-read-tail (quote (discard $captured $captured)))
   (let $captured assigned (suffix $out)))
!(prepared-read-size (quote ($open ($open a) 7)))

;; These returned forms use the existing intrinsic outcome protocol.
!(collapse (prepared-read-head (quote (Empty $capture))))
!(collapse (prepared-read-tail (quote (discard Error $capture))))
!(prepared-read-head ())
!(prepared-read-size ())
!(prepared-read-size ordinary-symbol)

;; The public registry and store effects stay on the ordinary route.
(= (read-after-write $value)
   (let $ignored (add-atom &self (prepared-read-witness once))
      (prepared-read-head $value)))
!(let $out (read-after-write (quote ($captured ignored)))
   (let $captured committed (selected $out)))
!(collapse (match &self (prepared-read-witness $how) $how))

;; A ready classification reads the current callable registry. The selected
;; value keeps the caller's identity through a fresh lexical slot.
(= (prepared-read-symbol $value)
   (if (== (get-metatype $value) Symbol) symbolic callable))
(= (prepared-read-capture $pair)
   (let $item (car-atom $pair)
     (if (== Variable (get-metatype $item)) $item fallback)))
!(prepared-read-symbol prepared-read-new-name)
!(add-atom &self (= (prepared-read-new-name) present))
!(prepared-read-symbol prepared-read-new-name)
!(remove-atom &self (= (prepared-read-new-name) present))
!(prepared-read-symbol prepared-read-new-name)
!(let $out (prepared-read-capture (quote ($captured payload)))
   (let $captured kept (selected $out)))
!(prepared-read-capture (quote (published payload)))

;; A cons match with pending siblings grows its private worklist. A later
;; mismatch must discard a binding made while matching the first field.
(= (prepared-read-wide ((cons marked $tail) a b c d e f g h i j end)) (wide $tail))
(= (prepared-read-wide $value) fallback)
!(collapse (prepared-read-wide ((marked rest) a b c d e f g h i j end)))
!(let $_ (once (prepared-read-wide (($first rest) a b c d e f g h i j wrong)))
   (observed $first))
