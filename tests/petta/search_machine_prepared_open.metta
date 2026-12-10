;; Return a field through a private slot while the caller still owns it.
(= (prepared-open-lookup $pairs $key)
  (if (== $pairs ()) $key
    (let (($found $value) $rest) ((car-atom $pairs) (cdr-atom $pairs))
      (if (== $key $found) $value (prepared-open-lookup $rest $key)))))

(= (prepared-open-shape $value)
  (if (== (get-metatype $value) Expression)
    (let $head (car-atom $value) (get-metatype $head))
    (get-metatype $value)))

(= (prepared-open-tuple $value)
  (let (($left $right) $rest) $value (Tuple $left $right $rest)))

(= (prepared-open-repeated $value)
  (let ($field $field) $value matched))

!(let $value (prepared-open-lookup (quote ((z 9) (a $shared) (b $shared))) a)
   (let $shared updated (kept $value $shared)))
!(let $value (prepared-open-shape $unknown) (lookup-observed $value))
!(let $value (prepared-open-shape (quote ($unknown nested))) (head-observed $value))

;; Unknown tuple roots and repeated binders can refine the caller.
!(let $value (prepared-open-tuple (quote ($unknown fixed)))
   (let (a b) $unknown $value))
!(let $value (prepared-open-repeated (quote ($unknown key))) (after-repeat $value $unknown))
!(let $key (prepared-open-lookup () $key) (let $key one (overlap $key)))
!(let $value (prepared-open-lookup (quote ((a 1) (b 2))) b) (closed $value))

;; The reached observation reads the live function registry.
!(prepared-open-shape (quote (open-widget $field)))
!(add-atom &self (= (open-widget) installed))
!(prepared-open-shape (quote (open-widget $field)))
!(remove-atom &self (= (open-widget) installed))
!(prepared-open-shape (quote (open-widget $field)))

;; Refusing a reached tuple comparison preserves the preceding print.
(= (prepared-after-write $value)
  (let $_ (println! "entered once")
    (prepared-open-tuple $value)))
!(let $value (prepared-after-write (quote ($unknown fixed)))
   (let (a b) $unknown $value))

(= (prepared-open-choices $value) (Began $value))
(= (prepared-open-choices $value) (Began $value))
(= (prepared-open-choices $value) (After $value))
!(let $result (collapse (prepared-open-choices $caller))
   (let $caller known $result))
!(let $result (once (prepared-open-choices $caller))
   (let $caller known $result))
