(: nested (F x))
(:< (F $x) (F (F $x)))
!(pragma! max-type-depth 2)
!(get-type (nested))
