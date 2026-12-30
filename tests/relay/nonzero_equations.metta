; Compare a true identity with a changed factor. Every change is
; invisible when k, m and n are equal. The input 1, 2, 3 separates them.
!(include "arithmetic_search.metta")
!(import! &self system)
!(import! &self str)
!(bind! &trial (case (system:args)
   ((($rules $steps) (Trial $rules (str:string->number (str:concat $steps ""))))
    (() (Trial distribution 3000000)))))
(= (compare $name ($left $right $changed))
   (let* (((Trial $choice $more) &trial)
          ($hints (case $choice
             ((distribution (quote (using times-over-plus times-add-right plus-assoc)))
              (extended (quote (using times-over-plus times-add-right plus-assoc
                               times-zero times-succ plus-zero plus-succ)))))))
     (Result $name (Goal (seek-law $left $right $hints 1000000 $more))
                   (Changed (seek-law $left $changed $hints 1000000 $more)))))

!(compare Associativity (quote (
    (times (times k m) n)
    (times k (times m n))
    (times m (times m n)))))

!(compare Square (quote (
    (times (plus k m) (plus k m))
    (plus (times k k) (plus (times k m) (plus (times m k) (times m m))))
    (plus (times k k) (plus (times k m) (plus (times m k) (times k k)))))))

!(compare Rectangle (quote (
    (times (plus k m) (plus n k))
    (plus (plus (times k n) (times k k)) (plus (times m n) (times m k)))
    (plus (plus (times k n) (times k k)) (plus (times m n) (times m n))))))

!(compare CommonFactor (quote (
    (plus (times k (plus m n)) (times m (plus m n)))
    (times (plus k m) (plus m n))
    (times (plus k m) (plus n n)))))

!(compare Successor (quote (
    (times (succ k) (plus m n))
    (plus (plus m n) (plus (times k m) (times k n)))
    (plus (plus m n) (plus (times k m) (times m n))))))

!(compare Regroup (quote (
    (plus (times k m) (plus (times k n) (times m n)))
    (plus (times k (plus m n)) (times m n))
    (plus (times k (plus m n)) (times n n)))))
