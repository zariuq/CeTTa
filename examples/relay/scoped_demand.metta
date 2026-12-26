!(import! &self relay (with-demand twice))

; This client has no policy of its own.
(= (report $use)
   (($use (quote (amb red blue))) twice))
!(with-demand name report)
!(with-demand need report)
!(with-demand eager report)

; An inner request refers to the same branch-local choice.
(= (local $use)
   (($use (quote (amb 1 2))) (fn sample
     (($use (quote (+ (sample ()) 2))) (fn plus-two
       (Pair (sample ()) (plus-two ())))))))
!(with-demand need local)
!(with-demand name local)

; Choose one default for a group of clients and override it locally.
(= (unused $use) (($use (quote (amb red blue))) (fn sample (quote held))))
(= (section $use) (Summary (unused $use) (with-demand eager unused)))
!(with-demand need section)
!(with-demand need (fn use
   ((use (quote (quote (+ 1 2)))) twice)))
