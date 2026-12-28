; A file that fails takes back what it has done itself to the space that it was to be loaded
; into: rows, functions and rules, those that it has brought and those that it has taken away.
; What others have done there meanwhile stays.
!(import! &self waiting)
(= (add-row $space $n) (add-atom $space (row $n)))
(= (even $n) (if (== $n 0) yes (odd (- $n 1))))
(= (odd $n) (if (== $n 0) no (even (- $n 1))))
(= (show $where $space)
   (let* (($rows (collapse (match $space (row $n) $n)))
          ($rules (collapse (get-atoms (waiting $space)))))
     (println! ($where (msort $rows) (length $rules) (even 4) (price 3)))))
!(import! &elsewhere ../parts/waits)
(row 1)
!(whenever (transform &self (read (task $n)) (println! (did $n))))
!(whenever (transform &self (take (order $n)) (println! (served $n))))
!(add-atom &self (task 1))

; beside others, one of whom brings a row like one of the file's
!(let $_ (collapse (hyperpose ((catch (import! &self ../parts/stops)) (add-row &self 2) (add-row &self 20)))) (show beside &self))
; the same where the file does it in transactions
!(let $_ (catch (import! &self ../parts/stops_in_steps)) (show alone &self))
!(let $_ (collapse (hyperpose ((catch (import! &self ../parts/stops_in_steps)) (even 4)))) (show beside &self))
; and where one that it loads into another space leaves a rule at the same one, which stays
!(let $_ (catch (import! &sixth ../parts/leaves_rules)) (show sixth &sixth))
; where a file catches that and goes on, alone and beside others, in a transaction and not
!(let $_ (import! &second ../parts/goes_on) (show second &second))
!(let $_ (collapse (hyperpose ((import! &third ../parts/goes_on) (add-row &third 2) (add-row &third 201)))) (show third &third))
!(let $_ (transaction (import! &fourth ../parts/goes_on)) (show fourth &fourth))
!(let $_ (collapse (hyperpose ((transaction (import! &fifth ../parts/goes_on)) (add-row &fifth 2)))) (show fifth &fifth))
; and where it fails itself afterwards
!(let $_ (catch (import! &self ../parts/stops_later)) (show alone &self))
!(let $_ (collapse (hyperpose ((catch (import! &self ../parts/stops_later)) (add-row &self 3) (add-row &self 40)))) (show beside &self))
!(let $_ (transaction (catch (import! &self ../parts/stops_later))) (show alone &self))
!(let $_ (collapse (hyperpose ((transaction (catch (import! &self ../parts/stops_later))) (add-row &self 4)))) (show beside &self))
; Nothing of it counts as loaded.
!(let $_ (collapse (hyperpose ((import! &self ../parts/goes_on) (add-row &self 6)))) (show again &self))
!(add-atom &self (order 1))
!(add-atom &self (task 2))
