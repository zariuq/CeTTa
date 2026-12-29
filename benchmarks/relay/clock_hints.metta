; The receiver knows the clock and its theorem. Checking the saved
; term in a fresh program only needs the declarations in this section.
!(import! &self identity (sym))
!(import! &self set-laws (transport))
!(import! &self develop (develop))
!(develop &self (quote (
  (data Clock tick tock)
  (next : Clock -> Clock)
  (= (next tick) tock)
  (= (next tock) tick)
  (theorem back (c : Clock) (== (next (next c)) c) (induction c)))))

; Local computation
!(import! &self region)
!(bind! &clock (region:freeze))
!(bind! &plain (region:open &clock Plain Clock ()))
!(bind! &time (region:open &clock Time Clock (quote (back))))

(= (carry-tick $scope)
   (region:derive &clock $scope
     (quote (type:transport (fn x Clock (Id Clock x tick))
              (fn c Clock c) (fn c Clock (Ref next (Ref next c)))))))

; Measurements
!(include "hint_cost.metta")
(= (compare-move)
   (let* (((Derived (Checked $t) $p) (carry-tick &time))
          ($check (quote (car-atom (type:check $p $t))))
          ($derive (quote (let (Derived $result $path) (carry-tick &time) (car-atom $result))))
          ($publish (quote (let (Derived (Checked $type) $proof) (carry-tick &time)
                      (source:write sexpr (quote (Source (Ask (car-atom (type:check $proof $type))))))))))
     (if (== (carry-tick &plain) (Outside different-forms))
       (hint:report "transport"
          ((Sample "derive" (str:byte-length (hint:ask $derive)) $derive Checked)
           (Sample "publish" (str:byte-length (hint:ask $publish)) $publish (hint:ask $check))
           (Sample "check" (str:byte-length (hint:ask $check)) $check Checked)))
       UnexpectedPlain)))
!(compare-move)
