; The host grants a verifier for named inputs. A receipt can be
; inspected or compared. It is not a callable authority.
(= (mm:check $service $authority $key)
   (let $reply ($service $key)
     (case $reply
       (((CheckedBy $who $source $verdict)
          (if (and (== $who $authority) (== $source $key))
              $verdict WrongReceipt))
        ($other Unavailable)))))

(= (mm:verified $service $authority $key)
   (case (mm:check $service $authority $key)
     (((Verified $count) (Established $key $count))
      ((Incomplete $n $k) (Open $key $k))
      ((Rejected $code) (Invalid $key $code))
      ($other (Unresolved $key $other)))))
