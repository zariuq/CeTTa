; Two services can read the same policy. Both need the last credit.
; The office owner issues the grants and keeps the decision record.
(= (dispatch $where $name)
   (world:grant $where
     (quote (Rule (, (read (Policy)) (take (Request $name)) (take (Credit 7)))
                  (Sent $name)))))
!(bind! &desk (world:new (quote ((Policy) (Credit 7) (Request east) (Request west)))))
!(bind! &copy (world:fork &desk))
!(bind! &a (dispatch &desk east))
!(bind! &b (dispatch &desk west))
!(bind! &copy-b (dispatch &copy west))
!(bind! &one (world:propose &desk &a))
!(bind! &two (world:propose &desk &b))
!(bind! &other (world:propose &copy &copy-b))

; Both proposals are valid here. Trying either first rules out the other.
!(preview &one)
!(preview &two)
!(commit &a &one)
!(commit &b &two)
!(world:propose &desk &b)
!(world:facts &desk)

; A fork can decide independently. Counting both receipts as actions
; of one office would spend credit 7 twice.
!(world:propose &desk &copy-b)
!(commit &copy-b &other)
!(world:facts &copy)

; With independent credits, both orders can run. Read each ticket
; at the current revision. The results as a bag agree.
(= (personal $where $name)
   (world:grant $where
     (quote (Rule (, (read (Policy)) (take (Request $name)) (take (Credit $name)))
                  (Sent $name)))))
(= (in-order $a $b)
   (let* (($room (world:new (quote
             ((Policy) (Credit east) (Credit west) (Request east) (Request west)))))
          ($first (personal $room $a))
          ($second (personal $room $b))
          ((Committed ((Sent $a))) (commit $first (world:propose $room $first)))
          ((Committed ((Sent $b))) (commit $second (world:propose $room $second))))
     (world:facts $room)))
!(bind! &ew (in-order east west))
!(bind! &we (in-order west east))
!(Orders &ew &we)
!(SameBag (== (reify (superpose &ew)) (reify (superpose &we))))

; A write may affect somebody else's test of absence. Neither takes
; anything. The offers must be checked in their actual order.
(= (lock $room)
   (world:grant $room (quote (Rule (read (Policy)) (Lock)))))
(= (unless-locked $room)
   (world:grant $room (quote (Rule (, (read (Policy)) (absent (Lock))) (Sent)))))
!(bind! &left (world:new (quote ((Policy)))))
!(bind! &right (world:fork &left))
!(bind! &issue (unless-locked &left))
!(bind! &close (lock &left))
!(commit &issue (propose &issue))
!(commit &close (propose &close))
!(bind! &reverse (lock &right))
!(commit &reverse (propose &reverse))
!(propose (unless-locked &right))
