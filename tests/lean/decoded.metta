; In the place of the world outside, for the protocol of the driver on data: the lines of a
; file are records that are decoded already, as the kernel hears them, and a source says what
; stands in a list. These are the only functions that the protocol uses and does not define,
; besides those of the kernel.
(= (check:decoded $record) $record)
(= (check:as-record $record) $record)
(= (witness:next (Says (cons $witness $more)) $_goal) (Next $witness (Says $more)))
