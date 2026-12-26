; Can the traveller reach the sea? Four reports and what each one shows.
!(import! &self reach)
(= (land) ((Road here mill) (Road mill bridge) (Road bridge here) (Road ferry sea)))
(= (coast) ((Road here (km 0)) (Road (km $n) (km (s $n)))))

; A walk shows that a place can be reached.
!(reach:explore (land) here bridge 10)
; All places have been seen, and the sea is not among them.
!(bind! &seen (reach:explore (land) here sea 10))
!(reach:check (land) here sea &seen)

; On an endless road no search ends. This is not a report of absence.
!(let $r (reach:explore (coast) here sea 3) (reach:check (coast) here sea $r))
; A region shows it: here and all milestones. Every road that starts in
; the region ends in it, and the sea is outside.
!(reach:check (coast) here sea (Fence here (km $n)))
; Too small a region does not fit. That shows nothing about the sea.
!(reach:check (coast) here sea (Fence here (km 0)))

; Someone builds a road. Both reports are about the old map.
(= (land-now) (cons-atom (Road bridge ferry) (land)))
(= (coast-now) (cons-atom (Road (km (s (s 0))) sea) (coast)))
!(reach:check (land-now) here sea &seen)
!(reach:check (coast-now) here sea (Fence here (km $n)))
; The search goes on from what was seen before.
!(reach:resume (land-now) sea &seen 10)
!(reach:explore (coast-now) here sea 10)
