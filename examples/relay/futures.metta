; Looking one step into a box, all we know is that it isn't empty.
; The next look may find only an empty child, only a nonempty child,
; or both. The third possibility was invisible on the first look.
!(import! &self relay_extensions)
(= (loop-view $d) (Picture 0 ((0))))
(= (short-view $d) (Picture 0 ((1) ())))
(= (split-view $d) (Picture 0 ((1 2) () (2))))
!(bind! &seen (set:observe (Perspectives loop-view) (Depth 1)))
!(== &seen (set:observe (Perspectives short-view) 1))
!(== &seen (set:observe (Perspectives split-view) 1))
!(set:extension-count &seen 10)
!(bind! &future (set:extensions &seen))
!(take &future 2)
!(take &future 2)
!(bind! &both (set:extension &seen 2))
!(== &both (set:observe (Perspectives split-view) 2))
!(== &seen (set:project &both 1))
!(set:children &both)
!(map-atom (set:children &both) $child (set:probe-view $child &both))
!(set:project &seen 2)

; Uniform filling preserves the old report but is not exhaustive.
!(set:futures &seen)
!(set:futures (set:observe (set:empty) 1))
!(bind! &more (set:observe (Perspectives loop-view) 4))
!(set:extension-count &more 1000)
!(set:extension-count &more (integer:shift-left 1 128))
!(== &more (set:project (set:extension &more 1000000000000) 4))
