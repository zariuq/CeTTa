; The same outstanding computation crosses an edit. A new search
; sees both occurrences under the updated rule.
!(import-as! &self language lang)
!(bind! &m (lang:compile (quote (Language Colors
       ((Rewrite palette (tag) red)
        (Rewrite paint (paint $n) (amb (Color $n (tag)) (Color (+ $n 1) (tag)))))))))
!(bind! &work (work:live (lang:run &m (quote (paint 1)))))
!(work:schedule &work dfs)
!(take &work 1)
!(lang:change &m (quote (Rewrite palette (tag) red)) (quote (Rewrite palette (tag) blue)))
!(take &work 2)
!(lang:run &m (quote (paint 1)))
