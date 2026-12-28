; Tables are stale until explicitly abolished, unless the table and
; its source both follow changes. Log actual runs, including misses.
!(import! &self (library lib_import))
!(import! &self (library lib_tabling))
!(import! &self (library lib_memo))
!(injectPrologCode ":- dynamic '&updates'/3 as incremental.")
!(injectPrologCode ":- table update_read/2 as incremental.")
!(injectPrologCode ":- table update_outer/2 as incremental.")
!(injectPrologCode ":- table update_late/2 as incremental.")
!(injectPrologCode ":- dynamic '&later'/3 as incremental.")
!(injectPrologCode ":- table update_plain_source/2 as incremental.")
!(tabled (update_saved $key))
(= (update_read $key) (match &updates (item $key $v) $v))
(= (update_outer $key)
   (let $_ (add-atom &runs $key) (update_read $key)))
(= (update_late $key) (match &later (item $key $v) $v))
(= (update_plain_source $key) (match &unchanged (item $key $v) $v))
(= (update_saved $key) (match &updates (item $key $v) $v))
(= (update_memo $key) (match &updates (item $key $v) $v))
!(memoize update_memo)

; Prime a child before its caller. The caller must inherit the earlier
; read on a cache hit as well as a fresh read on a cache miss.
!(add-atom &updates (item a b))
!(add-atom &updates (item z x))
!(Warm (collapse (update_read a)))
!(Seen (collapse (update_outer a)) (collapse (update_outer z)))
!(Miss (collapse (update_outer n)))
!(Saved (collapse (update_saved a)) (collapse (update_saved z)) (collapse (update_memo a)))
!(add-atom &different (item a c))
!(add-atom &updates (other a c))
!(add-atom &updates (item a c extra))
!(Unrelated (collapse (update_outer a)) (collapse (update_outer z)))
!(Before (msort (collapse (match &runs $x $x))))
!(let $alias &updates (add-atom $alias (item a c)))
!(add-atom &updates (item n new))
!(Changed (msort (collapse (update_outer a))) (collapse (update_outer z)) (collapse (update_outer n)))
!(After (msort (collapse (match &runs $x $x))))

; One selected subgoal, then all calls of this function. Neither asks
; the memoized function to run again.
!(add-atom &updates (item z y))
!(Stale (collapse (update_saved a)) (collapse (update_saved z)))
!(progn (translatePredicate (abolish_table_subgoals (Predicate (quote (update_saved a $result))))) True)
!(One (msort (collapse (update_saved a))) (collapse (update_saved z)))
!(progn (translatePredicate (functor $g update_saved 2))
        (translatePredicate (abolish_table_subgoals $g)) True)
!(All (msort (collapse (update_saved z))) (collapse (update_memo a)))

; Removing one support does not remove a second, independent support.
!(add-atom &updates (item a c))
!(remove-atom &updates (item a b))
!(Left (collapse (update_outer a)))
!(remove-atom &updates (item a c))
!(Gone (collapse (update_outer a)))

; Declare this source after its reader, then contrast an ordinary source.
; Even the empty result before this space exists depends on its name.
!(Absent (collapse (update_late a)))
!(add-atom &later (item a b))
!(add-atom &unchanged (item a b))
!(Sources (collapse (update_late a)) (collapse (update_plain_source a)))
!(add-atom &later (item a c))
!(add-atom &unchanged (item a c))
!(Policies (msort (collapse (update_late a))) (collapse (update_plain_source a)))

; A nullary Prolog goal can also be called directly by name.
!(add-atom &updates (item a old))
!(Primed (collapse (update_saved a)))
!(add-atom &updates (item a new))
!(Unchanged (collapse (update_saved a)))
!(callPredicate abolish_all_tables)
!(Cleared (msort (collapse (update_saved a))) (collapse (update_memo a)))
