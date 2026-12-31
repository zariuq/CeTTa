; Three Spaces with identical uniquely-ordered DAG equations added in three orders.
!(bind! &sp1 (new-space))
!(add-atom &sp1 (quote (= (twice $n) (case $n ((zero zero) ((succ $k) (succ (succ (twice $k)))))))))
!(add-atom &sp1 (quote (= (add $x $y) (case $x ((zero $y) ((succ $k) (succ (add $k $y))))))))
!(add-atom &sp1 (quote (= (multiply $x $y) (case $x ((zero zero) ((succ $k) (add $y (multiply $k $y))))))))

!(bind! &sp2 (new-space))
!(add-atom &sp2 (quote (= (multiply $x $y) (case $x ((zero zero) ((succ $k) (add $y (multiply $k $y))))))))
!(add-atom &sp2 (quote (= (add $x $y) (case $x ((zero $y) ((succ $k) (succ (add $k $y))))))))
!(add-atom &sp2 (quote (= (twice $n) (case $n ((zero zero) ((succ $k) (succ (succ (twice $k)))))))))

!(bind! &sp3 (new-space))
!(add-atom &sp3 (quote (= (add $x $y) (case $x ((zero $y) ((succ $k) (succ (add $k $y))))))))
!(add-atom &sp3 (quote (= (multiply $x $y) (case $x ((zero zero) ((succ $k) (add $y (multiply $k $y))))))))
!(add-atom &sp3 (quote (= (twice $n) (case $n ((zero zero) ((succ $k) (succ (succ (twice $k)))))))))

; 3-argument recursive equation space.
!(bind! &tri-sp (new-space))
!(add-atom &tri-sp (quote (= (add $x $y) (case $x ((zero $y) ((succ $k) (succ (add $k $y))))))))
!(add-atom &tri-sp (quote (= (add3 $x $y $z) (case $x ((zero (add $y $z)) ((succ $k) (succ (add3 $k $y $z))))))))
!(add-atom &tri-sp (quote (= (tri $x $y $z)
   (case $x ((zero (case $y ((zero $z) ((succ $j) (succ (tri zero $j $z))))))
             ((succ $k) (succ (tri $k $y $z))))))))

; Non-cyclic shadowed space (fn caller shadows caller -> must produce 0 Bekic factories!).
!(bind! &nc-sp (new-space))
!(add-atom &nc-sp (quote (= (caller $x) (leaf-fn $x))))
!(add-atom &nc-sp (quote (= (leaf-fn $x) (App (fn caller (caller $x)) (fn v (succ v))))))

; Mutual spaces: (even, odd) AND reversed (odd, even), plus 3-way and mixed multi-arg!
!(bind! &mut-sp (new-space))
!(add-atom &mut-sp (quote (= (even $n) (case $n ((zero True) ((succ $k) (odd $k)))))))
!(add-atom &mut-sp (quote (= (odd $n) (case $n ((zero False) ((succ $k) (even $k)))))))

!(bind! &mut-rev (new-space))
!(add-atom &mut-rev (quote (= (odd $n) (case $n ((zero False) ((succ $k) (even $k)))))))
!(add-atom &mut-rev (quote (= (even $n) (case $n ((zero True) ((succ $k) (odd $k)))))))

!(bind! &m3-sp (new-space))
!(add-atom &m3-sp (quote (= (r0 $n) (case $n ((zero True) ((succ $k) (r1 $k)))))))
!(add-atom &m3-sp (quote (= (r1 $n) (case $n ((zero False) ((succ $k) (r2 $k)))))))
!(add-atom &m3-sp (quote (= (r2 $n) (case $n ((zero False) ((succ $k) (r0 $k)))))))

!(bind! &mix-sp (new-space))
!(add-atom &mix-sp (quote (= (even-add $n $acc) (case $n ((zero $acc) ((succ $k) (odd-add $k (succ $acc))))))))
!(add-atom &mix-sp (quote (= (odd-add $n $acc) (case $n ((zero zero) ((succ $k) (even-add $k (add (succ zero) $acc))))))))
!(add-atom &mix-sp (quote (= (add $x $y) (case $x ((zero $y) ((succ $k) (succ (add $k $y))))))))
