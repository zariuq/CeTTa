% Twin of merging_ground_four.p without its fourth clause.  Model: p and q true.
cnf(c1,axiom,p | q).
cnf(c2,axiom,~p | q).
cnf(c3,negated_conjecture,p | ~q).
