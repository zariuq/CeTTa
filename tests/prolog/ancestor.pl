parent(alice,bob).
parent(bob,carol).
parent(alice,david).

ancestor(X,Y) :- parent(X,Y).
ancestor(X,Z) :- parent(X,Y), ancestor(Y,Z).
