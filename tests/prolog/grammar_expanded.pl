% Difference-list clauses written directly, accepted in both ISO profiles.
skip_codes([97|T],R) :- !, skip_codes(T,R).
skip_codes([98|T],R) :- !, skip_codes(T,R).
skip_codes(S,S).
uncommitted([97|T],R) :- uncommitted(T,R).
uncommitted(S,S).
