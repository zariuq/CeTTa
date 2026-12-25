slow(X, Y) :- Y is X * 2.
par(R) :- findall(V, eval([hyperpose, [[slow, 1], [slow, 2]]], V), Vs), sort(Vs, R).
parfirst(R) :- once(eval([hyperpose, [[slow, 1], [slow, 2]]], R0)), ( R0 =:= 2 ; R0 =:= 4 ), !, R = some.
parfun(R) :- findall(V, eval([branches, 3], V), Vs), sort(Vs, R).
pfa(R) :- once(eval([hyperpose, [[slow, 1], [slow, 2]]], R0)), ( R0 =:= 2 ; R0 =:= 4 ), !, R = got(some).
pfb(R) :- once(eval([superpose, [[slow, 1], [slow, 2]]], R0)), R = got(R0).
pfc(R) :- eval([superpose, [[slow, 1], [slow, 2]]], R0), !, R = got(R0).
pfd(R) :- findall(V, eval([superpose, [[slow, 1], [slow, 2]]], V), R).
pfe(R) :- findall(V, eval([hyperpose, [[slow, 1], [slow, 2]]], V), Vs), sort(Vs, R).
