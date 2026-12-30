% The same where the arguments of terms can be assigned, and the assignments themselves.
:- dynamic assigns/1.
assigns(T) :- setarg(1, T, b).
:- include(table_captures).

/* ----- Arguments assigned since the entry ----- */

p(assigned, X) :- one(assigned), catch(( T = box(a), setarg(1, T, b), p(assigned, Y), Y < 3, X is Y+1 ), oops, X = oops).
p(assigned, 0).
law(all(assigned, L), L, [[0,1,2,3]]).
p(back, X) :- one(back), T = box(a),
    catch(( setarg(1, T, b), p(back, Y), Y == 0, throw(ball) ), ball, true), arg(1, T, X).
p(back, 0).
law(all(back, L), L, [[0,a]]).
p(on, X) :- one(on), T = box(a), catch(( setarg(1, T, b), garbage_collect, p(on, Y), Y == 0 ), ball, true), arg(1, T, X).
p(on, 0).
law(all(on, L), L, [[0,b]]).
p(later, X) :- one(later), T = box(a),
    catch(( setarg(1, T, b), p(later, Y), Y == 0, setarg(1, T, c) ), ball, true), arg(1, T, X).
p(later, 0).
law(all(later, L), L, [[0,c]]).
p(nested, X) :- one(nested), T = box(a), S = in(T),
    catch(( setarg(1, T, b),
            catch(( setarg(1, T, c), p(nested, Y), Y == 0, arg(1, S, T1), arg(1, T1, C), throw(in(C)) ),
                  in(C), ( arg(1, T, B), throw(out(C, B)) )) ),
          out(C, B), ( arg(1, S, T2), arg(1, T2, A), X = s(C, B, A) )).
p(nested, 0).
law(all(nested, L), L, [[0,s(c,b,a)]]).
% The argument is a variable that something waits for since the entry.
p(awaited, X) :- one(awaited), T = box(a, _),
    catch(( dif(T, box(_, c)), p(awaited, Y), Y == 0, setarg(2, T, d) ), _, true), arg(2, T, X).
p(awaited, 0).
law(all(awaited, L), L, [[0,d]]).

:- initialization(( check_laws(table_captures_changing), halt )).
