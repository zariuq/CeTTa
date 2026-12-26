:- use_module(laws).
:- use_module(library(exceptions)).
:- use_module(library(lists)).
:- discontiguous law/3.

/* Kinds of exceptions with names. */

:- multifile exceptions:error_term/2, exceptions:exception_term/2.
exceptions:error_term(shop, sold_out(_)).
exceptions:exception_term(shop, closed).

:- exception_type(mine, my_ball(_)).
:- exception_type(mine, error(type_error(_, _), _)).
:- exception_type(pair, p(X, X)).
:- exception_type(file_error, my_file).

/* A module that has a kind of its own. */
ek2_text(":- module(ek2, []).\n\c
:- use_module(library(exceptions)).\n\c
:- exception_type(ours, b(_)).\n\c
f(Kind, Ball, Answer) :-\n\c
    ( catch(exception(Kind, Ball), error(Formal, _), true) -> Answer = is(Formal)\n\c
    ; Answer = no ).\n").

/* kind(+Kind, +Ball, -Answer) */
kind(Kind, Ball, Answer) :-
    (   catch(exception(Kind, Ball), error(Formal, _), true)
    ->  ( nonvar(Formal) -> Answer = Formal ; Answer = yes )
    ;   Answer = no
    ).
/* catch/4 lets the others pass. */
law(( member(G-K, [open(no_such_file, read, _)-file_error, (_ is 1/0)-evaluation_error,
     atom_length(f(x), _)-mine, throw(my_ball(1))-mine, throw(closed)-shop,
     throw(error(sold_out(a), _))-shop, throw(time_limit_exceeded)-timeout]), catch(G, K, E, true),
     ( E = error(F, _) -> true ; F = E ) ), F,
    [existence_error(source_sink, no_such_file), evaluation_error(zero_divisor),
     type_error(string, f(x)), my_ball(1), closed, sold_out(a), time_limit_exceeded]).
law(( member(G-K, [open(no_such_file, read, _)-timeout, throw(foo)-mine, atom_length(_, _)-mine,
     throw(p(1, 2))-pair]), catch(catch(G, K, _, true), E, true),
     ( E = error(F, _) -> true ; F = E ) ), F,
    [existence_error(source_sink, no_such_file), foo, instantiation_error, p(1, 2)]).
law(catch(member(X, [1, 2]), mine, _, true), X, [1, 2]).
law(catch(throw(my_ball(X)), mine, _, member(X, [3, 4])), X, [3, 4]).
law(( catch(( member(X, [1, 2, 3]), X > 1, throw(my_ball(X)) ), mine, my_ball(Y), true) ), X-Y, [_-2]).
law(( call_cleanup(catch(true, mine, _, true), D = yes),
     call_cleanup(catch(throw(my_ball(1)), mine, _, true), E = yes) ), D-E, [yes-yes]).
law(( catch(true, no_such_kind, _, fail),
     catch(catch(throw(x), no_such_kind, _, true), error(E, _), true) ), E,
    [existence_error(exception_type, no_such_kind)]).
law(( member(G, [_, 1]), catch(catch(G, mine, _, true), error(E, _), true) ), E,
    [instantiation_error, _]).

/* The kind of a ball. */
law(( member(K-B, [mine-my_ball(_), mine-foo, mine-error(type_error(a, b), _), mine-error(_, _),
     pair-p(1, 1), pair-p(1, 2), pair-p(_, _), pair-p(Z, Z), file_error-my_file,
     file_error-error(permission_error(open, source_sink, f), _),
     network_error-error(socket_error(a, b), _), shop-closed, other-x, f(x)-x]), kind(K, B, R) ), R,
    [yes, no, yes, no, yes, no, no, yes, yes, yes, yes, yes, existence_error(exception_type, other),
     existence_error(exception_type, f(x))]).
law(( member(B, [my_ball(1), error(type_error(a, b), _), closed, error(evaluation_error(x), _),
     my_file]), exception(K, B) ), K, [mine, mine, file_error]).
law(( exception(_, no_such_ball) -> R = yes ; R = no ), R, [no]).

/* A ball that is not there yet. */
law(( exception(mine, B), frozen(B, G), ( B = foo -> R = yes ; B = my_ball(1) -> R = mine ; R = no ),
     copy_term(B-G, C) ), R-C,
    [mine-(my_ball(1)-freeze(my_ball(1), exceptions:is_exception(user:mine, my_ball(1))))]).
law(( exception(mine, B), member(B,
     [foo, my_ball(1), my_ball(_), error(type_error(a, b), c), bar]) ), B,
    [my_ball(1), my_ball(_), error(type_error(a, b), c)]).
law(( exception(no_such_kind, B), catch(B = x, error(E, _), true) ), E,
    [existence_error(exception_type, no_such_kind)]).

/* The directive is one of a file, and its kinds are those of the module. */
law(( catch(exception_type(a, b), error(E, _), true) ), E,
    [context_error(nodirective, exception_type(a, b))]).
law(( assertz(ek1:own), member(M, [user, ek1, lists]),
     ( catch(exception(M:mine, my_ball(1)), error(E, _), true) -> true ; E = no ),
     ( exception(M:shop, closed) -> R = yes ; R = no ) ), M-E-R,
    [user-_-yes, ek1-_-yes, lists-existence_error(exception_type, mine)-yes]).
law(( ek2_text(T), open_string(T, S), load_files(ek2, [stream(S)]), member(K-B, [ours-b(1), ours-c,
     mine-my_ball(1), mine-error(type_error(a, b), _), mine-error(foo, _), pair-p(1, 1), shop-closed]),
     ek2:f(K, B, R) ), K-R,
    [ours-is(_), ours-no, mine-no, mine-is(_), mine-no, pair-is(existence_error(exception_type, pair)),
     shop-is(_)]).

/* The condition of an attributed catcher sees the bindings at the
 * throw. Recovery sees the bindings from the start of the protected
 * call. A rejected handler must not see the ball again. */
law(( freeze(C, X=2), catch(catch((X=3,throw(a)), C, fail), B, true),
      var(C), var(X) ), B, [a]).
law(( freeze(C,throw(secondary)), catch(catch(atom_concat(_,_,_), C, fail), error(E,_), true) ),
    E, [instantiation_error]).
law(( freeze(C,throw(error(new,b))), catch(catch(throw(error(old,a)), C, fail), B, true) ),
    B, [error(new,b)]).
law(( freeze(C,(garbage_collect,throw(error(secondary,x)))),
      catch(catch(throw(error(resource_error(stack),ctx)), C, fail), B, true) ),
    B, [error(resource_error(stack),ctx)]).
law(( freeze(C,throw(time_limit_exceeded)), catch(catch(throw(ordinary), C, fail), B, true) ),
    B, [time_limit_exceeded]).
law(( freeze(C,true), catch(catch(throw(error(first,x)), C, throw(recovery)), B, true) ),
    B, [recovery]).
law(( freeze(C,(write(test),throw(other))),
      with_output_to(string(Log),
                     catch(catch(call_cleanup(throw(error(e,x)),write(clean)),C,fail), B, true)) ),
    B-Log, [error(e,x)-"testclean"]).
law(( freeze(C,(write(w),Y=bound)),
      with_output_to(string(Log),
                     (catch(throw(a),C,(write(r),garbage_collect,write(Y))),write(done))) ),
    Log-Y, ["wrwbounddone"-bound]).
law(( freeze(C,write(w)),
      with_output_to(string(Log),catch(throw(a),C,(fail ; write(s)))) ),
    Log, ["wsw"]).
law(( freeze(C,write(w)),
      with_output_to(string(Log),catch(throw(a),C,once(write(s)))) ),
    Log, ["wws"]).
% When a condition throws, matching can still continue through an
% ordinary catcher without re-entering another condition.
law(( freeze(X,throw(b)), freeze(Y,throw(error(secondary,x))),
      catch(catch(catch(throw(a),X,true),Y,true), B, true), var(X), var(Y) ),
    B, [b]).
law(( freeze(X,fail), freeze(Y,true),
      catch(catch(throw(a),X,fail),Y,true), var(X) ), Y, [a]).

:- initialization(( check_laws(exception_kinds), halt )).
