:- module(clpfd, [ '#='/2, '#\\='/2, '#<'/2, '#>'/2, '#=<'/2, '#>='/2,
                   op(700, xfx, ['#=', '#\\=', '#<', '#>', '#=<', '#>=', in, ins, in_set]),
                   op(450, xfx, ..), (in)/2, (ins)/2, (in_set)/2, fd_var/1, fd_set/2,
                   fd_dom/2, fd_inf/2, fd_sup/2, fd_size/2, indomain/1, label/1, labeling/2,
                   all_distinct/1, all_different/1 ]).
:- reexport(library(fdset)).
:- autoload(library(error), [must_be/2, instantiation_error/1, domain_error/2]).

A #= B  :- '$clpfd'(A #= B).
A #\= B :- '$clpfd'(A #\= B).
A #< B  :- '$clpfd'(A #< B).
A #> B  :- '$clpfd'(A #> B).
A #=< B :- '$clpfd'(A #=< B).
A #>= B :- '$clpfd'(A #>= B).

% Calls in expanded clauses use these names directly.
clpfd_equal(A,B) :- A #= B.
clpfd_geq(A,B) :- A #>= B.
clpfd_neq(A,B) :- A #\= B.

% Domains live with the variable. Unification and retry use the same
% attribute service as other delayed relations.
X in Range :- range_to_fdset(Range, Set), restrict(X, Set).
X in_set Set :- is_fdset(Set), restrict(X, Set).
Xs ins Range :-
    must_be(list, Xs), range_to_fdset(Range, Set), restrict_all(Xs, Set).
restrict_all([], _).
restrict_all([X|Xs], Set) :- restrict(X, Set), restrict_all(Xs, Set).

restrict(X, Set) :-
    (   nonvar(X) -> must_be(integer, X), fdset_member(X, Set)
    ;   get_attr(X, clpfd, Old)
    ->  fdset_intersection(Old, Set, New),
        ( fdset_eq(Old, New) -> true ; install(X, New) )
    ;   install(X, Set)
    ).
install(X, Set) :-
    \+ empty_fdset(Set),
    (   fdset_singleton(Set, Value) -> X = Value
    ;   put_attr(X, clpfd, Set), '$notify'(X, clpfd)
    ).
attr_unify_hook(Set, X) :- restrict(X, Set).
attribute_goals(X) -->
    {fd_dom(X, Domain)},
    ( {Domain == inf..sup, '$waiting'(X, Goals), integer_goal(Goals, X)}
    -> []
    ;  [clpfd:(X in Domain)] ).
integer_goal([Goal|Goals], X) :-
    (   ( Goal = clpfd:all_distinct(Xs) ; Goal = clpfd:all_different(Xs) ),
        contains_variable(Xs, X)
    ->  true
    ;   integer_goal(Goals, X)
    ).
contains_variable([Y|Ys], X) :- ( X == Y -> true ; contains_variable(Ys, X) ).

fd_var(X) :- var(X), get_attr(X, clpfd, _).
fd_set(X, Set) :-
    (   var(X)
    ->  ( get_attr(X, clpfd, Known) -> Set = Known ; fdset_interval(Set, inf, sup) )
    ;   must_be(integer, X), fdset_singleton(Set, X)
    ).
fd_dom(X, Domain) :-
    ( integer(X) -> Domain = X..X ; fd_set(X, Set), fdset_to_range(Set, Domain) ).
fd_inf(X, Lower) :- fd_set(X, Set), fdset_min(Set, Lower).
fd_sup(X, Upper) :- fd_set(X, Set), fdset_max(Set, Upper).
fd_size(X, Size) :- fd_set(X, Set), fdset_size(Set, Size).

% Distinct representatives. Both strengths remove assigned values.
% For n remaining places, a domain of size >= n can occur in neither a
% shortage nor a tight set blocking a different place. Only short rows
% need enumeration. The shared matching service also returns the values
% occupied in every matching of those rows.
all_distinct(Xs) :- must_be(list, Xs), distinct(Xs, all_distinct(Xs)).
all_different(Xs) :- must_be(list, Xs), distinct(Xs, all_different(Xs)).
distinct(Xs, Goal) :-
    places(Xs, Open, Fixed),
    sort(Fixed, Unique), length(Unique, Count), length(Fixed, Count),
    (   Open == [] -> true
    ;   list_to_fdset(Unique, Taken),
        ( Goal = all_distinct(_) -> length(Open, N) ; N = 0 ),
        partition_domains(Open, N, Taken, Short, Menus, Wide),
        '$distinct_domains'(Menus, Supports, Held),
        list_to_fdset(Held, Reserved),
        narrow_short(Short, Supports, Changed),
        narrow_wide(Wide, Reserved, Changed),
        ( Changed == yes -> distinct(Xs, Goal) ; '$suspend'(clpfd:Goal, Open) )
    ).
places([], [], []).
places([X|Xs], Open, Fixed) :-
    (   var(X)
    ->  ( fd_var(X) -> true ; X in inf..sup ),
        Open = [X|Rest], Fixed = More
    ;   must_be(integer, X), Fixed = [X|More], Open = Rest
    ),
    places(Xs, Rest, More).
partition_domains([], _, _, [], [], []).
partition_domains([X|Xs], N, Taken, Short, Menus, Wide) :-
    fd_set(X, Before), fdset_subtract(Before, Taken, Left),
    \+ empty_fdset(Left), fdset_size(Left, Size),
    (   integer(Size), Size < N
    ->  fdset_to_list(Left, Values), Short = [X|Rest], Menus = [Values|More], Wide = Others
    ;   Short = Rest, Menus = More, Wide = [row(X, Left, Size)|Others]
    ),
    partition_domains(Xs, N, Taken, Rest, More, Others).
narrow_short([], [], _).
narrow_short([X|Xs], [Values|Vs], Changed) :-
    list_to_fdset(Values, Set), narrow(X, Set, Changed), narrow_short(Xs, Vs, Changed).
narrow_wide([], _, _).
narrow_wide([row(X, Left, Size)|Rows], Reserved, Changed) :-
    % Like SWI, wait for a finite domain before applying Hall exclusions.
    ( Size == sup -> Set = Left ; fdset_subtract(Left, Reserved, Set) ),
    narrow(X, Set, Changed), narrow_wide(Rows, Reserved, Changed).
narrow(X, Set, Changed) :-
    fd_set(X, Current), fdset_intersection(Current, Set, Next),
    ( fdset_eq(Current, Next) -> true ; Changed = yes, install(X, Next) ).

% A unary bound returned by the shared arithmetic decision.
bound(X #> N) :- lower_bound(X, N, 1).
bound(X #>= N) :- lower_bound(X, N, 0).
bound(X #< N) :- upper_bound(X, N, 1).
bound(X #=< N) :- upper_bound(X, N, 0).
bound(X #\= N) :-
    ( integer(N) -> Value = N, V = X ; Value = X, V = N ),
    fdset_singleton(One, Value), fdset_complement(One, Set), restrict(V, Set).
bound(X #= Y) :- X = Y, X in inf..sup.
lower_bound(X, N, Delta) :-
    ( integer(N) -> L is N+Delta, X in L..sup ; H is X-Delta, N in inf..H ).
upper_bound(X, N, Delta) :-
    ( integer(N) -> H is N-Delta, X in inf..H ; L is X+Delta, N in L..sup ).

finite_set(X, Set) :-
    fd_set(X, Set), fdset_size(Set, Size),
    ( integer(Size) -> true ; instantiation_error(X) ).
indomain(X) :- finite_set(X, Set), fdset_member(X, Set).
label(Xs) :- labeling([], Xs).
labeling(Options, Xs) :-
    must_be(list, Options), must_be(list, Xs),
    choices(Options, Options, _, Order, How), finite_all(Xs),
    ( var(Order) -> Order = up ; true ), ( var(How) -> How = step ; true ),
    assign(Xs, Order, How).
choices([], _, _, _, _).
choices([Opt|Rest], All, Select, Order, How) :-
    (   var(Opt) -> instantiation_error(Opt)
    ;   Opt == leftmost -> Field = Select
    ;   ( Opt == up ; Opt == down ) -> Field = Order
    ;   ( Opt == step ; Opt == enum ; Opt == bisect ) -> Field = How
    ;   domain_error(labeling_option, Opt)
    ),
    ( var(Field) -> Field = Opt ; domain_error(consistent_labeling_options, All) ),
    choices(Rest, All, Select, Order, How).
finite_all([]).
finite_all([X|Xs]) :- finite_set(X, _), finite_all(Xs).
assign([], _, _).
assign([X|Xs], Order, How) :-
    ( integer(X) -> true ; choose(X, Order, How) ), assign(Xs, Order, How).
choose(X, up, enum) :- indomain(X).
choose(X, down, enum) :- fd_set(X, Set), fdset:descending(Set, X).
choose(X, Order, step) :-
    ( Order == up -> fd_inf(X, Value) ; fd_sup(X, Value) ),
    ( X = Value ; X #\= Value, ( integer(X) -> true ; choose(X, Order, step) ) ).
choose(X, Order, bisect) :-
    fd_inf(X, Low), fd_sup(X, High), Mid is (Low+High) div 2,
    ( Order == up -> (X #=< Mid ; X #> Mid) ; (X #> Mid ; X #=< Mid) ),
    ( integer(X) -> true ; choose(X, Order, bisect) ).
