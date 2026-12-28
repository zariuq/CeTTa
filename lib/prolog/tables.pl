/* XSB-style inspection of completed calls. The table owns the answers.
 * These operations read its stored rows and never call the producer. */
:- module(tables, [get_call/3, get_calls/3, get_returns/2, get_returns/3,
                   get_returns_for_call/2, get_returns_and_dls/3, get_returns_and_tvs/3,
                   get_residual/2, tfindall/3, 't not'/1, abolish_table_call/1,
                   abolish_table_call/2, abolish_table_subgoals/2, abolish_table_pred/1,
                   abolish_all_tables/0, abolish_module_tables/1]).
:- meta_predicate get_call(:,-,-), get_calls(:,-,-), get_returns_for_call(:,:),
                  get_returns_and_dls(+,-,:), get_residual(:,-), tfindall(+,0,-), 't not'(0),
                  abolish_table_call(:), abolish_table_call(:,+), abolish_table_subgoals(:,+),
                  abolish_table_pred(:).
:- autoload(library(lists), [member/2,memberchk/2,append/3]).
:- autoload(library(error), [must_be/2,type_error/2,domain_error/2]).
:- autoload(library(system/tables), [abolish_module_tables/1, current_table/2,
                                     abolish_table_subgoals/1]).

question(Spec,Home,Head) :-
    strip_module(Spec,Context,Head),
    ( callable(Head) -> true ; type_error(callable,Context:Head) ),
    ( predicate_property(Context:Head,imported_from(M)) -> Home=M ; Home=Context ).

get_call(Spec,Trie,Template) :-
    question(Spec,M,Head), current_table(M:Head,Trie),
    system_tables:table_info(Trie,_,_,_,_,Column),
    system_tables:shape(Head,Column,_,_,Template).

% In get_calls/3 the input is a filter, not necessarily a variant.
% Construct the template with the original sharing before filtering.
get_calls(Spec,Trie,Template) :-
    question(Spec,M,Head), functor(Head,Name,Arity),
    '$tables'(Name,Arity,Tables), member(Place-(M:Stored),Tables),
    Trie = '$table'(Place),
    system_tables:table_info(Trie,_,_,_,_,Column),
    system_tables:shape(Stored,Column,_,_,Template), Head=Stored.

get_returns(Trie,Template) :-
    system_tables:answer(Trie,user,_,_,_,Template,_,_).
get_returns(Trie,Key,Node) :-
    system_tables:answer(Trie,user,_,_,Key,_,_,Row),
    Trie = '$table'(Place), system_tables:node(Place,Row,Node).
get_returns_for_call(Spec,Answer) :-
    get_call(Spec,Trie,_), strip_module(Answer,_,Plain),
    system_tables:answer(Trie,user,_,Plain,_,_,_,_).
get_returns_and_tvs(Trie,Template,Truth) :-
    system_tables:answer(Trie,user,_,_,_,Template,Body,_),
    ( Body == true -> Truth=t ; Truth=u ).
get_returns_and_dls(Trie,Key,Delays) :-
    strip_module(Delays,M,Lists),
    system_tables:answer(Trie,M,_,_,Key,_,Body,_),
    ( Body == true -> Lists=[] ; alternatives(Body,[[]],Lists) ).
get_residual(Spec,List) :-
    strip_module(Spec,M,_), get_calls(Spec,Trie,Template),
    system_tables:answer(Trie,M,_,_,_,Template,Body,_),
    conjunction(Body,List,[]).

% A disjunction has alternatives. A conjunction needs a proof from
% both sides in the same scope, in left-to-right order.
conjunction((A;B),L,T) :- !, (conjunction(A,L,T) ; conjunction(B,L,T)).
conjunction((A,B),L,T) :- !, conjunction(A,L,R), conjunction(B,R,T).
conjunction(true,T,T) :- !.
conjunction(Literal,[Literal|T],T).

% Construct all alternatives with the variables of the answer.
% Collecting them as separate proofs would rename a shared variable.
alternatives((A;B),Ends,Lists) :- !,
    alternatives(A,Ends,Left), alternatives(B,Ends,Right), append(Left,Right,Lists).
alternatives((A,B),Ends,Lists) :- !,
    alternatives(B,Ends,Middle), alternatives(A,Middle,Lists).
alternatives(true,Ends,Ends) :- !.
alternatives(Literal,Ends,Lists) :- prepend(Ends,Literal,Lists).
prepend([],_,[]).
prepend([End|Ends],Literal,[[Literal|End]|Lists]) :- prepend(Ends,Literal,Lists).

't not'(Goal) :- tnot(Goal).
tfindall(Template,Goal,List) :- findall(Template,Goal,List).

abolish_table_call(Call) :- abolish_table_subgoals(Call).
abolish_table_call(Call,Options) :- abolish_table_subgoals(Call,Options).
abolish_table_subgoals(Call,Options) :-
    must_be(list,Options),
    ( Options=[] -> true
    ; Options=[Mode], memberchk(Mode,[abolish_tables_transitively,abolish_tables_singly]) -> true
    ; domain_error([abolish_tables_transitively,abolish_tables_singly],Options) ),
    abolish_table_subgoals(Call).
abolish_table_pred(Spec) :-
    strip_module(Spec,M,Head),
    ( nonvar(Head),Head=Name/Arity -> true ; functor(Head,Name,Arity) ),
    functor(General,Name,Arity), abolish_table_subgoals(M:General).
