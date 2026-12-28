/* Statistics and read-only views of completed variants and their sources. */
:- module(prolog_table_utils,
          [table_statistics/0, table_statistics/1, table_statistics/2, table_statistics/3,
           table_statistics_by_predicate/0, table_statistics_by_predicate/1,
           tstat/2, tstat/3, tdump/0, tdump/1, tdump/2,
           tidg/0, tidg/1, summarize_idg/0, summarize_idg/1]).
:- meta_predicate table_statistics(:),table_statistics(:,?,-),tstat(:,?,?),
                  tdump(:),tdump(:,+),tidg(:),summarize_idg(:).
:- autoload(library(lists),[member/2,memberchk/2,sum_list/2]).
:- autoload(library(option),[option/3]).
:- autoload(library(pairs),[group_pairs_by_key/2]).
:- autoload(library(error),[domain_error/2,must_be/2]).
:- autoload(library(solution_sequences),[findnsols/4]).
:- use_module(library(system/tables),[]).

% Matching a filter against a stored variant must not instantiate that
% variant. In particular its number of arguments can differ from the
% number of variables in the filter.
pattern(Spec,M:G) :-
    strip_module(Spec,Context,Head),
    ( nonvar(Head),Head=Scope:Goal,var(Scope) -> M=Scope,G=Goal
    ; callable(Head),predicate_property(Context:Head,imported_from(Home)) -> M=Home,G=Head
    ; M=Context,G=Head ).

tables(M:G,Rows) :-
    ( callable(G) -> functor(G,F,A) ; true ),
    '$tables'(F,A,All),
    findall(row(Place,Goal,Counts),
            ( member(Place-Goal,All),unifiable(M:G,Goal,_),
              '$table_counts'(Place,Counts) ),Rows).
sources(M:G,Sources) :-
    ( callable(G) -> functor(G,F,A) ; true ),
    '$dependency_nodes'(F,A,All),
    findall(Goal-Bytes,(member(Goal-Bytes,All),unifiable(M:G,Goal,_)),Sources).

table_statistics :- show_statistics(_:_).
table_statistics(Spec) :- pattern(Spec,Goal),show_statistics(Goal).
show_statistics(Goal) :-
    tables(Goal,Rows),sources(Goal,Sources),
    forall(statistic(Rows,Sources,Key,Value),line(Key,Value)).
table_statistics(Key,Value) :- statistics_for(_:_,Key,Value).
table_statistics(Spec,Key,Value) :- pattern(Spec,Goal),statistics_for(Goal,Key,Value).

statistics_for(Goal,Key,Value) :-
    tables(Goal,Rows),sources(Goal,Sources),
    ( var(Key) -> statistic(Rows,Sources,Key,Value)
    ; statistic(Rows,Sources,Key,Actual) -> Value=Actual
    ; variant_key(Key) -> fail
    ; domain_error(tstat_key,Key) ).

statistic(Rows,Sources,tables,Count) :-
    ( Rows=[] -> Sources=[] ; true ), length(Rows,Count).
statistic(_,[H|T],dependency_nodes,N) :- length([H|T],N).
statistic(_,Sources,dependency_space,Total) :-
    Sources=[_|_],findall(N,member(_-N,Sources),Bytes),sum_list(Bytes,Total).
statistic(Rows,_,Key,Value) :-
    Rows=[_|_], metric(Key,Mode),
    findall(N,(member(row(_,_,C),Rows),value(Key,C,N)),Values),
    Values=[_|_],sum_list(Values,S),
    ( Mode==mean -> length(Values,Length),Value is S/Length ; Value=S ).

metric(answers,sum).
metric(duplicate_ratio,mean).
metric(space_ratio,mean).
metric(complete_call,sum).
metric(invalidated,sum).
metric(reevaluated,sum).
metric(space,sum).
metric(compiled_space,sum).
metric(wait,sum).
metric(deadlock,sum).
variant_key(variables).
variant_key(Key) :- metric(Key,_).

value(answers,counts(N,_,_,_,_,_),N).
value(duplicate_ratio,counts(N,_,_,D,_,_),Ratio) :- N>0, Ratio is D/N.
value(space_ratio,counts(N,Slots,_,_,_,_),Ratio) :- N>0, Ratio is N/Slots.
value(complete_call,counts(_,_,_,_,Calls,_),Calls).
value(invalidated,counts(_,_,_,_,_,updates(I,_)),I).
value(reevaluated,counts(_,_,_,_,_,updates(_,R)),R).
value(space,counts(_,_,Bytes,_,_,_),Bytes).
% Completed tables are read from their own arrays. No separate compiled
% answer code, inter-thread wait queue or lock cycle is allocated.
value(compiled_space,_,0).
value(wait,_,0).
value(deadlock,_,0).

line(Name,N) :- format('  ~p ~`.t~54| ~w~n',[Name,N]).
ranked(Pairs,N) :-
    must_be(integer,N),
    findall(Rank-(Name-Score),
            ( member(Name-Score,Pairs), (N<0 -> Rank=Score ; Rank is -Score) ),Scored),
    keysort(Scored,Sorted),Count is abs(N),show_ranked(Sorted,Count).
show_ranked([], _).
show_ranked([_-(Name-Score)|Rest],N) :-
    ( N=<0 -> true ; line(Name,Score),M is N-1,show_ranked(Rest,M) ).

tstat(Key,N) :- top(_:_,Key,N).
tstat(Spec,Key,N) :- pattern(Spec,Goal),top(Goal,Key,N).
top(Goal,Key,N) :-
    ( variant_key(Key) -> true ; domain_error(tstat_key,Key) ),
    tables(Goal,Rows),
    findall(Call-Value,
            ( member(row(_,Call,C),Rows),
              ( Key==variables -> term_variables(Call,Vars),length(Vars,Value)
              ; value(Key,C,Value) ) ),Pairs),
    format('~w per variant~n',[Key]),ranked(Pairs,N).

indicator(M:Head,M:Name/Arity) :- functor(Head,Name,Arity).
by_predicate(Rows,Groups) :-
    findall(PI-Row,
            ( member(Row,Rows),Row=row(_,Goal,_),indicator(Goal,PI) ),Pairs),
    keysort(Pairs,Ordered),group_pairs_by_key(Ordered,Groups).

table_statistics_by_predicate :- table_statistics_by_predicate([]).
table_statistics_by_predicate(Options) :-
    option(module(M),Options,_),option(order_by(Key),Options,tables),
    ( Key==tables -> true ; metric(Key,_) -> true ; domain_error(tstat_key,Key) ),
    tables(M:_,Rows),by_predicate(Rows,Groups),length(Groups,All),option(top(N),Options,All),
    findall(PI-Score,(member(PI-Group,Groups),statistic(Group,[],Key,Score)),Pairs),
    format('~w per predicate~n',[Key]),ranked(Pairs,N).

tdump :- dump(_:_,[]).
tdump(Spec) :- tdump(Spec,[]).
tdump(Spec,Options) :- pattern(Spec,Goal),dump(Goal,Options).
dump(Goal,Options) :-
    option(scope(Scope),Options,both),must_be(oneof([both,local,global]),Scope),
    option(limit(Max),Options,all), ( Max==all -> true ; must_be(nonneg,Max) ),
    option(reset(Reset),Options,false),must_be(boolean,Reset),
    tables(Goal,Rows),
    forall((member(row(Id,Call,_),Rows),scope(Call,Where),(Scope==both;Scope==Where)),
           dump_table(Id,Call,Where,Max)).
scope(Call,Where) :- ( predicate_property(Call,tabled(shared)) -> Where=global ; Where=local ).
dump_table(Id,Call,Scope,Max) :-
    '$table_details'(Id,M,_,Status,Count,_),
    copy_term_nat(Call,Variant),numbervars(Variant,0,_),
    write('Trie for variant     '),term_text(Variant,1200),
    format(' (~w, ~w, ~d answers)~n',[Scope,Status,Count]),
    ( Max==all -> Limit=Count ; Limit is min(Max,Count) ),
    ( Limit=:=0 -> true
    ; once(findnsols(Limit,Head-Body,'$answer_condition'(Id,Head,M,Body,_),Answers)),
      forall(member(H-B,Answers),dump_answer(H,B)) ).

% Give one name to each variable shared by the head, its well-founded
% condition and the goals which describe its remaining restrictions.
dump_answer(Head,Body) :-
    copy_term(Head-Body,H-B,Goals),numbervars(row(H,B,Goals),0,_),
    write('  '),term_text(H,999),
    ( B==true -> true
    ; write(' :- '),( Goals=[] -> Priority=1199 ; Priority=999 ),term_text(B,Priority) ),
    forall(member(G,Goals),(write(', '),term_text(G,999))),nl.
term_text(T,P) :- write_term(T,[quoted(true),numbervars(true),priority(P)]).

tidg :- graph(_:_).
tidg(Spec) :- pattern(Spec,Goal),graph(Goal).
graph(Goal) :-
    tables(_:_ ,Rows),
    forall(( member(row(Id,Reader,_),Rows),'$table_inputs'(Id,direct,Edges),member(Source,Edges),
             ( unifiable(Goal,Reader,_) -> true ; unifiable(Goal,Source,_) ) ),
           format('~q --> ~q~n',[Source,Reader])).

summarize_idg :- summarize_idg(20).
summarize_idg(Spec) :-
    strip_module(Spec,_,N),must_be(integer,N),
    tables(_:_,Rows),sources(_:_,Sources),
    findall(Row,(member(Row,Rows),Row=row(_,_,counts(_,_,_,_,_,updates(_,_)))),Interior),
    findall(row(_,Goal,_),member(Goal-_,Sources),Leaves),
    writeln('Tabled subgoals'),group_sizes(Interior,N),
    writeln('Dynamic sources'),group_sizes(Leaves,N).
group_sizes(Rows,N) :-
    by_predicate(Rows,Groups),findall(PI-Size,(member(PI-Group,Groups),length(Group,Size)),Sizes),
    ranked(Sizes,N).
