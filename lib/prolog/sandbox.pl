/* Check the call graph in a trusted, fixed program. Inspection never calls
 * the submitted goal. A program that changes definitions must check again.
 * The host remains responsible for process isolation. */
:- module(sandbox,[safe_goal/1,safe_call/1]).
:- meta_predicate safe_goal(:),safe_call(0).
:- use_module(library(error),[instantiation_error/1]).
:- use_module(library(system/sandbox),[]).
:- use_module(library(prolog_format),[format_types/2]).
:- autoload(library(lists),[member/2,memberchk/2]).
:- autoload(library(occurs),[sub_term/2]).
:- multifile safe_primitive/1,safe_meta/2.

safe_goal(Qualified) :-
    copy_term_nat(Qualified,Copy),
    ( acyclic_term(Copy) -> true ; refused(Copy,[]) ),
    strip_module(Copy,Home,Goal),
    check(Home,Goal,[]).

safe_call(Qualified) :-
    ( term_attvars(Qualified,[]) -> true ; refused(Qualified,[]) ),
    safe_goal(Qualified),
    call(Qualified).

refused(Goal,Path) :- throw(error(permission_error(call,sandboxed,Goal),sandbox(Goal,Path))).
unknown(Goal,Path) :- throw(error(instantiation_error,sandbox(Goal,Path))).
missing(Goal,Path) :- throw(error(existence_error(procedure,Goal),sandbox(Goal,Path))).

% Resolve a qualified call only through the public interface of another
% module. Local calls in an inspected clause use the defining module.
check(M,Goal,Path) :-
    ( var(Goal) -> unknown(Goal,Path)
    ; Goal=Other:Inner ->
        ( var(Other) -> unknown(Goal,Path)
        ; \+ atom(Other) -> refused(Goal,Path)
        ; var(Inner) -> unknown(Inner,Path)
        ; ( M==Other ; predicate_property(Other:Inner,exported) ;
            predicate_property(Other:Inner,public) ) -> check(Other,Inner,Path)
        ; refused(Goal,Path) )
    ; callable(Goal) ->
        ( predicate_property(M:Goal,imported_from(Owner)) -> true
        ; predicate_property(M:Goal,defined) -> Owner=M
        ; missing(M:Goal,Path) ),
        allowed(Owner,Goal,M,Path)
    ; refused(M:Goal,Path) ).

allowed(Owner,Goal,M,Path) :-
    Qualified=Owner:Goal,
    ( predicate_property(Qualified,wrapped(_)) -> refused(Qualified,Path)
    ; primitive(Owner,Goal) -> true
    ; safe_primitive(Qualified) -> true
    ; children(Owner,Goal,Calls) -> each(Calls,M,[Qualified|Path])
    ; safe_meta(Qualified,Calls) -> each(Calls,M,[Qualified|Path])
    ; Owner == system -> refused(Qualified,Path)
    ; predicate_property(Qualified,foreign) -> refused(Qualified,Path)
    ; predicate_property(Qualified,dynamic) -> refused(Qualified,Path)
    ; predicate_property(Qualified,interpreted) -> clauses(Owner,Goal,Path)
    ; refused(Qualified,Path) ).

each(Calls,M,Path) :-
    ( is_list(Calls) -> forall(member(G,Calls),check(M,G,Path))
    ; unknown(Calls,Path) ).

% An ancestor covers its instances. Nested closures may shrink, so keep
% inspecting their concrete arguments. Otherwise check the more general
% predicate to bound expansion even when calls build successively larger terms.
clauses(M,Goal,Path) :-
    functor(Goal,Name,Arity),
    ( member(Owner:Earlier,Path),Owner==M,functor(Earlier,Name,Arity) ->
        ( subsumes_term(Earlier,Goal) -> true
        ; sub_term(Part,Earlier),Part =@= Goal -> bodies(M,Goal,Path)
        ; functor(Head,Name,Arity),bodies(M,Head,Path) )
    ; bodies(M,Goal,Path) ).

bodies(M,Head,Path) :-
    copy_term_nat(Head,Pattern),
    forall(clause(M:Head,Body),check(M,Body,[M:Pattern|Path])).

primitive(system,Goal) :-
    functor(Goal,Name,Arity),
    memberchk(Name/Arity,
        [true/0,fail/0,false/0,!/0,(=)/2,(\=)/2,(==)/2,(\==)/2,(=@=)/2,(\=@=)/2,
         (@<)/2,(@=<)/2,(@>)/2,(@>=)/2,(<)/2,(>)/2,(=<)/2,(>=)/2,(=:=)/2,(=\=)/2,
         (is)/2,compare/3,between/3,succ/2,plus/3,unify_with_occurs_check/2,
         var/1,nonvar/1,ground/1,atom/1,string/1,number/1,integer/1,float/1,
         atomic/1,compound/1,callable/1,is_dict/1,is_dict/2,is_list/1,acyclic_term/1,
         compound_name_arity/3,compound_name_arguments/3,functor/3,arg/3,(=..)/2,
         copy_term/2,copy_term_nat/2,term_variables/2,term_variables/3,
         length/2,sort/2,msort/2,keysort/2,memberchk/2,get_dict/3,put_dict/3,put_dict/4,
         atom_codes/2,atom_chars/2,atom_length/2,atom_concat/3,atom_string/2,
         string_codes/2,string_chars/2,string_length/2,string_concat/3,
         sub_atom/5,sub_string/5,number_codes/2,number_chars/2,number_string/2,
         char_code/2,code_type/2,char_type/2,throw/1]).
primitive(lists,G) :-
    functor(G,N,A),memberchk(N/A,[member/2,memberchk/2,append/2,append/3,
        reverse/2,select/3,nth0/3,nth1/3,last/2,numlist/3,permutation/2]).
primitive(strings,G) :-
    functor(G,N,A),memberchk(N/A,[dedent_lines/3,indent_lines/3,string_lines/2]).

children(system,(A,B),[A,B]).
children(system,(A;B),[A,B]).
children(system,(A->B),[A,B]).
children(system,(A*->B),[A,B]).
children(system,\+A,[A]).
children(system,catch(G,_,Handler),[G,Handler]).
children(system,setup_call_cleanup(S,G,C),[S,G,C]).
children(system,call_cleanup(G,C),[G,C]).
children(system,findall(_,G,_),[G]).
children(system,bagof(_,G,_),[G]).
children(system,setof(_,G,_),[G]).
children(system,format(F,Args),Calls) :-
    ( ground(F) -> true ; instantiation_error(F) ),
    catch(format_types(F,Types),_,fail),
    format_calls(Types,Args,Calls).
children(system,write_term(_,Options),Calls) :- writing(Options,Calls).
children(system,term_string(_,_),[]).
children(when,when(Condition,G),[G]) :-
    ( nonvar(Condition) -> true ; instantiation_error(Condition) ).
children(solution_sequences,limit(_,Goal),[Goal]).
children(solution_sequences,offset(_,Goal),[Goal]).
children(solution_sequences,distinct(Goal),[Goal]).
children(solution_sequences,distinct(_,Goal),[Goal]).
children(solution_sequences,order_by(_,Goal),[Goal]).
children(apply,Goal,[Call]) :-
    functor(Goal,Name,A),
    ( Name==maplist -> Count is A-1
    ; Name==foldl -> Count is A-1
    ; Name==scanl -> Count is A-1
    ; memberchk(Name,[include,exclude,partition]) -> Count=1 ),
    arg(1,Goal,Closure),length(Args,Count),
    system_sandbox:extended(Closure,Args,Call).

format_calls([],_,[]).
format_calls([Type|Types],Args,Calls) :-
    ( var(Args) -> A=_,Rest=_
    ; Args=[A|Rest] -> true
    ; A=Args,Rest=[] ),
    ( Type==callable -> Calls=[A|More]
    ; Type==list -> writing(A,Before),append(Before,More,Calls)
    ; Calls=More ),
    format_calls(Types,Rest,More).

writing(Options,Calls) :-
    ( is_list(Options) -> writing_list(Options,Calls) ; instantiation_error(Options) ).
writing_list([],[]).
writing_list([O|Os],Calls) :-
    ( var(O) -> instantiation_error(O)
    ; O=portray_goal(Goal) -> Calls=[call(Goal,_,_)|Rest]
    ; O=portray(V) -> V==false,Calls=Rest
    ; ground(O),Calls=Rest ),
    writing_list(Os,Rest).
