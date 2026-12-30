/* XSB source conventions supported by the native SWI profile. */
:- module(xsb, [fail_if/1, sk_not/1, gc_tables/1, thread_shared/1,
                cputime/1, walltime/1, xsb_set_prolog_flag/2, compiler_options/1,
                set_global_compiler_options/1, xsb_import/2,
                add_lib_dir/1, add_lib_dir/2, load_dyn/1, load_dyn/2, load_dync/1, load_dync/2,
                fmt_write/2, fmt_write/3, path_sysop/2, path_sysop/3, timed_call/2,
                debug_ctl/2, abort/1, compile/2,
                op(1050, fy, import), op(1040, xfx, from), op(1050, fx, export), op(1045, xfx, as),
                op(1100, fx, mode), op(1100, fy, index), op(1100, fy, ti), op(1100, fx, thread_shared),
                op(900, fy, tnot), op(900, fy, not)]).
:- autoload(library(lists), [member/2,memberchk/2]).
:- autoload(library(error), [must_be/2,domain_error/2,instantiation_error/1,existence_error/2]).
:- autoload(library(filesex), [directory_file_path/3]).
:- meta_predicate fail_if(0), sk_not(0), thread_shared(:), xsb_import(:,+),
                  load_dyn(:), load_dyn(:,+), load_dync(:), load_dync(:,+), timed_call(0,:), compile(:,+).

/* The texts of XSB have the extension P. One that exports something is a module with the name of the
 * file. A header beside it, with the extension H, belongs to the text. Declarations of modes and
 * indexes say nothing new here. */
:- multifile user:prolog_file_type/2, system:term_expansion/2, system:goal_expansion/2.
:- dynamic user:prolog_file_type/2, system:term_expansion/2, system:goal_expansion/2.
:- ( user:prolog_file_type('P', prolog) -> true ; assertz(user:prolog_file_type('P', prolog)) ).

system:term_expansion(begin_of_file, [begin_of_file|Sentences]) :-
    prolog_load_context(source, Path), file_name_extension(Base, 'P', Path),
    file_name_extension(Base, 'H', Header),
    ( exists_file(Header) -> Rest = [(:- include(Header))] ; Rest = [] ),
    (   ( xsb:exports_something(Path) ; Rest \== [], xsb:exports_something(Header) )
    ->  file_base_name(Base, Module), Sentences = [(:- module(Module, [])), (:- expects_dialect(xsb))|Rest]
    ;   Sentences = [(:- expects_dialect(xsb))|Rest]
    ).
system:term_expansion((:- Declaration), Sentences) :-
    prolog_load_context(dialect, xsb), xsb:declared(Declaration, Sentences).
system:goal_expansion(set_prolog_flag(Name, Value), xsb_set_prolog_flag(Name, Value)) :-
    prolog_load_context(dialect, xsb).

exports_something(Path) :-
    setup_call_cleanup(open(Path, read, Stream), exporting(Stream), close(Stream)).
exporting(Stream) :-
    repeat,
    catch(read_term(Stream, Term, [module(xsb)]), error(syntax_error(_), _), true),
    (   Term == end_of_file -> !, fail
    ;   nonvar(Term), Term = (:- export(_)) -> !
    ;   fail
    ).
declared(import(from(Spec, Library)), (:- xsb_import(Module:Spec, Library))) :-
    prolog_load_context(module, Module).
declared(mode(_), []).
declared(index(_), []).
declared(ti(_), []).

fail_if(Goal) :- \+call(Goal).
sk_not(Goal) :- not_exists(Goal).
gc_tables(N) :- garbage_collect_atoms, '$collect_tables'(N).
thread_shared(Spec) :- dynamic(Spec).
cputime(Seconds) :- statistics(cputime,Seconds).
walltime(Seconds) :- get_time(T), statistics(epoch,Start), Seconds is T-Start.

xsb_set_prolog_flag(Name,Value) :-
    ( Name == unify_with_occurs_check
    -> memberchk(Value-Check,[on-true,off-false]), set_prolog_flag(occurs_check,Check)
    ; set_prolog_flag(Name,Value) ).
set_global_compiler_options([]).

/* compile(:File, +Options): load the text and leave its quick load file beside it. The options of
 * XSB's compiler have no meaning here. */
compile(File, _) :- qcompile(File).

compiler_options(Options) :-
    must_be(list,Options),
    forall(member(Option,Options),compiler_option(Option)).

compiler_option(Opt) :-
    must_be(oneof([singleton_warnings_off,optimize,allow_redefinition,xpp_on,spec_off]),Opt),
    ( Opt == singleton_warnings_off -> style_check(-singleton)
    ; Opt == optimize -> set_prolog_flag(optimise,true)
    ; true ).

% Import the part of an XSB library that the calling file requests. The module user, which has the
% name usermod there, can define the predicate later.
xsb_import(M:Spec,usermod) :- !,
    indicators(Spec,List),
    forall(member(PI,List),( user:export(PI), ( M == user -> true ; M:import(user:PI) ) )).
xsb_import(M:Spec,From) :-
    indicators(Spec,List),
    ( From == basics -> Library = lists ; Library = From ),
    ( exists_source(library(dialect/xsb/From)) -> use_module(M:library(dialect/xsb/From),List)
    ; exists_source(library(Library)) -> use_module(M:library(Library),List)
    ; exists_source(Library) -> use_module(M:Library,List)
    ; var(From) -> instantiation_error(From)
    ; member(Name/Arity,List), \+ ( functor(Head,Name,Arity), predicate_property(M:Head,defined) ),
      \+ '$find_library'(M,Name,Arity,_,_)
    -> existence_error(xsb_module,From)
    ; require(M:List) ).
indicators(Spec,_) :- var(Spec), !, instantiation_error(Spec).
indicators((A,B),List) :- !, indicators(A,As),indicators(B,Bs),append(As,Bs,List).
indicators(List,List) :- is_list(List), !.
indicators(PI,[PI]).

add_lib_dir((A,B)) :- !,add_lib_dir(A),add_lib_dir(B).
add_lib_dir(Dir) :- must_be(atom,Dir),assertz(user:library_directory(Dir)).
add_lib_dir(Root,(A,B)) :- !,add_lib_dir(Root,A),add_lib_dir(Root,B).
add_lib_dir(Root,Dir) :- directory_file_path(Root,Dir,Path),add_lib_dir(Path).

load_dyn(File) :- load_dyn(File,z).
load_dyn(File,_) :- load_files(File,[silent(true)]).
load_dync(File) :- load_dyn(File).
load_dync(File,Direction) :- load_dyn(File,Direction).

% Split a format argument record only at the outermost constructor.
fmt_write(Format,Term) :- fmt_write(current_output,Format,Term).
fmt_write(Stream,Format,Term) :-
    ( is_list(Term) -> Args=Term
    ; compound(Term) -> compound_name_arguments(Term,_,Args)
    ; Args=[Term] ),
    ( atom(Format) -> atom_codes(Format,Codes)
    ; string(Format) -> string_codes(Format,Codes)
    ; Codes=Format ),
    translated(Codes,Out),
    format(Stream,Out,Args).

translated([],[]).
translated([37,37|Cs],[37|Rest]) :- !, translated(Cs,Rest).
translated([37,C|Cs],[126,F|Rest]) :- !,
    ( C=115 -> F=119 ; C=100 -> F=100 ; C=102 -> F=102
    ; domain_error(format_character,C) ),
    translated(Cs,Rest).
translated([126|Cs],[126,126|Rest]) :- !, translated(Cs,Rest).
translated([C|Cs],[C|Rest]) :- translated(Cs,Rest).

path_sysop(cwd,Dir) :- working_directory(Dir,Dir).
path_sysop(isdir,Path) :- exists_directory(Path).
path_sysop(isplain,Path) :- exists_file(Path).
path_sysop(exists,Path) :- access_file(Path,exist).
path_sysop(readable,Path) :- access_file(Path,read).
path_sysop(writable,Path) :- access_file(Path,write).
path_sysop(executable,Path) :- access_file(Path,execute).
path_sysop(size,Path,Size) :- exists_file(Path),size_file(Path,Size).
path_sysop(modtime,Path,Time) :- access_file(Path,exist),time_file(Path,Time).
path_sysop(expand,Path,Full) :- absolute_file_name(Path,Full,[file_errors(fail)]).
path_sysop(dirname,Path,Dir) :-
    file_directory_name(Path,D),
    ( sub_atom(D,_,1,0,'/') -> Dir=D ; atom_concat(D,'/',Dir) ).
path_sysop(basename,Path,Stem) :- file_base_name(Path,Name),file_name_extension(Stem,_,Name).
path_sysop(extension,Path,Ext) :- file_name_extension(_,Ext,Path).

debug_ctl(trace,on) :- !, trace.
debug_ctl(trace,off) :- !, notrace.
debug_ctl(_,_).
abort(Message) :- writeln(user_error,Message), abort.

% A timer sends the handler to the protected thread. The live token
% prevents a late signal from taking effect in a subsequent call.
:- thread_local protected_call/2.
timed_call(Goal,M:Options) :-
    must_be(list,Options),
    ( protected_call(_,Nesting)
    -> ( Nesting==yes -> once(Goal)
       ; throw(error(permission_error(nest,timed_goal,Goal),_)) )
    ; findall(schedule(Mode,Seconds,M:Handler),
              ( member(Option,Options),interval(Option,Mode,Ms,Handler),
                must_be(number,Ms), Seconds is Ms/1000, Seconds>0 ), Schedules),
      ( Schedules=[] -> domain_error(timed_call_options,Options)
      ; ( memberchk(nesting,Options) -> Nesting=yes ; Nesting=no ),
        thread_self(Self),
        setup_call_cleanup(message_queue_create(Token),
            setup_call_cleanup(assertz(protected_call(Token,Nesting),Ref),
                with_timers(Schedules,Self,Token,Goal),erase(Ref)),
            message_queue_destroy(Token)) ) ).

interval(max(Ms,H),once,Ms,H).
interval(repeating(Ms,H),repeat,Ms,H).
with_timers([],_,_,Goal) :- once(Goal).
with_timers([S|Ss],Self,Token,Goal) :-
    setup_call_cleanup(thread_create(timer(S,Self,Token),T,[]),
        with_timers(Ss,Self,Token,Goal),
        (thread_send_message(Token,stop(T)),thread_join(T,_))).
timer(S,Self,Token) :-
    S=schedule(Mode,Seconds,Handler),thread_self(T),
    ( thread_get_message(Token,stop(T),[timeout(Seconds)]) -> true
    ; thread_signal(Self,xsb:fire(Token,Handler)),
      ( Mode==repeat -> timer(S,Self,Token) ; true ) ).
fire(Token,Handler) :- ( protected_call(Token,_) -> ignore(Handler) ; true ).
