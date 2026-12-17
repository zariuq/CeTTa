% Exercise PeTTa's own loader with a fresh application for each input.
% Keep definitions, declarations and data in file order. Running the
% commands requires the rest of the application and its native catalogue.

prepare_example(I, Count) :-
    retractall(silent(_)), assertz(silent(true)),
    example(I, Path), once(parsed_file(Path, Forms)),
    findall(S, (member(parsed(Kind,S,_),Forms), Kind \== runnable), Lines),
    length(Lines, Count),
    atomic_list_concat(Lines, '\n', Input), atom_string(Input, String),
    process_metta_string(String, [], '&self', compile_functions),
    \+ pending_signature(_,_,_).

installed(source(Term,Head,Body,Uses)) :-
    translated_from(Ref,Term), clause(Head,Body,Ref),
    findall(use(F,Kind,Key),translation_use(F,Ref,Kind,Key),Uses).

space_image(rows(Primitives,Groups)) :-
    findall(X,space_primitive('&self',X),Primitives),
    findall(A,current_predicate('&self'/A),Arities), sort(Arities,Sorted),
    findall(group(N,Terms),
            (member(N,Sorted),functor(H,'&self',N),findall(H,clause(H,true),Terms),Terms\==[]),
            Groups).

published(I, published(I,Count,Image,All)) :-
    prepare_example(I,Count), findall(R,installed(R),All), space_image(Image).

emit_file(I) :- published(I, Data), emit(Data).

% These checks run in the reference process. SWI may simplify goals when
% decompiling an asserted clause. Count exact variants separately. For
% other bodies, inspect the result of the same compiler on the native
% output. The temporary predicate is never called.
reflect(source(Term,H,B,Uses),source(Term,Head,Body,Uses)) :-
    % Registration has already declared the real predicate dynamic.
    % SWI can fold head equalities differently on a fresh declaration.
    functor(H, _, Arity), dynamic('$registration_check'/Arity),
    H =.. [Name|Args], Probe =.. ['$registration_check'|Args],
    setup_call_cleanup(assertz((Probe :- B),Ref),
        (clause(Found,Body,Ref), Found =.. [_|Fields], Head =.. [Name|Fields]),
        erase(Ref)).

check_installed([], [], 0).
check_installed([R|Rs], [A|As], Direct) :-
    ( R =@= A -> Exact = 1
    ; reflect(A, Observed), R =@= Observed, Exact = 0 ),
    check_installed(Rs, As, More), Direct is More+Exact.

check_file(I) :-
    published(I,published(I,Count,Image,Expected)),
    read_term(user_input,published(I,Count,Observed,Actual),[]),
    read_term(user_input,End,[]), End == end_of_file,
    Image =@= Observed, check_installed(Expected,Actual,Direct),
    length(Expected,N),write(Count),write(' '),write(N),write(' '),write(Direct),nl.

check_refresh :-
    retractall(silent(_)),assertz(silent(true)),
    process_metta_string("(= (pl_wrap $x) (pl_late $x))", [], '&self', compile_functions),
    findall(A,pl_wrap(v,A),Before),
    'add-atom'('&self', [=,[pl_late,U],U], true),
    findall(B,pl_wrap(v,B),During),
    'remove-atom'('&self', [=,[pl_late,V],V], Removed),
    findall(C,pl_wrap(v,C),After),
    writeq([Before,During,Removed,After]),nl.
check_atomic :-
    retractall(silent(_)),assertz(silent(true)),
    catch(process_metta_string("(= (pending_name $x) $x)\n(= (write) bad)", [], '&self', compile_functions),
          error(permission_error(modify,static_procedure,_),_),Denied=yes),
    Denied==yes, \+pending_signature(_,_,_), \+fun(pending_name), \+arity(pending_name,_),
    \+no_equations_clause(pending_name,_,_), \+translated_from(_,_),
    write(ok),nl.
