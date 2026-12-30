% Dicts: how they are written, compared and changed, and functions on them.
:- use_module(laws).
:- use_module(library(dicts)).
:- discontiguous law/3.

% The module with the name of a tag defines functions on the dicts with it.
shape:area(S, A) :- get_dict(w, S, W), get_dict(h, S, H), A is W*H.
shape:scaled(F, S, shape{w:W, h:H}) :- W is S.w * F, H is S.h * F.

written(T, S) :- with_output_to(string(S), print(T)).
law((X = t{a:1}, written(X, S)), S, ["t{a:1}"]).
law((X = t{}, written(X, S)), S, ["t{}"]).
law((X = t{1:a, k:[b]}, written(X, S)), S, ["t{1:a,k:[b]}"]).
law((X = t{b:1, a:2}, X == t{a:2, b:1}), x, [x]).
law((term_to_atom(t{a:X, b:X}, A), term_to_atom(T, A)), T, [t{a:Y, b:Y}]).
law(term_to_atom(_, 't{a:1, a:2}'), x, raises(syntax_error(duplicate_key(a)))).

law(is_dict(t{}), x, [x]).
law(is_dict(_), x, []).
law(is_dict(f(x)), x, []).
law(is_dict(t{a:1}, T), T, [t]).
law(is_dict(_{a:1}, T), T, [_]).
law(compound(t{a:1}), x, [x]).
law(atom(t{}), x, []).

law(dict_pairs(t{b:1, a:2}, T, P), T-P, [t-[a-2, b-1]]).
law(dict_pairs(D, t, [b-1, a-2]), D, [t{a:2, b:1}]).
law(dict_pairs(_, t, [b=1]), x, raises(type_error(pair, b=1))).
law(dict_pairs(_, t, [a-1, a-2]), x, raises(duplicate_key(a))).
law(dict_pairs(_, t, foo), x, raises(type_error('dict-data', foo))).
law(dict_create(D, t, [a=1, b-2, c(3), a=9]), D, raises(duplicate_key(a))).
law(dict_create(D, t, [a=1, b-2, c(3)]), D, [t{a:1, b:2, c:3}]).
law(dict_create(D, t, u{x:1}), D, [u{x:1}]).
law(dict_keys(t{b:1, a:2}, K), K, [[a, b]]).

law(get_dict(K, t{a:1, b:2}, V), K-V, [a-1, b-2]).
law(get_dict(a, t{a:1}, V), V, [1]).
law(get_dict(z, t{a:1}, _), x, []).
law(get_dict(a, foo, _), x, raises(type_error(dict, foo))).
law(get_dict(a, t{a:1, b:2}, V, D, new), V-D, [1-t{a:new, b:2}]).
law(put_dict(b, t{a:1}, 2, D), D, [t{a:1, b:2}]).
law(put_dict(a, t{a:1}, 2, D), D, [t{a:2}]).
law(put_dict([a=5, c=6], t{a:1}, D), D, [t{a:5, c:6}]).
law(put_dict(_{a:5}, t{a:1, b:2}, D), D, [t{a:5, b:2}]).
law(del_dict(a, t{a:1, b:2}, V, D), V-D, [1-t{b:2}]).
law(del_dict(z, t{a:1}, _, _), x, []).
law((D = t{a:1}, b_set_dict(a, D, 2), get_dict(a, D, V)), V, [2]).
law((D = t{a:1}, ( b_set_dict(a, D, 2), fail ; true ), get_dict(a, D, V)), V, [1]).
law((D = t{a:1}, ( nb_set_dict(a, D, 2), fail ; true ), get_dict(a, D, V)), V, [2]).
law((D = t{a:1}, b_set_dict(z, D, 2)), x, raises(existence_error(key, z, t{a:1}))).

law(t{a:X} :< t{a:1, b:2}, X, [1]).
law(t{z:_} :< t{a:1}, x, []).
law(t{a:1} :< u{a:1}, x, []).
law((select_dict(t{a:X}, t{a:1, b:2}, R), dict_pairs(R, _, P)), X-P, [1-[b-2]]).
law(t{a:X, b:2} >:< t{a:1, c:3}, X, [1]).
law(t{a:1} >:< t{a:2}, x, []).
law(t{a:X} = t{a:1}, X, [1]).
law(t{a:1} = t{b:1}, x, []).
law((T{a:1} = t{a:1}), T, [t]).

at(D, K, V) :- V = D.K.
get(D, K, V) :- V = D.get(K).
default(D, K, V) :- V = D.get(K, none).
put(D, N, V) :- V = D.put(N).
put(D, K, X, V) :- V = D.put(K, X).
deep(V) :- D = _{p:_{q:1}}, V = D.p.q.
law(at(t{a:1}, a, V), V, [1]).
law(at(t{a:1}, z, _), x, raises(existence_error(key, z, t{a:1}))).
law(at(t{a:1, b:2}, _, V), V, [1, 2]).
law(at(foo, a, _), x, raises(type_error(dict, foo))).
law(get(t{a:1}, z, _), x, []).
law(get(t{a:1}, a, V), V, [1]).
law(default(t{a:1}, z, V), V, [none]).
law(get(t{a:u{b:1, c:v{d:2}}}, a/b, V), V, [1]).
law(get(t{a:u{b:1, c:v{d:2}}}, a/c/d, V), V, [2]).
law(get(t{a:u{b:1, c:v{d:2}}}, a/K, V), K-V, [b-1, c-v{d:2}]).
law(get(t{a:u{b:1}}, z/b, _), x, []).
law(get(t{a:u{b:1}, e:5}, e/b, _), x, raises(type_error(dict, 5))).
law(get(t{a:u{b:1}}, a/(b/c), _), x, raises(type_error('dict-key', b/c))).
law(default(t{a:u{b:1}}, a/z, V), V, [none]).
law(default(t{a:u{b:1}}, a/b, V), V, [1]).
law(put(t{a:1}, _{b:2}, V), V, [t{a:1, b:2}]).
law(put(t{a:1}, b, 2, V), V, [t{a:1, b:2}]).
law((put(t{a:u{b:1}}, a/b, 2, V)), V, [t{a:u{b:2}}]).
law((put(t{a:1}, p/q, 2, V), get(V, p/K, X)), K-X, [q-2]).
law(deep(V), V, [1]).
law((put(t{}, p/q/r, 1, V), get(V, p/q/r, X)), X, [1]).

area(V) :- V = shape{w:2, h:3}.area().
scaled(V) :- V = shape{w:2, h:3}.scaled(2).area().
missing(V) :- V = shape{}.nosuch().
law(area(V), V, [6]).
law(scaled(V), V, [24]).
law(missing(_), x, raises(existence_error(procedure, shape:nosuch/2))).

head(D, D.a).
law(head(t{a:1}, V), V, [1]).
branch(D, V) :- ( D.a > 1 -> V = D.b ; V = no ).
law(branch(t{a:1}, V), V, [no]).
law(branch(t{a:2, b:9}, V), V, [9]).

law((sort(0, @>=, [t{a:1}, t{a:3}, t{a:2}], L)), L, [[t{a:3}, t{a:2}, t{a:1}]]).
law(sort(a, @>=, [t{a:1}, t{a:3}, t{a:2}], L), L, [[t{a:3}, t{a:2}, t{a:1}]]).
law(dicts_to_same_keys([t{a:1}, t{b:2}], dict_fill(null), L), L, [[t{a:1, b:null}, t{a:null, b:2}]]).
law(dicts_to_same_keys([t{a:1}, t{b:2}], dict_no_fill, _), x, raises(existence_error(key, b, t{a:1}))).
law(dicts_to_same_keys([t{a:1}, u{a:2}], dict_no_fill, L), L, [[t{a:1}, u{a:2}]]).
law(dict_no_fill(a, t{a:1}, V), V, [1]).
law(dict_no_fill(a, t{a:1}, 2), x, []).
law(dict_no_fill(b, t{a:1}, _), x, raises(existence_error(key, b, t{a:1}))).
law(dict_no_fill(K, t{a:1, b:2}, V), K-V, [a-1, b-2]).
law(dict_no_fill(a, foo, _), x, raises(type_error(dict, foo))).
law(dict_no_fill(a, _, _), x, raises(instantiation_error)).
law(dicts_same_keys([t{a:1, b:2}, t{b:3, a:4}], K), K, [[a, b]]).
law(dicts_same_tag([t{a:1}, t{b:3}], T), T, [t]).
law(dict_size(t{a:1, b:2}, N), N, [2]).
law((mapdict([_, X, Y]>>(Y is X*2), t{a:1, b:2}, D), dict_pairs(D, T, P)), T-P, [_-[a-2, b-4]]).
law(mapdict([_, X, Y]>>(Y is X*2), t{a:1, b:2}, u{a:V, b:W}), V-W, [2-4]).
law(mapdict([_, _, _]>>true, t{a:1}, t{b:_}), x, raises(domain_error(incompatible_dict, t{b:_}))).
law(mapdict([_, _]>>true, _), x, raises(instantiation_error)).
law(dicts_join(k, [r{k:1, a:1}, r{k:2, a:2}], [r{k:1, b:3}], L), L, [[r{a:1, b:3, k:1}, r{a:2, k:2}]]).
law(dicts_slice([a], [t{a:1, b:2}], L), L, [[t{a:1}]]).

law((copy_term(t{a:X, b:X}, D)), D, [t{a:Y, b:Y}]).
law((term_variables(t{a:X, b:f(_, X)}, L), length(L, N)), N, [2]).
law((X = t{a:1}, setof(K-V, get_dict(K, X, V), L)), L, [[a-1]]).

% A dict is no goal and no clause.
law(callable(_{a:1}), x, []).
law(is_of_type(callable, _{a:1}), x, []).
law(call(_{a:1}), x, raises(type_error(callable, _{a:1}))).
law(call(_{a:1}, b), x, raises(type_error(callable, _{a:1}))).
law(call((true, _{a:1})), x, raises(type_error(callable, (true, _{a:1})))).
law(assertz(_{a:1}), x, raises(type_error(callable, _{a:1}))).
law(assertz((no_such_head :- _{a:1})), x, raises(type_error(callable, _{a:1}))).
law(clause(_{a:1}, _), x, raises(type_error(callable, _{a:1}))).

% Where a list of options can stand, a dict can, too.
written(T, Options, S) :- with_output_to(string(S), write_term(T, Options)).
law(written('A b', _{quoted:true, max_depth:9}, S), S, ["'A b'"]).
law(written([a,b,c,d,e,f,g], _{max_depth:3}, S), S, ["[a,b|…]"]).
law(( open_string("f(A,B,A).", In), read_term(In, T, _{variable_names:Vs, singletons:Ss}), close(In), T = f(1,2,_) ),
    Vs-Ss, [['A'=1,'B'=2]-['B'=2]]).
law(( open('/dev/null', read, S, _{alias:null_input, type:binary}), stream_property(S, type(T)),
      stream_property(S, alias(A)), close(S) ), T-A, [binary-null_input]).
law(( thread_create(true, T, _{alias:from_dict, detached:false}), thread_join(T, How) ), T-How, [from_dict-true]).
law(( message_queue_create(Q, _{max_size:3}), message_queue_property(Q, max_size(N)), message_queue_destroy(Q) ), N, [3]).
law(( mutex_create(M, _{alias:dict_mutex}), mutex_destroy(M) ), M, [dict_mutex]).
law(( engine_create(x, true, E, _{alias:dict_engine}), engine_next(E, X), engine_destroy(E) ), E-X, [dict_engine-x]).
law(absolute_file_name(foo, F, _{relative_to:'/', extensions:['']}), F, ['/foo']).
law(( term_string(T, "f(A,B)", _{variable_names:Vs}), T = f(1,2) ), Vs, [['A'=1,'B'=2]]).
law(wildcard_match("*a", "bA", _{case_sensitive:false}), x, [x]).
law(thread_get_message(main, no_such_message, _{timeout:0}), x, []).
law(( create_prolog_flag(from_dict, 1, _{type:term, keep:true}), current_prolog_flag(from_dict, X) ), X, [1]).
law(written(a, _{quoted:_}, _), x, raises(instantiation_error)).
law(written(a, _{quoted:maybe}, _), x, raises(type_error(bool, maybe))).
law(written(a, _{1:true}, _), x, raises(type_error(atom, 1))).
law(open('/dev/null', read, _, _{type:wrong}), x, raises(domain_error(stream_option, type(wrong)))).

:- initialization(( check_laws(dicts), halt )).
