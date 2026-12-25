/* What the functions of arithmetic take and give. */
:- module(prolog_evaluable, [evaluable_property/2]).
:- autoload(library(error)).

/* evaluable_property(?Function, ?Property): only the name and arity of
 * Function count. */
evaluable_property(Function, Property) :-
    var(Function), !,
    current_arithmetic_function(Function),
    property_of(Property, Function).
evaluable_property(Function, Property) :-
    callable(Function), !,
    functor(Function, Name, Arity),
    functor(General, Name, Arity),
    current_arithmetic_function(General), !,
    property_of(Property, General).
evaluable_property(Function, _) :-
    type_error(callable, Function).

property_of(built_in, _).
property_of(template(Function, Type), General) :-
    functor(General, Name, Arity),
    functor(Function, Name, Arity),
    eval_type(Function, Type).
property_of(iso, Function) :-
    iso_function(Function).

/* The type of a result by those of the arguments: integer, rational or
 * float. Where the result has the type of an argument, that is the same
 * variable. */
eval_type(+(T), T).
eval_type(-(T), T).
eval_type(float+_, float).
eval_type(_+float, float).
eval_type(rational+rational, rational).
eval_type(float-_, float).
eval_type(_-float, float).
eval_type(rational-rational, rational).
eval_type(float*_, float).
eval_type(_*float, float).
eval_type(rational*rational, rational).
eval_type(float/_, float).
eval_type(_/float, float).
eval_type(rational/rational, rational).
eval_type(rational/rational, float).
eval_type(float**_, float).
eval_type(_**float, float).
eval_type(rational**rational, rational).
eval_type(rational**rational, float).
eval_type(float^_, float).
eval_type(_^float, float).
eval_type(rational^rational, rational).
eval_type(rational^rational, float).
eval_type(integer//integer, integer).
eval_type(integer div integer, integer).
eval_type(integer mod integer, integer).
eval_type(integer rem integer, integer).
eval_type(rational rdiv rational, rational).
eval_type(gcd(integer, integer), integer).
eval_type(lcm(integer, integer), integer).
eval_type(powm(integer, integer, integer), integer).
eval_type(integer/\integer, integer).
eval_type(integer\/integer, integer).
eval_type(integer xor integer, integer).
eval_type(\integer, integer).
eval_type(integer<<integer, integer).
eval_type(integer>>integer, integer).
eval_type(getbit(integer, integer), integer).
eval_type(msb(integer), integer).
eval_type(lsb(integer), integer).
eval_type(popcount(integer), integer).
eval_type(abs(T), T).
eval_type(sign(T), T).
eval_type(cmpr(_, _), integer).
eval_type(max(T, _), T).
eval_type(max(_, T), T).
eval_type(maxr(T, _), T).
eval_type(maxr(_, T), T).
eval_type(min(T, _), T).
eval_type(min(_, T), T).
eval_type(minr(T, _), T).
eval_type(minr(_, T), T).
eval_type(copysign(T, _), T).
eval_type(nexttoward(_, _), float).
eval_type(roundtoward(_, _), float).
eval_type(truncate(_), integer).
eval_type(integer(_), integer).
eval_type(round(_), integer).
eval_type(floor(_), integer).
eval_type(ceiling(_), integer).
eval_type(ceil(_), integer).
eval_type(float(_), float).
eval_type(rational(_), rational).
eval_type(rationalize(_), rational).
eval_type(numerator(rational), integer).
eval_type(denominator(rational), integer).
eval_type(float_integer_part(T), T).
eval_type(float_fractional_part(T), T).
eval_type(sqrt(_), float).
eval_type(exp(_), float).
eval_type(log(_), float).
eval_type(log10(_), float).
eval_type(sin(_), float).
eval_type(cos(_), float).
eval_type(tan(_), float).
eval_type(asin(_), float).
eval_type(acos(_), float).
eval_type(atan(_), float).
eval_type(atan(_, _), float).
eval_type(atan2(_, _), float).
eval_type(sinh(_), float).
eval_type(cosh(_), float).
eval_type(tanh(_), float).
eval_type(asinh(_), float).
eval_type(acosh(_), float).
eval_type(atanh(_), float).
eval_type(erf(_), float).
eval_type(erfc(_), float).
eval_type(lgamma(_), float).
eval_type(pi, float).
eval_type(e, float).
eval_type(epsilon, float).
eval_type(inf, float).
eval_type(nan, float).
eval_type(cputime, float).
eval_type(random(integer), integer).
eval_type(random_float, float).
eval_type(eval(T), T).

/* Those of ISO/IEC 13211-1 with its second corrigendum. */
iso_function(+_).
iso_function(-_).
iso_function(_+_).
iso_function(_-_).
iso_function(_*_).
iso_function(_/_).
iso_function(_//_).
iso_function(_ div _).
iso_function(_ mod _).
iso_function(_ rem _).
iso_function(_**_).
iso_function(_^_).
iso_function(abs(_)).
iso_function(sign(_)).
iso_function(max(_, _)).
iso_function(min(_, _)).
iso_function(truncate(_)).
iso_function(round(_)).
iso_function(floor(_)).
iso_function(ceiling(_)).
iso_function(float(_)).
iso_function(float_integer_part(_)).
iso_function(float_fractional_part(_)).
iso_function(sqrt(_)).
iso_function(exp(_)).
iso_function(log(_)).
iso_function(sin(_)).
iso_function(cos(_)).
iso_function(tan(_)).
iso_function(asin(_)).
iso_function(acos(_)).
iso_function(atan(_)).
iso_function(atan2(_, _)).
iso_function(pi).
iso_function(_/\_).
iso_function(_\/_).
iso_function(_ xor _).
iso_function(\_).
iso_function(_<<_).
iso_function(_>>_).
