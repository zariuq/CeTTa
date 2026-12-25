:- module(system_options, [predicate_option_mode/2, predicate_option_type/2]).
:- use_module(library(predicate_options), []).

/* The conditions under which library(predicate_options) says that an option
 * may have a value. They show in answers, so every module has to know them. */
predicate_option_mode(Mode, Value) :- predicate_options:has_mode(Mode, Value).
predicate_option_type(Type, Value) :- predicate_options:has_type(Type, Value).
