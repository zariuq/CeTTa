/* table/1 is built in. The library is there for programs that name it. */
:- module(tabling, []).
:- multifile prolog:message//1.

prolog:message(tabling(deprecated_library)) -->
    [ ':- table/1 is built-in.  library(tabling) is deprecated.' ].

/* The place of the warning is the program that loads the library. */
:- initialization(print_message(warning, tabling(deprecated_library))).
