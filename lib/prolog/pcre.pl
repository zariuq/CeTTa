:- module(pcre, [re_replace/4]).

/* Pattern is the text of a regular expression, or Text/Flags. */
re_replace(Pattern, With, Text, Result) :- '$re_replace'(Pattern, With, Text, Result).
