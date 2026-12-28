:- module(unix, [pipe/2]).

% The reader and writer have independent stream positions and lifetimes.
pipe(Read, Write) :- '$pipe'(Read, Write).
