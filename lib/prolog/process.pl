:- module(process, [process_id/1]).

process_id(Pid) :- '$host_service'(process_id(Pid)).
