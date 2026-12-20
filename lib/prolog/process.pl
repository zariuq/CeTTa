:- module(process, [process_id/1, process_create/3, process_wait/2]).

process_id(Pid) :- '$host_service'(process_id(Pid)).
process_create(File, Args, Options) :- '$host_service'(process_create(File, Args, Options)).
process_wait(Pid, Status) :- '$host_service'(process_wait(Pid, Status)).
