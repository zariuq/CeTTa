/* Receiving a message commits only after unification and its delayed
 * goals succeed. The range is finite even if a test sends more messages. */
:- module(system_queues, ['$queue_receive'/3]).

'$queue_receive'(Ticket, After, Message) :-
    '$queue_range'(Ticket, After, Last),
    (   '$queue_item'(Ticket, After, Last, Message, Serial),
        '$queue_take'(Ticket, Serial)
    ->  true
    ;   '$queue_receive'(Ticket, Last, Message)
    ).
