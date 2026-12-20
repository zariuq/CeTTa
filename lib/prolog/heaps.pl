:- module(heaps, [empty_heap/1, add_to_heap/4, get_from_heap/4, min_of_heap/3, heap_size/2]).

empty_heap(H) :- '$host_service'(empty_heap(H)).
add_to_heap(H,K,V,Next) :- '$host_service'(add_to_heap(H,K,V,Next)).
get_from_heap(H,K,V,Next) :- '$host_service'(get_from_heap(H,K,V,Next)).
min_of_heap(H,K,V) :- '$host_service'(min_of_heap(H,K,V)).
heap_size(H,N) :- '$host_service'(heap_size(H,N)).
