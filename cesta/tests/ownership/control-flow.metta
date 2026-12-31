; Each test names its allocator requirement, C source, contract, and
; runtime assertion or compiler diagnostic.
(FlowHeap "extern void *reserve(unsigned long); extern void dispose(void *);\n"
  "(allocator heap reserve dispose (obligation \"Fresh storage; release accepts null and consumes each allocation once.\"))")

(FlowAccept "do_initializes" false
  "int f(int n){int x;do{x=n+7;}while(0);return x;}"
  "" "assert(f(n)==n+7);")
(FlowAccept "do_borrow_initializes" false
  "int f(int n){const int*p;do{p=&n;}while(0);return *p;}"
  "" "assert(f(n)==n);")
(FlowAccept "do_borrowed_result" false
  "const int*pick(const int*p){const int*q;do{q=p;}while(0);return q;}int f(int n){return *pick(&n);}"
  "(function pick (returns-borrow 0))" "assert(f(n)==n);")
(FlowAccept "do_runs_once" false
  "int f(int n){int x=0;do{++x;}while(x<n);return x;}"
  "" "assert(f(n)==(n>1?n:1));")
(FlowAccept "do_condition_effect" false
  "int test(int*p){++*p;return *p<3;} int f(int n){int tests=0,body=n;do{++body;}while(test(&tests));return body*10+tests;}"
  "" "assert(f(n)==(n+3)*10+3);")
(FlowAccept "do_continue_test" false
  "int test(int*p){++*p;return *p<3;} int f(int n){int tests=0,body=n;do{++body;continue;}while(test(&tests));return body*10+tests;}"
  "" "assert(f(n)==(n+3)*10+3);")
(FlowAccept "do_nested_continue" false
  "int test(int*p){++*p;return *p<3;} int f(int n){int tests=0,body=n;do{++body;if(body>0){if(tests<2)continue;}body+=10;}while(test(&tests));return body*10+tests;}"
  "" "assert(f(n)==(n+13)*10+3);")
(FlowAccept "do_break_skips_test" false
  "int f(int n){int*p=0;do{break;}while(*p);return n;}"
  "" "assert(f(n)==n);")
(FlowAccept "do_break_initializes" false
  "int f(int n){int x;int*p=0;do{x=n+2;break;}while(*p);return x;}"
  "" "assert(f(n)==n+2);")
(FlowAccept "do_false_continue" false
  "int f(int n){do{++n;continue;}while(0);return n;}"
  "" "assert(f(n)==n+1);")
(FlowAccept "do_scoped_borrow" false
  "int f(int n){do{const int*p=&n;(void)*p;}while(n-- > 2);return n;}"
  "" "assert(f(n)==(n>2?1:n-1));")
(FlowAccept "do_nested_loop_break" false
  "int f(int n){int x=0;do{int i=0;while(i++<3){if(i==2)break;++x;}++x;}while(x<n);return x;}"
  "" "assert(f(n)==(n>0?2*((n+1)/2):2));")
(FlowAccept "do_macro_in_while" false
  "#define ADD_ONCE(v) do { ++(v); } while (0)\nint f(int n){int x=0;while(x<n){ADD_ONCE(x);if(x%2)continue;}return x;}"
  "" "assert(f(n)==n);")
(FlowAccept "do_nested_do" false
  "int f(int n){int i=0,x=n;do{do{++x;break;}while(0);if(++i<3)continue;}while(i<3);return x;}"
  "" "assert(f(n)==n+3);")
(FlowAccept "do_switch_continue" false
  "int f(int n){int x=0,i=0;do{++i;switch(i){case 1:continue;default:++x;break;}++x;}while(i<3);return n+x;}"
  "" "assert(f(n)==n+4);")
(FlowAccept "do_single_release" true
  "void consume(int*p){do{dispose(p);}while(0);} int f(int n){int*p=(int*)reserve(4);if(!p){dispose(p);return 0;}*p=n;consume(p);return n;}"
  " (function consume (owns 0 heap))" "assert(f(n)==n);")
(FlowAccept "do_break_release" true
  "void consume(int*p){do{dispose(p);break;}while(*p);} int f(int n){int*p=(int*)reserve(4);if(!p){dispose(p);return 0;}*p=n;consume(p);return n;}"
  " (function consume (owns 0 heap))" "assert(f(n)==n);")
(FlowAccept "do_return" false
  "int f(int n){do{return n+1;}while(1);}"
  "" "assert(f(n)==n+1);")
(FlowAccept "goto_cleanup" false
  "int f(int n){int x=1;if(n%2)goto cleanup;x+=3;cleanup:return x;}"
  "" "assert(f(n)==(n%2?1:4));")
(FlowAccept "goto_chain" false
  "int f(int n){int x=n;if(n%2)goto first;x+=10;goto last;first:x+=3;goto last;last:return x;}"
  "" "assert(f(n)==n+(n%2?3:10));")
(FlowAccept "goto_two_labels" false
  "int f(int n){if(n%2)goto first;goto second;first:second:return n;}"
  "" "assert(f(n)==n);")
(FlowAccept "goto_skips_initializer" false
  "int f(int n){goto cleanup;int x=n+100;cleanup:x=n+7;return x;}"
  "" "assert(f(n)==n+7);")
(FlowAccept "goto_from_loop" false
  "int f(int n){int x=0;while(n--){if(n==2)goto cleanup;++x;}cleanup:return x;}"
  "" "assert(f(n)==(n>=3?n-3:n));")
(FlowAccept "goto_from_do" false
  "int f(int n){int x=0;do{if(n%2)goto cleanup;++x;}while(0);cleanup:return x;}"
  "" "assert(f(n)==(n%2?0:1));")
(FlowAccept "goto_from_switch" false
  "int f(int n){int x=0;switch(n%2){case 0:goto cleanup;default:x=3;break;}cleanup:return x;}"
  "" "assert(f(n)==(n%2?3:0));")
(FlowAccept "goto_ends_child_borrow" true
  "int f(int n){int*p=(int*)reserve(4);if(!p){dispose(p);return 0;}*p=n;{const int*q=p;if(*q==n)goto cleanup;}cleanup:dispose(p);return n;}"
  "" "assert(f(n)==n);")
(FlowAccept "goto_partial_acquisition" true
  "int f(int n){int*p=(int*)reserve(4);if(!p){dispose(p);return 0;}int*q=(int*)reserve(4);if(!q){dispose(q);goto out_p;}*p=n;*q=n+1;if(n%2)goto out_q;*q+=1;out_q:dispose(q);out_p:dispose(p);return n;}"
  "" "assert(f(n)==n);")
(FlowAccept "goto_consumed_input" true
  "void consume(int*p,int n){if(n%2)goto out;*p=n;out:dispose(p);}int f(int n){int*p=(int*)reserve(4);if(!p){dispose(p);return 0;}consume(p,n);return n;}"
  " (function consume (owns 0 heap))" "assert(f(n)==n);")
(FlowAccept "goto_borrowed_result" false
  "const int*pick(const int*p,int n){if(n)goto out;const int*q=p;return q;out:return p;}int f(int n){return *pick(&n,n%2);}"
  "(function pick (returns-borrow 0))" "assert(f(n)==n);")
(FlowAccept "goto_void_tail" false
  "void set(int*p,int n){if(n%2)goto out;*p+=2;out:*p+=1;}int f(int n){int x=0;set(&x,n);return x;}"
  "" "assert(f(n)==(n%2?1:3));")

(FlowRefuse "continue_reads_released" true
  "void f(int*p){do{dispose(p);continue;}while(*p);}"
  " (function f (owns 0 heap))" "moved")
(FlowRefuse "repeat_double_release" true
  "void f(int*p,int n){do{dispose(p);}while(n);}"
  " (function f (owns 0 heap))" "moved")
(FlowRefuse "continue_uninitialized_test" false
  "int f(int n){int x;do{if(n)continue;x=1;}while(x);return 0;}"
  "" "uninitialized")
(FlowRefuse "condition_null" false
  "int f(void){int*p=0;do{}while(*p);return 0;}"
  "" "null")
(FlowRefuse "do_dangling_field" false
  "const int*f(const int*p){const int*q=p;do{int n=7;q=&n;}while(0);return q;}"
  "(function f (returns-borrow 0))" "outlives")
(FlowRefuse "goto_leak" true
  "void f(int*p){goto out;dispose(p);out:return;}"
  " (function f (owns 0 heap))" "without release")
(FlowRefuse "goto_double_release" true
  "void f(int*p,int n){if(n){dispose(p);goto out;}out:dispose(p);}"
  " (function f (owns 0 heap))" "moved")
(FlowRefuse "goto_skips_pointer_init" false
  "int f(const int*p){goto out;const int*q=p;out:return *q;}"
  "" "uninitialized")
(FlowRefuse "goto_skips_scalar_init" false
  "int f(void){goto out;int n=3;out:return n;}"
  "" "uninitialized")
(FlowRefuse "goto_skips_output" false
  "void f(const int*p,const int**out){goto done;*out=p;done:return;}"
  "(function f (stores 1 0))" "every return")
(FlowRefuse "goto_child_escape" false
  "const int*f(const int*p){const int*q=p;{int local=7;q=&local;goto out;}out:return q;}"
  "(function f (returns-borrow 0))" "outlives")
(FlowRefuse "goto_child_owner_leak" true
  "void f(void){{int*p=(int*)reserve(4);if(!p){dispose(p);return;}goto out;}out:return;}"
  "" "without release")
(FlowRefuse "backward_jump" false
  "int f(int n){again:if(n--)goto again;return 0;}"
  "" "backward goto")
(FlowRefuse "enter_nested_scope" false
  "int f(int n){goto inner;{int x=n;inner:return x;}}"
  "" "outer block")
(FlowRefuse "computed_jump" false
  "int f(int n){void*p=&&out;goto *p;out:return n;}"
  "" "unsupported")
