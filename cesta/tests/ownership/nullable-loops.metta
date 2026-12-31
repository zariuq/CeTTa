; Each loop records the expected verdict and an assertion for accepted code.
(NullableLoop "for_null_backedge" false
  "int f(unsigned n){const char *p=\"x\";int sum=0;for(unsigned i=0;i<n;++i){sum+=*p;p=0;}return sum;}"
  "")
(NullableLoop "continue_null_backedge" false
  "int f(unsigned n){const char *p=\"x\";int sum=0;for(unsigned i=0;i<n;++i){sum+=*p;p=0;continue;}return sum;}"
  "")
(NullableLoop "continue_checks_for_step" false
  "int f(unsigned n){const char *p=\"x\";int sum=0;for(unsigned i=0;i<n;p=0){sum+=*p;++i;continue;}return sum;}"
  "")
(NullableLoop "field_null_backedge" false
  "int f(unsigned n){Label l={\"x\"};int sum=0;for(unsigned i=0;i<n;++i){sum+=*l.text;l.text=0;}return sum;}"
  "")
(NullableLoop "null_after_break" false
  "int f(unsigned n){const char *p=\"x\";for(unsigned i=0;i<n;++i){p=0;break;}return *p;}"
  "")
(NullableLoop "break_cannot_weaken_invariant" false
  "int f(unsigned n){const char *p=\"x\";int sum=0;for(unsigned i=0;i<2;++i){if(n==0){p=0;break;}sum+=*p;p=0;continue;}return sum;}"
  "")
(NullableLoop "nested_break_exit" false
  "int f(unsigned n){const char *p=\"x\";for(unsigned i=0;i<n;++i){for(unsigned j=0;j<n;++j){p=0;break;}return *p;}return 0;}"
  "")
(NullableLoop "condition_false_edge" false
  "int clear(const char **out){*out=0;return 0;}int f(unsigned n){(void)n;const char *p=\"x\";while(clear(&p)){p=\"x\";}return *p;}"
  "")
(NullableLoop "guarded_while" true
  "int f(unsigned n){(void)n;const char *p=\"x\";int sum=0;while(p){sum+=*p;p=0;}return sum;}"
  "return f(0)!=120;")
(NullableLoop "guarded_for" true
  "int f(unsigned n){const char *p=\"x\";int sum=0;for(unsigned i=0;i<n && p;++i){sum+=*p;p=0;}return sum;}"
  "return f(2)!=120 || f(0)!=0;")
(NullableLoop "nullable_entry_field" true
  "int f(unsigned n){Label l={0};int sum=0;for(unsigned i=0;i<n;++i){if(l.text)sum+=*l.text;l.text=\"x\";}return sum;}"
  "return f(2)!=120 || f(0)!=0;")
(NullableLoop "guard_after_break" true
  "int f(unsigned n){const char *p=\"x\";for(unsigned i=0;i<n;++i){p=0;break;}if(p)return *p;return 0;}"
  "return f(1)!=0 || f(0)!=120;")
(NullableLoop "separate_break_path" true
  "int f(unsigned n){const char *p=\"x\";int sum=0;for(unsigned i=0;i<2;++i){if(n==0){p=0;break;}sum+=*p;}return sum;}"
  "return f(0)!=0 || f(1)!=240;")
(NullableLoop "break_skips_for_step" true
  "int f(unsigned n){const char *p=\"x\";for(unsigned i=0;i<n;p=0){break;}return *p;}"
  "return f(2)!=120 || f(0)!=120;")
(NullableLoop "guard_false_edge" true
  "int clear(const char **out){*out=0;return 0;}int f(unsigned n){(void)n;const char *p=\"x\";while(clear(&p)){p=\"x\";}if(p)return *p;return 0;}"
  "return f(2)!=0;")
