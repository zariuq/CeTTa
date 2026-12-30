; Every allocation failure must preserve length, capacity and buffered data.
; Ordered arguments include the allocator and all three addressable places.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")
!(import! &self "macro_library.metta")

(= (worklist:declarations)
   "
void *resize_checked(void *,size_t);
void *(*choose_allocator(void))(void *,size_t);
int **buffer_slot(void); size_t *length_slot(void); size_t *capacity_slot(void);
int next_value(void);
")

(= (worklist:checks)
   "
static int allocation_calls, fail_allocation, trace;
static int *ordered_buffer; static size_t ordered_length, ordered_capacity;
void *resize_checked(void *old,size_t bytes) {
    ++allocation_calls;
    return fail_allocation ? NULL : realloc(old,bytes);
}
void *(*choose_allocator(void))(void *,size_t) {trace=trace*10+1;return resize_checked;}
int **buffer_slot(void) {trace=trace*10+2;return &ordered_buffer;}
size_t *length_slot(void) {trace=trace*10+3;return &ordered_length;}
size_t *capacity_slot(void) {trace=trace*10+4;return &ordered_capacity;}
int next_value(void) {trace=trace*10+5;return 33;}
int main(void) {
    int *buffer=NULL;size_t length=0,capacity=0;
    for (int n=0;n<100;++n) if (!push_int(&buffer,&length,&capacity,n*3)) return 1;
    if (length!=100 || capacity<length) return 2;
    for (size_t n=0;n<length;++n) if (buffer[n]!=(int)n*3) return 3;
    int sum=0;while(length) sum+=buffer[--length];
    if(sum!=14850) return 4;
    /* An existing full allocation must survive a failed grow. */
    length=capacity;int *saved=buffer;size_t saved_capacity=capacity;
    int calls=allocation_calls;fail_allocation=1;int value=44;
    if(push_effect(&buffer,&length,&capacity,&value) || value!=45 || buffer!=saved || length!=saved_capacity ||
       capacity!=saved_capacity || allocation_calls!=calls+1) return 5;
    if(buffer[0]!=0 || buffer[99]!=297) return 6;
    fail_allocation=0;calls=allocation_calls;
    length=SIZE_MAX;capacity=SIZE_MAX;
    if(push_int(&buffer,&length,&capacity,44) || buffer!=saved ||
       length!=SIZE_MAX || capacity!=SIZE_MAX || allocation_calls!=calls) return 7;
    capacity=SIZE_MAX/(2*sizeof(int))+1;length=capacity;
    if(push_int(&buffer,&length,&capacity,44) || buffer!=saved ||
       length!=capacity || allocation_calls!=calls) return 8;
    length=3;capacity=2;
    if(push_int(&buffer,&length,&capacity,44) || length!=3 || capacity!=2 ||
       allocation_calls!=calls) return 9;
    length=2;
    if(push_int(&buffer,&length,&length,44) || length!=2 || allocation_calls!=calls) return 10;
    free(buffer);buffer=NULL;length=0;capacity=8;
    if(push_int(&buffer,&length,&capacity,44) || buffer!=NULL || length!=0 ||
       capacity!=8 || allocation_calls!=calls) return 11;
    if(!ordered_push() || trace!=12345 || ordered_length!=1 || ordered_buffer[0]!=33) return 12;
    free(ordered_buffer);
    return 0;
}
")

(= (worklist:reference)
   (str:join ""
     ("#include <stddef.h>\n#include <stdint.h>\n#include <stdlib.h>\n"
      (worklist:declarations)
      "
#define PUSH(E,C,allocator,buffer,length,capacity,value) __extension__ ({ \\
    void *(*saved_allocator)(void *,C)=(allocator); E **saved_buffer=&(buffer); \\
    C *saved_length=&(length); C *saved_capacity=&(capacity); E saved_value=(value); \\
    __extension__ ({ C next_capacity; C bytes=0; E *replacement; int accepted=1; \\
      if(saved_length==saved_capacity || *saved_length>*saved_capacity || \\
         (*saved_capacity && !*saved_buffer)) accepted=0; \\
      if(accepted && *saved_length==*saved_capacity) { \\
        if(*saved_capacity==0) next_capacity=8; \\
        else if(__builtin_add_overflow(*saved_capacity,*saved_capacity,&next_capacity)) accepted=0; \\
        if(accepted && __builtin_mul_overflow(next_capacity,sizeof(E),&bytes)) accepted=0; \\
        if(accepted) { replacement=saved_allocator(*saved_buffer,bytes); \\
          if(!replacement) accepted=0; \\
          else {*saved_buffer=replacement;*saved_capacity=next_capacity;} } } \\
      if(accepted) {(*saved_buffer)[*saved_length]=saved_value;++*saved_length;} accepted; }); })
int push_int(int **buffer,size_t *length,size_t *capacity,int value) {
    return PUSH(int,size_t,resize_checked,*buffer,*length,*capacity,value);
}
int push_effect(int **buffer,size_t *length,size_t *capacity,int *value) {
    return PUSH(int,size_t,resize_checked,*buffer,*length,*capacity,(*value)++);
}
int ordered_push(void) {
    return PUSH(int,size_t,choose_allocator(),*buffer_slot(),*length_slot(),*capacity_slot(),next_value());
}
"
      (worklist:checks))))

(= (worklist:source $dir $name $module $body)
   (let $forms (str:join ""
     ("(include <stddef.h>) (include <stdint.h>) (include <stdlib.h>) "
      (fixture:use $module "Growable") "(native " (json:stringify (worklist:declarations)) ") " $body))
     (fixture:save $dir (str:concat $name ".cesta") (fixture:document $forms))))

(= (worklist:program)
   (str:join ""
     ("(fn int push_int ((int (** buffer)) (size_t (* length)) (size_t (* capacity)) (int value))
        (return (worklist-push int size_t resize_checked (* buffer) (* length) (* capacity) value)))
       (fn int push_effect ((int (** buffer)) (size_t (* length)) (size_t (* capacity)) (int (* value)))
        (return (worklist-push int size_t resize_checked (* buffer) (* length) (* capacity) (post++ (* value)))))
       (fn int ordered_push (void)
        (return (worklist-push int size_t (call choose_allocator) (* (call buffer_slot))
                  (* (call length_slot)) (* (call capacity_slot)) (call next_value))))
       (native " (json:stringify (worklist:checks)) ")")))

(= (worklist:invalid)
   (("wrong-value"
     "(fn int main (void) (var int (* buffer) 0) (var size_t length 0) (var size_t capacity 0)
       (return (worklist-push int size_t resize_checked buffer length capacity 1.0)))"
     ("Cesta macro argument type"))
    ("wrong-buffer"
     "(fn int main (void) (var double (* buffer) 0) (var size_t length 0) (var size_t capacity 0)
       (return (worklist-push int size_t resize_checked buffer length capacity 1)))"
     ("Cesta macro argument type"))
    ("signed-count"
     "(native \"void *resize_signed(void *p,int n) {return realloc(p,(size_t)n);}\")
      (fn int main (void) (var int (* buffer) 0) (var int length 0) (var int capacity 0)
       (return (worklist-push int int resize_signed buffer length capacity 1)))"
     ("worklist count must be unsigned"))))

(= (worklist:reject $dir $cc $module ($name $body $markers))
   (let $path (worklist:source $dir $name $module $body)
     (library:reject $dir $cc $name $path () $markers)))

(= (worklist:compiler $cc $module $source $manual)
   (let* (($dir (fixture:dir $cc))
          ($objects (library:objects $cc $dir $source $manual))
          ($refused (map-atom (worklist:invalid) $row (worklist:reject $dir $cc $module $row)))
          ($_checked (ct:require (== $refused (true true true)) (MissingWorklistChecks $cc))))
     (JsonObject ((JsonPair "compiler" $cc) (JsonPair "objects" (JsonArray $objects))
                  (JsonPair "growth_and_lifo" true) (JsonPair "allocation_failure" true)
                  (JsonPair "size_overflow" true) (JsonPair "state_refusals" true)
                  (JsonPair "ordered_once" true)))))

(= (worklist:suite)
   (let* (($module (ct:source "macros/Worklists.module"))
          ($source (worklist:source (ct:work) "program" $module (worklist:program)))
          ($manual (fixture:dir "handwritten"))
          ($_file (fixture:save $manual "program.c" (worklist:reference)))
          ($rows (map-atom ("gcc" "clang") $cc (worklist:compiler $cc $module $source $manual)))
          ($_saved (library:summary "macro-worklist-tests" $rows $module)))
     (Passed "Cesta worklists passed growth, allocation failure, overflow, evaluation order, four object comparisons and six refusals")))

!(ct:begin "macro-worklists")
!(ct:check (collapse (worklist:suite)))
