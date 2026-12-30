; A protocol source interpreter independent of the exported target.
; State carries unread reply bits, Boolean calls, a uint64 accumulator
; and the ordered trace. Cleanup changes the accumulator without consuming
; a Boolean. A Continue belongs to the nearest enclosing countdown.
!(import! &self "protocol_test.metta")

(= (pt:outcomes) (declined answered done raised suspended resource_failure engine_failure))
(= (pt:outcome $answer $remaining $i)
   (case $remaining
     ((() (ct:fail (UnknownOutcome $answer)))
      ((cons $x $rest) (if (== $x $answer) $i (pt:outcome $answer $rest (+ $i 1)))))))

(= (pt:next $world $byte) (% (+ (* 33 $world) $byte) 18446744073709551616))
(= (pt:event $name $boolean ($bits $used $world $trace))
   (let* (($reply (if $boolean (% $bits 2) 2))
          ($bytes (str:byte-values $name))
          ($hashed (foldl-atom $bytes $world $acc $byte (pt:next $acc $byte)))
          ($event (format-args "{}:{}" ($name $reply)))
          ($tail (if $boolean (floor-math (/ $bits 2)) $bits))
          ($count (if $boolean (+ $used 1) $used)))
     ($reply ($tail $count (pt:next $hashed $reply) (append $trace ($event))))))

(= (pt:native $program $opcode $id)
   (let* (($table (index-atom $program (if (== $opcode Call) 3 4)))
          (($record) (filter-atom (cdr-atom $table) $r (== (index-atom $r 1) $id)))
          ($field (case $opcode ((Call 2) (Acquire 2) (Release 3) (Transfer 4)
                                 ($_ (ct:fail (UnknownOpcode $opcode)))))))
     (str:symbol->string (index-atom $record $field))))

(= (pt:repeat $program $n $body $next $state $budget)
   (if (== $n 0) (pt:step $program $next $state $budget)
       (case (pt:step $program $body $state $budget)
          (((Again $updated) (pt:repeat $program (- $n 1) $body $next $updated $budget))
           ($stopped $stopped)))))
(= (pt:step $program $code $state $budget)
   (case $code
     (((Return $answer) (Stopped $answer $state))
      ((Continue) (Again $state))
      ((Loop $limit $body $next)
       (let $n (if (== $limit (Limit budget)) $budget $limit)
          (pt:repeat $program $n $body $next $state $budget)))
      (($kind $id $yes $no)
       (let* (($_ (ct:require (ct:member $kind (Call Acquire)) (BadTest $code)))
              (($reply $s) (pt:event (pt:native $program $kind $id) true $state)))
          (pt:step $program (if (== $reply 1) $yes $no) $s $budget)))
      (($op $key $continuation)
       (let* (($_ (ct:require (ct:member $op (Release Transfer)) (BadCleanup $code)))
              (($_ignored $s) (pt:event (pt:native $program $op $key) false $state)))
          (pt:step $program $continuation $s $budget)))
      ($_ (ct:fail (BadBody $code))))))

(= (pt:trace $program $bits $budget)
   (let* (($body (pt:get $program (6 1)))
          ((Stopped $answer ($_tail $n $world $events)) (pt:step $program $body ($bits 0 17 ()) $budget))
          ($code (pt:outcome $answer (pt:outcomes) 0)))
     (format-args "{} {} {} {}" ($code $n $world (str:join " " $events)))))

; Count the full Boolean reply vector, including unused suffix bits.
(= (pt:width $body)
   (case $body
     (((Return $_) 1)
      (($_kind $_id $yes $no)
       (let* (($a (pt:width $yes)) ($b (pt:width $no))) (* 2 (if (> $a $b) $a $b))))
      (($_action $_key $next) (pt:width $next))
      ($_ (ct:fail (ExpectedFiniteTree $body))))))

(= (pt:used $program $body)
   (case $body
     (((Return $_) ())
      ((cons $kind (cons $name $children))
       (foldl-atom $children ((pt:native $program $kind $name)) $seen $child
          (append $seen (pt:used $program $child)))))))
(= (pt:wrappers $program)
   (let* (($used (pt:used $program (pt:get $program (6 1))))
          ($hooks (map-atom (cdr-atom (index-atom $program 3)) $r ((index-atom $r 2) true)))
          ($all (foldl-atom (cdr-atom (index-atom $program 4)) $hooks $more $res
                    (append $more (((index-atom $res 2) true) ((index-atom $res 3) false)
                                   ((index-atom $res 4) false)))))
          ($needed (filter-atom $all $row (ct:member (str:symbol->string (car-atom $row)) $used))))
     (str:join "\n" (map-atom $needed $row
       (let* ((($symbol $test) $row) ($fn (str:symbol->string $symbol)))
         (str:join "" ("static inline " (if $test "bool " "void ") $fn "(@context@ *s) { "
                       (if $test "return " "(void)") "event(s, \"" $fn "\", "
                       (if $test "true" "false") "); }")))))))

(= (pt:include $header) (str:join "" ("#include \"" $header "\"")))
(= (pt:harness $name $program $header)
   (let* (($context (str:symbol->string (pt:get $program (2 1))))
          ($source (str:join "\n"
              ("#include <stdbool.h>" "#include <stdint.h>" "#include <stdio.h>" "#include <stdlib.h>"
               "typedef struct @context@ { unsigned bits, used; uint64_t world; char trace[4096]; size_t len; } @context@;"
               "static inline bool event(@context@ *s, const char *name, bool boolean) {"
               "  unsigned reply = boolean ? (s->bits >> s->used++) & 1u : 2u;"
               "  for (const unsigned char *p = (const unsigned char *)name; *p; ++p) s->world = s->world * 33 + *p;"
               "  s->world = s->world * 33 + reply;"
               "  int count = snprintf(s->trace+s->len, sizeof(s->trace)-s->len, \"%s%s:%u\", s->len ? \" \" : \"\", name, reply);"
               "  if (count < 0 || (size_t)count >= sizeof(s->trace)-s->len) abort();"
               "  s->len += (size_t)count; return reply != 0;" "}"
               (pt:wrappers $program) (pt:include $header)
               "int main(int argc, char **argv) {"
               "  if (argc != 2) return 2;"
               "  @context@ s = {.bits=(unsigned)strtoul(argv[1], NULL, 10), .world=17};"
               (str:join "" ("  unsigned result = " $name "(&s);"))
               "  printf(\"%u %u %llu %s\\n\", result, s.used, (unsigned long long)s.world, s.trace);"
               "  return 0;" "}" ""))))
     (ct:replace $source "@context@" $context)))
