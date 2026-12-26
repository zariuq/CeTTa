; The compact form of an export says the same as its lines.
;
;   cetta --no-results --lang petta tests/lean/check_compact.metta CETTA [EXPORT or DIRECTORY ...]
;
; CETTA is the checker to be tested. native/lean/lean_qdag.h describes the compact form, and compact/compact_form.metta
; is a second reader of it, which has nothing from the one in C. This is asked of them:
;
;   - What the checker writes for an export are the records of its lines, in their order. It gives the same answer to
;     both forms, and the compact form of a compact file is that file.
;   - A damaged file is refused: every cut, every changed byte.
;   - What a file says wrongly about the later use of a theorem does not make a wrong answer.
;   - Damage below the hashes makes another document. Both readers take it for the same records, or both refuse it, or
;     both decline it.
;
; The exports are those beside this file and two in compact/, one with a record of each other kind and one with a
; theorem whose proof is needed later. Further ones can be named behind CETTA. The exit status is 1 if something is not
; as it should be.
!(import! &self system)
!(import! &self fs)
!(import! &self proc)
!(import! &self "compact/compact_form.metta")

!(bind! &cetta (new-state ""))
; The directory for the files that are made here. It goes away with the test.
!(bind! &made (new-state ""))
(= (made $name) (text ((get-state &made) "/" $name)))
; What is looked at just now, for the message.
!(bind! &step (new-state Start))
(= (step $what) (change-state! &step $what))
(= (expect $holds $seen) (if $holds true (fail $seen)))
(= (fail $seen)
   (let* (($step (get-state &step)) ($_said (println! (FAIL (shown $step) $seen))) ($_gone (remove-made)))
     (system:exit 1)))
(= (shown $step)
   (case $step (((Document $n $payload) (let $_bytes (println! (str:byte-values $payload)) (Document $n))) ($_ $step))))
; These texts and numbers as one text.
(= (text $parts) (str:join "" (map-atom $parts $p (if (== (get-type $p) Number) (str:number->string $p) $p))))
(= (joined $lists) (foldl-atom $lists () $all $l (append $all $l)))
(= (sum-of $numbers) (foldl-atom $numbers 0 $a $b (+ $a $b)))
(= (names-in $directory)
   (let* (($open (fs:open-directory $directory)) ($names (names-from $open)) ($_closed (fs:close $open)))
     (msort $names)))
(= (names-from $open)
   (case (fs:next-entry $open)
     (((fs:entry $name $_kind $_index) (let $more (names-from $open) (cons $name $more))) ($_ ()))))
(= (remove-made)
   (let* (($names (names-in (get-state &made))) ($_files (map-atom $names $n (fs:remove (made $n)))))
     (fs:remove-directory (get-state &made))))

; ---- What the checker answers: (STATUS TEXT). It has to end by itself, and nothing in the text may be a report about
; the C program.
(= (check $path) ("--profile" "open" $path))
(= (emit $target $source) ("--emit-leanb" $target $source))
(= (started $options $input)
   (let* (($cetta (get-state &cetta)) ($command (append ($cetta "--lang" "lean") $options)))
     (proc:spawn $command $input)))
(= (finished $process) (let* (($result (proc:await $process)) ($_closed (proc:close $process))) (answer $result)))
(= (answer $result)
   (case $result
     (((proc:result (proc:exited $status) $_cause $out $errors $_capture)
       (let* (($reports (+ (str:find-index "Sanitizer" $errors) (str:find-index "runtime error" $errors)))
              ($_sound (expect (and (< $status 5) (== $reports -2)) $result)))
         ($status (str:concat $out $errors))))
      ($_ (fail $result)))))
(= (ask $options) (finished (started $options ())))
(= (ask-pipe $options $data) (finished (started $options ((stdin $data)))))
(= (status-of $answer) (let ($status $_text) $answer $status))
; The statuses for these files, each from a pipe, some at a time.
(= (statuses $files)
   (let ($now $later) (parted 16 $files)
     (if (== $now ()) ()
         (let* (($options (check "-")) ($running (map-atom $now $f (started $options ((stdin $f)))))
                ($here (map-atom $running $r (status-of (finished $r)))) ($others (statuses $later)))
           (append $here $others)))))
; The first N of a list, and the others.
(= (parted $n $list)
   (if (== $n 0) (() $list)
       (case $list
         (((cons $x $more) (let ($now $later) (parted (- $n 1) $more) ((cons $x $now) $later))) ($_ (() ()))))))

; ---- An export in both forms. It gives 1, or 0 if there is no compact form because the checker refuses or declines the
; export. For the exports beside this test OURS is true, and the form is kept for what follows: (Form PATH PAYLOAD
; RECORDS LIMITS ANSWER PLACES), where PLACES are the bytes that say whether a constant names a theorem.
!(bind! &forms (new-space))
(= (form $path) (match &forms (Form $path $p $n $l $a $t) (Form $path $p $n $l $a $t)))
(= (compare $ours $path)
   (let* (($_step (step (Export $path))) ($target (made "form.leanb")) (($status $said) (ask (emit $target $path)))
          ($answer (ask (check $path))))
     (if (== $status 0) (compare-form $ours $path $target $said $answer)
         (let $_none (expect (and (> (status-of $answer) 0) (not (fs:exists $target))) ($status $said $answer)) 0))))
(= (compare-form $ours $path $target $said $answer)
   (let* (($data (fs:read-text $target)) (($payload $n $limits) (compact:unframed $data))
          ($rows (compact:document $payload $n)) ($places (compact:theorems))
          ($lines (compact:of-lines $path))
          ($_records (if (== $rows $lines) true (fail (first-other $rows $lines))))
          ; The number of proof steps in a large document depends on the moment at which a term is forgotten.
          ($compact (ask (check $target))) ($accepted (== ((status-of $compact) (status-of $answer)) (0 0)))
          ($_answer (expect (or (== $compact $answer) (and (not $ours) $accepted)) ($answer $compact)))
          ($piped (ask-pipe (check "-") $data)) ($_pipe (expect (== $piped $compact) (Pipe $compact $piped)))
          ($again (made "again.leanb")) ($second (ask (emit $again $target)))
          ($_form (expect (and (== $second (0 $said)) (== (fs:read-text $again) $data)) (Again $second)))
          ($_gone (map-atom ($again $target) $f (fs:remove $f)))
          ($_kept (if $ours (add-atom &forms (Form $path $payload $n $limits $answer $places)) true)))
     1))
(= (first-other $rows $lines)
   (case ($rows $lines)
     ((((cons $a $more) (cons $b $others)) (if (== $a $b) (first-other $more $others) (Record $a Line $b)))
      ($_ OtherLength))))
; The exports in a directory and below it, and those that a name stands for.
(= (exports-in $directory)
   (let* (($walk (fs:walk-open $directory)) ($found (exports-from $walk)) ($_closed (fs:close $walk))) (msort $found)))
(= (exports-from $walk)
   (case (fs:walk-next $walk follow ())
     (((fs:walk-entry $path $_relative $name $_kind $_index)
       (let $more (exports-from $walk) (if (str:ends-with $name ".ndjson") (cons $path $more) $more)))
      ((fs:end $_count) ()) ($failed (fail $failed)))))
(= (named $path)
   (case (fs:metadata $path follow)
     (((fs:info directory $_size $_identity) (exports-in $path)) ((fs:info regular $_size $_identity) ($path))
      ($failed (fail $failed)))))

; Where the frames end does not matter, and neither do generous limits in the header.
(= (other-frames (Form $_path $payload $n $limits $answer $_places))
   (let* (($five (compact:framed $payload $n ((size 5) (limits $limits)))) ($read (compact:unframed $five))
          ($_same (expect (== $read ($payload $n $limits)) $read)) ($more (map-atom $limits $l (+ $l 1))))
     (map-atom (((size 1) (limits $limits)) ((size 2) (limits $limits)) ((size 7) (limits $limits))
                ((size 64) (limits $limits)) ((limits $more)) ()) $options
       (let $said (ask-pipe (check "-") (compact:framed $payload $n $options))
         (expect (== $said $answer) ($options $said))))))

; The checker forgets the proof of a theorem if the file says that no constant names it. If the proof is NEEDED after
; all, it cannot decide. Otherwise its answer is the same, whatever the file says.
(= (other-uses $needed $path)
   (case (collapse (form $path))
     ((((Form $_path $payload $n $limits $answer $places))
       (map-atom (if (== $places ()) () (0 1)) $named
         (let* (($_step (step (Uses $path $named)))
                ($changed (foldl-atom $places $payload $p $at (replaced $p $at $named)))
                (($status $text) (ask-pipe (check "-") (compact:framed $changed $n ((limits $limits))))))
           (expect (if (and $needed (== $named 0)) (== $status 2) (== ($status $text) $answer)) ($status $text)))))
      ($_ NoForm))))
; The text with this piece, a byte or a text, in the place of one byte.
(= (replaced $text $at $piece)
   (let* (($before (str:byte-slice $text 0 $at)) ($behind (str:byte-slice $text (+ $at 1) (str:byte-length $text)))
          ($new (if (== (get-type $piece) Number) (str:from-bytes ($piece)) $piece)))
     (str:join "" ($before $new $behind))))

; ---- What waits for a late use survives while the checker forgets old proofs. The first name and what it stands on
; are used again behind 400 theorems, each of which has a proof with a thousand steps of its own.
(= (late-uses)
   (let* (($first (json-lines "{'meta':{'format':{'version':'3.1.0'}}}
{'in':1,'str':{'pre':0,'str':'late'}}
{'in':2,'str':{'pre':0,'str':'v'}}
{'in':3,'str':{'pre':0,'str':'d'}}
{'in':4,'str':{'pre':0,'str':'e'}}
{'in':5,'str':{'pre':0,'str':'A'}}
{'in':6,'str':{'pre':0,'str':'a'}}
{'in':7,'str':{'pre':0,'str':'f'}}
{'in':8,'str':{'pre':0,'str':'g'}}
{'in':9,'str':{'pre':0,'str':'x'}}
{'il':1,'param':2}
{'il':2,'succ':1}
{'il':3,'succ':2}
{'ie':0,'sort':2}
{'ie':1,'sort':0}
{'axiom':{'name':5,'levelParams':[],'type':1,'isUnsafe':false}}
{'ie':2,'const':{'name':5,'us':[]}}
{'ie':3,'forallE':{'name':9,'type':2,'body':2,'binderInfo':'default'}}
{'axiom':{'name':6,'levelParams':[],'type':2,'isUnsafe':false}}
{'axiom':{'name':7,'levelParams':[],'type':3,'isUnsafe':false}}
{'axiom':{'name':8,'levelParams':[],'type':3,'isUnsafe':false}}
{'ie':4,'const':{'name':6,'us':[]}}
{'ie':5,'const':{'name':7,'us':[]}}
{'ie':6,'const':{'name':8,'us':[]}}
{'ie':7,'bvar':0}
{'ie':8,'lam':{'name':9,'type':2,'body':7,'binderInfo':'default'}}
"))
          ($theorems (long-theorems 0))
          ($last (json-lines "{'in':410,'str':{'pre':0,'str':'late'}}
{'axiom':{'name':1,'levelParams':[2],'type':0,'isUnsafe':false}}
{'ie':400009,'const':{'name':410,'us':[1]}}
{'ie':400010,'sort':3}
{'def':{'name':3,'levelParams':[2],'type':0,'value':400009,'all':[3],'hints':'opaque','safety':'safe'}}
{'def':{'name':4,'levelParams':[2],'type':400010,'value':0,'all':[4],'hints':'opaque','safety':'safe'}}
{'ie':400011,'app':{'fn':8,'arg':4}}
{'thm':{'name':9,'levelParams':[],'type':2,'value':400011,'all':[9]}}
")))
     (str:join "" (append (cons $first $theorems) ($last)))))
(= (json-lines $text) (str:join "\"" (str:split "'" $text)))
; The theorem number I is A.I, and its proof is f and g, a thousand times, on a. The innermost of them are the digits of
; I, so no two theorems have a step in common.
(= (long-theorems $i)
   (if (== $i 400) ()
       (let* (($name (+ 10 $i)) ($end (+ 1008 (* 1000 $i))) ($steps (applications (- $end 999) "4" $i 1000))
              ($head (json-lines (text ("{'in':" $name ",'num':{'pre':5,'i':" $i "}}\n"))))
              ($theorem (json-lines (text ("{'thm':{'name':" $name ",'levelParams':[],'type':2,'value':" $end
                                           ",'all':[" $name "]}}\n"))))
              ($one (str:join "" (append (cons $head $steps) ($theorem)))) ($more (long-theorems (+ $i 1))))
         (cons $one $more))))
(= (applications $number $argument $digits $k)
   (if (== $k 0) ()
       (let* (($name (str:number->string $number)) ($function (if (== (% $digits 2) 0) "5" "6"))
              ($line (str:join "" ("{\"ie\":" $name ",\"app\":{\"fn\":" $function ",\"arg\":" $argument "}}\n")))
              ($more (applications (+ $number 1) $name (integer:shift-right $digits 1) (- $k 1))))
         (cons $line $more))))
(= (compare-mdata)
   (let* (($_step (step MData))
          ($path (made "mdata.ndjson"))
          ($lines (json-lines "{'meta':{'format':{'version':'3.1.0'}}}
{'in':1,'str':{'pre':0,'str':'P'}}
{'in':2,'str':{'pre':0,'str':'hp'}}
{'in':3,'str':{'pre':0,'str':'x'}}
{'in':4,'str':{'pre':0,'str':'idP'}}
{'in':5,'str':{'pre':0,'str':'useM'}}
{'ie':0,'sort':0}
{'axiom':{'name':1,'levelParams':[],'type':0,'isUnsafe':false}}
{'ie':1,'const':{'name':1,'us':[]}}
{'axiom':{'name':2,'levelParams':[],'type':1,'isUnsafe':false}}
{'ie':2,'bvar':0}
{'ie':3,'forallE':{'name':3,'type':1,'body':1,'binderInfo':'default'}}
{'ie':4,'lam':{'name':3,'type':1,'body':2,'binderInfo':'default'}}
{'ie':5,'mdata':{'data':{'type':999,'ie':42,'k':[1,true,null,'v']},'expr':4}}
{'ie':6,'mdata':{'data':{},'expr':5}}
{'def':{'name':4,'levelParams':[],'type':3,'value':6,'hints':'abbrev','safety':'safe','all':[4]}}
{'ie':7,'const':{'name':4,'us':[]}}
{'ie':8,'mdata':{'data':{'name':999},'expr':7}}
{'ie':9,'const':{'name':2,'us':[]}}
{'ie':10,'mdata':{'data':{},'expr':9}}
{'ie':11,'mdata':{'data':{},'expr':1}}
{'ie':12,'app':{'fn':8,'arg':10}}
{'thm':{'name':5,'levelParams':[],'type':11,'value':12,'all':[5]}}
"))
          ($_written (fs:write $path $lines))
          ($count (compare false $path))
          ($_ok (expect (== $count 1) MDataCompare)))
     (fs:remove $path)))

(= (compare-late-uses)
   (let* (($_step (step LateUses)) ($lines (late-uses)) ($target (made "late.leanb"))
          (($status $said) (ask-pipe (emit $target "-") $lines)) ($_written (expect (== $status 0) ($status $said)))
          ($data (fs:read-text $target))
          ($answers ((ask-pipe (check "-") $lines) (ask (check $target)) (ask-pipe (check "-") $data)))
          ($_same (map-atom $answers $a (let ($code $text) $a
             (expect (and (== $code 0) (str:starts-with $text "(lean:accepted 408 ")) $a)))))
     (fs:remove $target)))

; ---- Damage that the hashes notice: every beginning of the file, and two changes of each byte. It gives the number of
; the files.
(= (noticed-damage (Form $_path $payload $n $limits $_answer $_places))
   (let* (($_step (step NoticedDamage)) ($whole (compact:framed $payload $n ((size 100) (limits $limits))))
          ($_right (expect (== (statuses ($whole)) (0)) Whole)) ($files (damaged $whole 0 (str:byte-length $whole)))
          ($_refused (map-atom (statuses $files) $s (expect (or (== $s 1) (== $s 2)) $s))))
     (size-atom $files)))
(= (damaged $whole $i $size)
   (if (== $i $size) ()
       (let* (($byte (compact:number-at $whole $i 1)) ($cut (str:byte-slice $whole 0 $i))
              ($low (replaced $whole $i (integer:xor $byte 1))) ($high (replaced $whole $i (integer:xor $byte 128)))
              ($more (damaged $whole (+ $i 1) $size)))
         (append ($cut $low $high) $more))))

; ---- Documents (PAYLOAD RECORDS) for both readers, some at a time. They take one for the same records, or give the
; same status. The checker has an answer, too, and it accepts nothing that they do not take. The statuses come back.
(= (both $documents)
   (let ($now $later) (parted 8 $documents)
     (if (== $now ()) ()
         (let* (($asked (map-atom $now $d (both-asked $d (fresh)))) ($here (map-atom $asked $a (both-compared $a)))
                ($others (both $later)))
           (append $here $others)))))
!(bind! &fresh (new-state 0))
(= (fresh) (let $n (+ (get-state &fresh) 1) (let $_ (change-state! &fresh $n) $n)))
(= (both-asked ($payload $n) $k)
   (let* (($source (made (text ($k ".leanb")))) ($target (made (text ($k ".again.leanb"))))
          ($_written (fs:write $source (compact:framed $payload $n ()))))
     (Asked $payload $n $source $target (started (emit $target $source) ()) (started (check $source) ()))))
(= (both-compared (Asked $payload $n $source $target $writer $checker))
   (let* (($_step (step (Document $n $payload))) ($rows (compact:document $payload $n))
          ($own (if (or (== $rows 1) (== $rows 2)) $rows 0))
          (($status $said) (finished $writer)) (($verdict $text) (finished $checker)) ($taken (== $status 0))
          ($_same (expect (and (== $status $own) (== (fs:exists $target) $taken)) (Status $own $status $said)))
          ($_records (if $taken (expect (== (compact:read (fs:read-text $target)) (compact:with-uses $rows)) Records)
                         true))
          ($_verdict (expect (and (< $verdict 3) (or $taken (> $verdict 0))) (Verdict $status $verdict $text)))
          ($_source (fs:remove $source)) ($_target (if $taken (fs:remove $target) true)))
     $status))

; Damage below the hashes: each byte goes away, or is another one, or has another one behind it. The first record stays,
; because it is not the business of the second reader which releases of Lean there are.
(= (documents (Form $_path $payload $n $_limits $_answer $_places))
   (let* (($_begun (compact:begin $payload)) ($_header (compact:record Header (compact:byte 255))))
     (documents-from $payload $n (get-state &compact:at) (str:byte-length $payload))))
(= (documents-from $payload $n $i $size)
   (if (== $i $size) ()
       (let* (($byte (compact:number-at $payload $i 1)) ($pair (str:from-bytes ($byte (random-byte))))
              ($pieces ("" (integer:and (+ $byte 1) 255) (integer:xor $byte 128) (random-byte) $pair))
              ($here (map-atom $pieces $p (let $changed (replaced $payload $i $p) ($changed $n))))
              ($more (documents-from $payload $n (+ $i 1) $size)))
         (append $here $more))))
; The same bytes at each run: the multiplier 16807 modulo the prime 2^31 - 1.
!(bind! &random (new-state 1))
(= (random-byte)
   (let* (($next (% (* (get-state &random) 16807) 2147483647)) ($_ (change-state! &random $next)))
     (integer:and (integer:shift-right $next 8) 255)))

; ---- Documents made by hand: lengths and counts that claim too much, references that lead nowhere, records out of
; their place. An item is a byte, (N NUMBER), (T TEXT) with its length, (Raw BYTES), Meta for a first record, Name for a
; name in slot 1, Sort for an expression in slot 0, or Family and Recursor for a type and a recursor in an inductive
; record, with this name and of this sort.
(= (payload $items) (str:join "" (map-atom $items $i (item $i))))
(= (item $i)
   (case $i
     (((N $n) (uleb $n)) ((T $text) (str:concat (uleb (str:byte-length $text)) $text))
      ((Raw $bytes) (str:from-bytes $bytes)) (Meta (payload (64 (T "3.1.0") 0))) (Name (payload (129 0 (T "a"))))
      (Sort (payload (136 0))) (Family (payload (0 0 0 0 2 0 0 1 2 0))) (Recursor (payload (0 0 0 0 0 2 0 0 1 2 0)))
      ($byte (str:from-bytes ($byte))))))
(= (uleb $n)
   (if (< $n 128) (str:from-bytes ($n))
       (str:concat (str:from-bytes ((integer:or (integer:and $n 127) 128))) (uleb (integer:shift-right $n 7)))))
; (RECORDS ITEMS). The first two are documents without a theorem.
(= (crafted) (
   (0 (0)) (1 (Meta 0)) (0 ()) (1 (Meta)) (1 (Meta 0 0)) (1 (Name 0)) (2 (Meta Meta 0))
   ; the right number of records, one less, and one more
   (2 (Meta Name 0)) (1 (Meta Name 0)) (3 (Meta Name 0))
   ; operations that there are not, or not yet
   (2 (Meta 128 0 1 97 0)) (2 (Meta 80 0)) (2 (Meta 160 0)) (2 (Meta 15 0)) (2 (Meta 159 0)) (2 (Meta 71 0))
   (2 (Meta 79 0))
   ; a name and a level on the stack, two names there that an application takes, and the last use of a slot that stays
   (2 (Meta 1 0 1 97 0)) (2 (Meta 3 0 0)) (4 (Meta 1 0 (T "a") 1 0 (T "b") 36 0)) (2 (Meta 129 1 1 97 0))
   (2 (Meta 132 1 0))
   ; nothing on the stack, and an expression left over there
   (2 (Meta 32 0)) (3 (Meta 60 32 0)) (2 (Meta 60 0)) (2 (Meta Sort 0))
   ; used behind the last use, in the right order, and from an empty slot
   (3 (Meta Sort 39 1 0 0)) (3 (Meta Sort 39 0 1 0)) (3 (Meta Sort 39 2 0 0))
   ; a slot that is given again
   (4 (Meta Name 130 3 5 130 2 6 0))
   ; an inductive record with a type and a recursor, without a recursor, and without a type
   (4 (Meta Sort Name 70 1 0 1 Family Recursor 0)) (4 (Meta Sort Name 70 1 0 0 Family 0))
   (4 (Meta Sort Name 70 0 0 1 Recursor 0))
   ; a type that says what its values may be used for, and one that says that it is reflexive, too
   (4 (Meta Sort Name 70 1 0 1 4 0 0 0 0 2 0 0 1 2 0 Recursor 0))
   (4 (Meta Sort Name 70 1 0 1 12 0 0 0 0 2 0 0 1 2 0 Recursor 0))
   ; a definition with a height, one that is an abbreviation, too, and one that is unsafe and partial
   (3 (Meta Sort 65 8 1 0 0 0 1 0 0)) (3 (Meta Sort 65 12 1 0 0 0 1 0 0)) (3 (Meta Sort 65 3 0 0 0 1 0 0))
   ; names that are no text, and one with a byte 0
   (2 (Meta 129 0 2 195 40 0)) (2 (Meta 129 0 3 237 160 128 0)) (2 (Meta 129 0 1 0 0))
   ; the number 2^63 in a name, in digits: as it is to be, one less, with a 0 in front, a negative number, no digits,
   ; and on the stack
   (2 (Meta 142 0 (T "9223372036854775808") 0)) (2 (Meta 142 0 (T "9223372036854775807") 0))
   (2 (Meta 142 0 (T "09223372036854775808") 0)) (2 (Meta 142 0 (T "-9223372036854775809") 0)) (2 (Meta 142 0 0 0))
   (2 (Meta 14 0 (T "9223372036854775808") 0))
   ; a number without digits and one with a sign, and a string that is no text
   (2 (Meta 139 0 0)) (2 (Meta 139 2 45 49 0)) (2 (Meta 140 2 192 128 0))
   ; another format, and a release with a byte 0, with a byte that is no text, and with both
   (1 (64 (T "3.9.9") 0 0)) (1 (64 (T "3.1.0") 1 0 0)) (1 (64 (T "3.1.0") 1 128 0)) (1 (64 (T "3.1.0") 2 128 0 0))))
(= (crafted-with $n) (
   (2 (Meta 129 0 $n 97 0)) (2 (Meta 140 $n 97 0)) (1 (64 $n 51)) (2 (Meta 130 0 $n 0)) (2 (Meta 135 $n 0))
   (2 (Meta 137 0 $n 0 0 0)) (2 (Meta 130 $n 0 0)) (3 (Meta Sort 38 $n 0)) (3 (Meta Sort 68 0 0 $n 0 0 0))
   (3 (Meta Sort 65 8 $n 0 0 1 0 0)) (2 (Meta 70 $n 1 1 0)) (2 (Meta 70 1 $n 1 0)) (2 (Meta 70 1 1 $n 0))))
(= (huge) ((N 2147483648) (N 4294967294) (N 4294967295) (N 4294967296) (N 4611686018427387904)
           (N 9223372036854775807) (Raw (255 255 255 255 255 255 255 255 255 1)) (Raw (129 0))))
(= (crafted-documents)
   (let $rows (append (crafted) (joined (map-atom (huge) $h (crafted-with $h))))
     (map-atom $rows $r (let* ((($n $items) $r) ($payload (payload $items))) ($payload $n)))))

; Files made by hand: these documents, which both readers get, too, and files of a right document whose trailer or whose
; limits are wrong. No limit is made 0, since that means none. It gives the number of the files.
(= (compare-crafted (Form $_path $payload $n $limits $_answer $_places))
   (let* (($documents (crafted-documents)) ($_both (both $documents)) ($_step (step CraftedFiles))
          ($crafted (map-atom $documents $d (let ($p $k) $d (compact:framed $p $k ()))))
          ($whole (compact:framed $payload $n ((limits $limits)))) ($_right (expect (== (statuses ($whole)) (0)) Whole))
          ($open (compact:framed $payload $n ((limits $limits) (trailer false)))) ($none (compact:packed 0 20))
          ($trailers ((compact:framed $payload (+ $n 1) ()) (compact:framed $payload (- $n 1) ()) $open
             (str:concat $open $none) (str:concat $whole (compact:packed 0 1)) (str:concat $whole $whole)))
          ($small (map-atom (2 3 4 5) $i (compact:framed $payload $n ((limits (one-less $limits $i))))))
          ($crafted-said (statuses $crafted)) ($bad-said (statuses (append $trailers $small)))
          ((cons $one (cons $two $_others)) $crafted-said)
          ($_two (expect (== ($one $two) (2 0)) ($one $two)))
          ($_bounded (map-atom $crafted-said $s (expect (< $s 3) $crafted-said)))
          ($_wrong (map-atom $bad-said $s (expect (or (== $s 1) (== $s 2)) $bad-said))) ($_header (step Header))
          ($options (((version 3) 2) ((flags 1) 2) ((flags 8) 2) ((flags 64) 2) ((policy 1) 2) ((profile "LEANB002") 2)
                     ((profile "another") 1) ((limits (0 0 0 0 0 0 0 0)) 1)))
          ($_options (map-atom $options $o
             (let* ((($option $status) $o) ($is (statuses ((compact:framed $payload $n ($option))))))
               (expect (== $is ($status)) ($option $is))))))
     (+ (+ (size-atom $crafted-said) (size-atom $bad-said)) (size-atom $options))))
(= (one-less (cons $limit $more) $i)
   (if (== $i 0) (let $_some (expect (> $limit 1) $limit) (cons (- $limit 1) $more))
       (let $others (one-less $more (- $i 1)) (cons $limit $others))))

; ---- A wrong record is reported while the pipe is still open.
(= (open-pipe)
   (let* (($_step (step OpenPipe)) ($data (compact:framed (payload (Meta 32)) 0 ((trailer false))))
          ($process (started ("-") ((mode stream) (max-bytes 65536) (timeout-ms 600000) (stdin $data))))
          (($status $text) (finished $process)))
     (expect (and (== $status 1) (>= (str:find-index "line 2" $text) 0)) ($status $text))))

; A file appears only when it is complete, and nothing else is left in its directory.
(= (complete-files $export)
   (let* (($_step (step CompleteFiles)) ($kept (made "kept.leanb")) ($_before (fs:write $kept "before"))
          ($lines (fs:read-text $export)) ($part (str:byte-slice $lines 0 (- (str:byte-length $lines) 9)))
          ($a (status-of (ask-pipe (emit $kept "-") $part)))
          ($_a (expect (and (== $a 1) (== (fs:read-text $kept) "before")) (Part $a)))
          ($b (status-of (ask (emit (made "other.ndjson") $export)))) ($_b (expect (== $b 3) (Name $b)))
          ($c (status-of (ask (emit (made "absent/kept.leanb") $export)))) ($_c (expect (== $c 3) (Directory $c)))
          ($_files (expect (== (names-in (get-state &made)) ("kept.leanb")) (names-in (get-state &made))))
          ($d (status-of (ask-pipe (emit $kept "-") $lines)))
          ($_d (expect (and (== $d 0) (== (status-of (ask (check $kept))) 0)) (All $d))))
     (expect (== (names-in (get-state &made)) ("kept.leanb")) (names-in (get-state &made)))))

; ---- All of it, for this checker and these further exports. It gives the last line.
(= (here $name) (str:concat (system:entry-directory) $name))
(= (main $cetta $further)
   (let* (($_cetta (change-state! &cetta $cetta)) ($tmp (system:getenv-or-default "TMPDIR" "/tmp"))
          ($_made (change-state! &made (text ($tmp "/check-compact-" (system:getpid)))))
          ($_directory (fs:make-directory (get-state &made) 448))
          ($kinds (here "/compact/every-kind.ndjson")) ($needed (here "/compact/needed-proof.ndjson"))
          ($empty (here "/empty_export/right.ndjson"))
          ($_three (map-atom ($kinds $needed $empty) $path (expect (== (compare true $path) 1) NoForm)))
          ($directories ("/statements/files" "/computed_kernel/files" "/axioms/files" "/metta_kernel/data"))
          ($own (joined (map-atom $directories $d (exports-in (here $d)))))
          ($exports (+ 3 (sum-of (map-atom $own $path (compare true $path)))))
          ($named (joined (map-atom $further $f (named $f))))
          ($others (sum-of (map-atom $named $path (compare false $path))))
          ($identity (here "/statements/files/identity.ndjson")) ($_frames (other-frames (form $identity)))
          ((Form $_p $_q $_n $_l $answer $_t) (form $needed)) ($_accepted (expect (== (status-of $answer) 0) $answer))
          ($_proof (other-uses true $needed)) ($_uses (map-atom $own $path (other-uses false $path)))
          ($_late (compare-late-uses)) ($_mdata (compare-mdata)) ($noticed (noticed-damage (form $identity)))
          ($three ($kinds $identity (here "/statements/files/small.ndjson")))
          ($damaged (map-atom $three $path (documents (form $path))))
          ($statuses (both (joined $damaged))) ($_step (step Statuses))
          ($_each (map-atom (0 1 2) $s (expect (not (== (collapse (let $s (superpose $statuses) $s)) ())) $s)))
          ($crafted (compare-crafted (form (here "/computed_kernel/files/conversion.ndjson")))) ($_pipe (open-pipe))
          ($_files (complete-files $identity)) ($_gone (remove-made)))
     (text ("PASS " (+ $exports $others) " exports, " $noticed " cuts and changed bytes, " (size-atom $statuses)
            " cases of damage below the hashes, " $crafted " crafted files\n"))))
!(case (collapse (let (cons $cetta $further) (map-atom (system:args) $a (str:concat $a "")) (main $cetta $further)))
   ((($pass) (system:write stdout $pass)) ($none (fail (NoAnswer $none)))))
