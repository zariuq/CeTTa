; Rules that wait.  A transform says what a firing takes, reads and makes;
; these forms say when it is to happen.  FIRING is a transform, or a choice
; among several, (choose FIRING ...), and either may be quoted, so a function can
; make one: (= (on $kind $space) (quote (transform $space (take ($kind $x)) $x))).
;
;   (await FIRING)      One firing: now if it can happen, or else as soon as it
;                       can.  Answers what the firing answers, or () where it is
;                       left waiting.
;   (whenever FIRING)   A firing each time it can happen, for as long as the
;                       rule is there.  Answers ().
;   (choose FIRING ...) One firing, now: of the first of the alternatives, in
;                       the order they are written, that can happen.  Answers
;                       nothing where none can.
;   (else FIRING BODY)  The same, or else BODY.
;   (par PROCESS ...)   Each PROCESS by itself, side by side with the others.
;                       Answers ().
;   (waiting SPACE)     The rules that wait at SPACE, as a space: match and
;                       get-atoms list them, remove-atom cancels one, and
;                       add-atom leaves one.
;
; A rule waits at the space its first transform names, but is never one of the
; atoms of that space; where the name is given another space, it goes there.  It
; needs no thread, and costs nothing until something comes or goes that may matter
; to it.  Its firing takes it from the list in the same step in which it takes its
; atoms, so an answer and a cancellation can never both win, and what it makes and
; what follows happen once.  Nothing of an alternative that is not chosen is ever
; evaluated.
;
; A rule that add-atom puts into a list stays in that one, whatever space it waits
; at.  So rules can be kept together, and cancelled in one step:
;
;   (add-atom (waiting &team) (await (transform &q (take (reply $x)) (got $x))))
;   (transform (waiting &team) (take $rule) gone)
;
; A rule that stays and takes nothing would find the same for ever.  So it fires
; once for each choice of the atoms it reads, two that are equal being two, and
; again when what it had found has ended and holds once more.  With
;
;   (whenever (transform &net (, (read (server $s)) (absent (alive $s)))
;                        (alert $s)))
;
; there is one alert each time a server goes down.  What a question (let P E) in it
; answers is no part of the choice, so a value that is another each time, as the
; hour is, fires nothing.  A collection, or (all ...), counts by what it finds.  Of
; what follows (once ...) any is enough: which it was does not count.
;
; Rules that can fire do so when the current top-level expression is done, or when
; the program waits for somebody to write.  Who has waited longest goes first, and a
; rule that was asked in vain has still waited.
; What follows from a rule's firing is evaluated then; its answers are nobody's.  A
; program ends when none can fire any more, and what still waits then can be listed.
;
; A process is a rule that waits for nothing: (par P) leaves
; (await (transform &self () P)) in (waiting &self), so what has not begun can be
; listed and cancelled there.  Its answers are nobody's either; what it finds for
; somebody it makes an atom of, and a rule can join several:
;
;   (par (let $x (work 1) (add-atom &r (left $x)))
;        (let $y (work 2) (add-atom &r (right $y))))
;   (await (transform &r (, (take (left $x)) (take (right $y))) (both $x $y)))
;
; In a transform (waiting SPACE) is a space like any other.  So a firing can cancel
; a rule, one of two that are equal, or leave one, together with whatever else it
; takes and makes:
;
;   (transform &q (, (take (stop $n)) (take (waiting &q) (await $firing)))
;                 (stopped $n))
;
; A rule is code: where HE evaluates an instance, as match does, a rule in it is left
; again.  To look at rules there use get-atoms, or (quote $rule).
;
; Import the library to use these names: !(import! &self waiting).  It brings
; transform with it.

(: await (-> Atom %Undefined%))
(: whenever (-> Atom %Undefined%))
(: else (-> Atom Atom %Undefined%))
(: waiting (-> Atom SpaceType))
(: transform (-> Atom Atom Atom %Undefined%))
(: transform (-> Atom Atom Atom Atom %Undefined%))
