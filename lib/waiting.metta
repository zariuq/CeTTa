; Transforms that wait.  A transform says what one firing takes, reads and makes.  These
; forms say when it is to happen.  FIRING is a transform, or a choice among several,
; (choose FIRING ...), and either may be quoted, so a function can make one:
; (= (on $kind $space) (quote (transform $space (take ($kind $x)) $x))).
;
;   (await FIRING)      Fires once, as soon as it can.  Answers () at once.
;   (whenever FIRING)   Fires each time it can, for as long as it is there.  Answers ()
;                       at once.
;   (choose FIRING ...) One firing, now: of the first of the alternatives, in the order
;                       they are written, that can fire.  Answers what that firing
;                       answers, and nothing where none can.
;   (else FIRING BODY)  The same, or else BODY.
;   (par PROCESS ...)   Each PROCESS by itself.  Answers ().
;   (waiting SPACE)     The transforms that wait at SPACE, as a space: match and
;                       get-atoms list them, a take or remove-atom cancels them, and
;                       add-atom leaves one.
;
; A transform by itself fires now, on all that fits, and hands on what follows from each
; firing.  What await and whenever leave fires in a turn of its own, also where it could
; have fired at once, and nobody gets the answers of what follows then.  So a program
; never has to ask whether something was there already: let what follows add an atom,
; print or send, and it is the same now and later.
;
; A transform waits at the space that it names first, but it is none of the atoms of that
; space; where the name is given another space, it goes there.  It needs no thread, and
; costs nothing until something comes or goes that may matter to it.  Its firing takes it
; from the list in the same step in which it takes its atoms, so an answer and a
; cancellation can never both win, and what it makes and what follows happen once.  What
; would have followed from an alternative that is not chosen is never evaluated; a let in
; it may have been.
;
; One that add-atom puts into a list stays in that one, whatever space it names.  So
; several can be kept together, and cancelled in one step:
;
;   (add-atom (waiting &team) (await (transform &q (take (reply $x)) (got $x))))
;   (transform (waiting &team) (all (take $each)) gone)
;
; A whenever that takes nothing would find the same for ever.  So it fires once for each
; choice of the atoms it reads, two that are equal being two, and again when what it had
; found has ended and holds once more.  With
;
;   (whenever (transform &net (, (read (server $s)) (absent (alive $s)))
;                        (alert $s)))
;
; there is one alert each time a server goes down.  What a (let P E) in it finds is no
; part of the choice, so a value that is another each time, as the hour is, fires nothing.
; A collection, or (all ...), counts by what it finds.  Of what follows (once ...) any is
; enough: which it was does not count.
;
; What can fire does so when the current top-level expression is done.  Who has waited
; longest goes first, and one that has looked in vain has still waited.  A program ends
; when none can fire any more, and what still waits then can be listed.
;
; A process is a transform that waits for nothing: (par P) leaves
; (await (transform &self () P)) in (waiting &self), so what has not begun can be
; listed and cancelled there.  What it finds for somebody it makes an atom of, and
; another can join several:
;
;   (par (let $x (work 1) (add-atom &r (left $x)))
;        (let $y (work 2) (add-atom &r (right $y))))
;   (await (transform &r (, (take (left $x)) (take (right $y))) (both $x $y)))
;
; In a transform (waiting SPACE) is a space like any other.  So a firing can cancel one
; that waits, one of two that are equal, or leave one, together with whatever else it
; takes and makes:
;
;   (transform &q (, (take (stop $n)) (take (waiting &q) (await $firing)))
;                 (stopped $n))
;
; What waits is code: where HE evaluates an answer, a transform in it is left again.  To
; look at them there answer (quote $each).
;
; Import the library to use these names: !(import! &self waiting).  It brings
; transform with it.

(: await (-> Atom %Undefined%))
(: whenever (-> Atom %Undefined%))
(: else (-> Atom Atom %Undefined%))
(: waiting (-> Atom SpaceType))
(: transform (-> Atom Atom Atom %Undefined%))
(: transform (-> Atom Atom Atom Atom %Undefined%))
