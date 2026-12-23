; Rules that wait.  A transform says what a firing takes, reads and makes;
; these forms say when it is to happen.  FIRING is a transform, or a choice
; among several, (choose FIRING ...), and either may be quoted.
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
;   (waiting SPACE)     The rules that wait at SPACE, as a space: match and
;                       get-atoms list them, remove-atom cancels one, and
;                       add-atom leaves one.
;
; A rule waits at the space its first transform names, but is never one of the
; atoms of that space.  It needs no thread, and costs nothing until something
; comes or goes that may matter to it.  Its firing takes it from the list in the
; same step in which it takes its atoms, so an answer and a cancellation can
; never both win, and what it makes and what follows happen once.  Nothing of an
; alternative that is not chosen is ever evaluated.
;
; Rules that can fire do so when the current top-level expression is done, those
; that could first, first.  What follows from a rule's firing is evaluated then;
; its answers are nobody's.  A program ends when none can fire any more, and what
; still waits then can be listed.
;
; Import the library to use these names: !(import! &self (library waiting)).

(: await (-> Atom %Undefined%))
(: whenever (-> Atom %Undefined%))
(: else (-> Atom Atom %Undefined%))
(: waiting (-> Atom SpaceType))
