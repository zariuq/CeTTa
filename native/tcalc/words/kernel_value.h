/* A kernel of region words as a value of a program. It is compiled and loaded
 * once and runs as often as it is asked. */
#ifndef TCALC_WORDS_KERNEL_VALUE_H
#define TCALC_WORDS_KERNEL_VALUE_H
#include "call_outcome.h"
#include "space.h"

/* TEXT is a program whose atom is one closed Kernel: a sealed value that no program
 * can open. KINDS is a list of names. The first says how it stops: Turns, when the frame
 * then has the arguments for another turn, or Whole, when only a call from the beginning
 * makes sense. Then comes the kind of the answer, and that of each argument: Whole, a
 * signed word, or Term, the word of a term (src/prepared_pure_native.h). NULL with the
 * reason in ERROR. */
Atom *cetta_word_kernel(Arena *a, const char *text, size_t length, const Atom *kinds, char *error, size_t capacity);

/* The word of a term that is a name, a truth value or a number of 63 bits, as a
 * number. NULL for any other term. */
Atom *cetta_term_word(Arena *a, const Atom *term);

/* One call. The region "frame" has the arguments in its first words, and zero in
 * the others. What a run says:
 *   0  the result stands in the first word of the frame;
 *   1  its allowance is used up: it goes on from the frame;
 *   2, or OVERFLOW: a turn needs what these words have no meaning for;
 *   3  the heap has no room for a new record: it begins again in a larger one.
 * The region "heap" has the expressions among the arguments, and those that the program
 * makes; "end" has one word, the end of them. The region "stack" is empty and grows with
 * the run.
 * The answer is (Answer VALUE); or (Rest (VALUE ...)), the arguments with which the
 * language is to go on; or (Turn (VALUE ...)), when so much was done here that it is worth
 * coming back after one turn there. A call comes back as it is when an argument that has
 * to be a whole number is no signed word, when a term has a variable in it, and when the
 * steps of the evaluation are counted: the language counts its own. False with a reason in
 * ERROR when VALUE is no kernel or the arguments do not fit. */
bool cetta_word_kernel_call(Arena *a, Space *space, const Atom *value, const Atom *arguments, CettaCallOutcome *out,
                            char *error, size_t capacity);

/* Somebody has looked at the program in SPACE and says whether the kernel, whose calls the
 * one equation of FUNCTION makes, still stands for the equations it was made of. From then
 * on a call after another equation or declaration has come or gone is answered (Stale (VALUE
 * ...) SINCE): it is time to look again, and SINCE is what to say with it. If the program
 * has changed since then nothing is noted. When changes come often it is not looked at after
 * each of them; then, and for a kernel that does not hold, the language goes on, for the
 * rest of the call as long as FUNCTION has no other equation, and else for a turn. A kernel
 * of which nobody has said anything is always run. */
bool cetta_word_kernel_holds(Space *space, const Atom *value, const Atom *function, bool holds, const Atom *since,
                             char *error, size_t capacity);

#endif
