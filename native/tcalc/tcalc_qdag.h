#ifndef CETTA_TCALC_QDAG_H
#define CETTA_TCALC_QDAG_H

#include "tcalc_core.h"

/* TCTERM01 uses the frame and reference encodings in native/mam.
 * Header version 2, no flags, policy zero. Two sorts hold the value
 * and its optional spelling, in that order. Each nonempty sort ends
 * with one root on its stack and an empty bank. The header records the
 * exact stack and slot peaks. The trailer counts all instructions.
 *
 * A constructor pops its fields, last first, and pushes the result.
 * Adding 80 hex to its opcode also saves it in the lowest free slot.
 * A reference pushes a value from the bank, releasing its slot on TAKE.
 * N is minimal unsigned LEB128 below 2^63, with counts and indices
 * restricted to uint32. B is a byte count followed by that many bytes.
 * R is a bank reference, the slot doubled plus one on its last use.
 *
 *   01 B     symbol                  07       abstraction, one body
 *   02 B     string                  08 N     bound index, zero innermost
 *   03 N     integer N               09 N     application, N >= 1 fields
 *   04 N     integer -1-N            0A       quotation, one field
 *   05 B     canonical big integer   0B       activation, one field
 *   06 N     tuple of N fields       0C R     reference
 *
 *   10 B N   occurrence label (possibly empty) and N spelling ports
 *   11       absent spelling at one port
 *   12 R     reference to a spelling
 *
 * Only constructors may be saved. Big integers are signed decimal
 * outside int64. Spelling ports include position zero of binding forms,
 * as in tc_spell. A spelling never determines the binding structure.
 * The writer plans at most UINT32_MAX instructions per sort. A reader
 * buffers one framed payload and stages its native DAG before transfer.
 * Both banks and stacks grow on actual use, up to CETTA_QDAG_MAX_LIVE. */

/* Transport one closed Transform value between ordinary native term pools.
 * The file holds one QDAG0001 stream with profile TCTERM01. It carries no
 * authority. A proof is a value to submit to its checker like any other.
 * There is no recording work in exploration. For an answer occurrence,
 * pass its selected field and matching spelling tree (zero omits labels).
 * The closure check can fill the source pool's binder cache.
 *
 * The caller owns both streams. Discard partial output on false. The reader
 * requires EOF after the trailer and returns zero on failure. No malformed
 * stream is installed in the target. On success *occurrence (if requested)
 * belongs to the target, independently of any spelling of an equal term.
 * As for TcTransfer, use ordinary pools without packed digits, compiled
 * marks or overlay storage, and a destination without normalization laws. */
bool tc_qdag_write(TcTerms *source, TcTerm root, TcSpelling occurrence, FILE *out);
TcTerm tc_qdag_read(TcTerms *target, FILE *in, TcSpelling *occurrence);

#endif
