/* lean_ndjson_facts.h - Shared strict RFC-8259 streaming lean4export NDJSON v3.1.0
 * decoder producing tcalc_ref terms matching TCalcSpec.LeanRules.Encoding 1-for-1.
 *
 * Trusted boundary: this module ONLY parses JSON syntax into structural tcalc
 * terms and emits declaration fact records; it performs ZERO typing, reduction,
 * conversion, level comparison, or declaration validation.
 */
#ifndef LEAN_NDJSON_FACTS_H
#define LEAN_NDJSON_FACTS_H

#include "../tcalc_ref.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef enum {
  ND_OK = 0,
  ND_REJECTED = 1, /* malformed JSON, invalid UTF-8, duplicate key/idx, dangling ref */
  ND_DECLINED = 2, /* unsupported format major version or unknown construct */
  ND_IO_ERROR = 3
} nd_status;

typedef struct {
  uint32_t h[8];
  uint8_t  buf[64];
  uint32_t buf_len;
  uint64_t total_len;
} nd_sha256;

void nd_sha256_init(nd_sha256 *s);
void nd_sha256_update(nd_sha256 *s, const uint8_t *data, size_t len);
void nd_sha256_final_hex(const nd_sha256 *s, char out[65]);

typedef struct {
  tr_term  fact;       /* (decl_axiom ...), (decl_def ...), (decl_thm ...), etc. */
  tr_term  lead_name;  /* encoded lead KName term */
  char    *lead_str;   /* human-readable dotted name (for --root / --explain) */
  uint64_t type_hash;  /* structural alpha-hash of lead type (for --explain) */
  uint64_t val_hash;   /* structural alpha-hash of lead proof/value (0 if none) */
  bool     has_val;
  char     kind[16];   /* "axiom", "def", "thm", "opaque", "quot", "inductive" */
} nd_decl_fact;

typedef struct {
  nd_decl_fact *items;
  size_t        count;
  size_t        cap;
  char          input_sha256[65];
  char          format_ver[32];
  bool          has_meta;
  size_t        lines_read;
  size_t        names_count;
  size_t        levels_count;
  size_t        exprs_count;
} nd_decoded_stream;

void nd_decoded_stream_free(nd_decoded_stream *ds);

/* Decode a lean4export NDJSON v3.1.0 file into tcalc_ref terms matching
 * TCalcSpec.LeanRules.Encoding 1-for-1. */
nd_status nd_decode_file(tr_ctx *ctx, const char *path,
                         nd_decoded_stream *out,
                         char *err_buf, size_t err_cap);

nd_status nd_decode_buffer(tr_ctx *ctx, const char *data, size_t len,
                           nd_decoded_stream *out,
                           char *err_buf, size_t err_cap);

/* Encode a dotted Lean name string (respecting «...» guillemet components) into
 * its canonical TCalcSpec.LeanRules.Encoding `encName` tr_term. */
tr_term nd_encode_dotted_name(tr_ctx *ctx, const char *name);

/* Encode an arbitrary-precision decimal string into canonical binary Nat
 * (`bn_z`, `(bn_0 ...)`, `(bn_1 ...)`). Returns TR_NONE on malformed input. */
tr_term nd_encode_decimal_bn(tr_ctx *ctx, const char *dec, size_t len);
tr_term nd_encode_u64_bn(tr_ctx *ctx, uint64_t v);

/* Round-trip control: decode canonical `bn` back to decimal string (caller frees)
 * and format an `encName` tr_term back to dotted string (caller frees). */
char *nd_format_name_term(const tr_ctx *ctx, tr_term nm_term);
uint64_t nd_expr_alpha_hash(const tr_ctx *ctx, tr_term expr_term);

#endif /* LEAN_NDJSON_FACTS_H */
