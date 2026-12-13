#ifndef TC_GUEST_H
#define TC_GUEST_H

#include <stddef.h>
#include <stdint.h>

#define TC_GUEST_ABI_VERSION 1u

typedef enum {
  TCG_OK, TCG_REFUSED, TCG_INCOMPLETE, TCG_UNAVAILABLE
} TcGuestStatus;

typedef enum {
  TCG_BUILD, TCG_INFER, TCG_DECLARE, TCG_INSPECT
} TcGuestAction;

/* Handle IDs are positive and meaningful only in their original session.
   TEXT holds arbitrary name bytes; TAG holds an operation or constructor
   label. NUMBER is never a capability. */
typedef enum {
  TCG_TYPE, TCG_TERM, TCG_CONTEXT, TCG_PROOF, TCG_PROPOSAL, TCG_RULE,
  TCG_NUMBER, TCG_TEXT, TCG_TAG
} TcGuestSort;

typedef enum {
  TCG_PROP, TCG_SET, TCG_TVAR, TCG_ARR, TCG_TPALL, TCG_DB, TCG_PRIM, TCG_APP,
  TCG_LAM, TCG_ALL, TCG_IMP, TCG_TAP, TCG_TLAM, TCG_TALL, TCG_EMPTY, TCG_BIND,
  TCG_ASSUME, TCG_TYPEBIND, TCG_HYP, TCG_KNOWN, TCG_PTMAP, TCG_PPFAP, TCG_PLAM,
  TCG_PTPAP, TCG_TPLAM, TCG_PUBLISH, TCG_DEFINE, TCG_CHECK, TCG_NAMED, TCG_NAME,
  TCG_CONCL, TCG_CTX, TCG_TYPEOF, TCG_NODE, TCG_SYMBOL, TCG_ARG, TCG_SUPPORT,
  TCG_STATS, TCG_PARENTS, TCG_RULE_NAME, TCG_TYPE_TERM, TCG_KIND, TCG_CONST, TCG_AP,
  TCG_PI, TCG_ULAM, TCG_EXTEND, TCG_PVAR, TCG_INFER_TERM, TCG_APPLY, TCG_ABS,
  TCG_PRODUCT, TCG_CONV, TCG_DECL_CONSTANT, TCG_DEFINABLE, TCG_THEOREM, TCG_BUDGET,
  TCG_STAGE, TCG_INSTALL, TCG_TERM_OF, TCG_CONTEXT_OF, TCG_CTX_NODE, TCG_REVISION,
  TCG_DECL, TCG_RULE_INFO, TCG_GCONST, TCG_REQUIRE, TCG_EQUAL, TCG_WHNF, TCG_NF,
  TCG_INSTALL_GROUP, TCG_INJECTIVE, TCG_PRIVATE, TCG_PRIVATE_INJECTIVE, TCG_MODULE_NAME
} TcGuestOpcode;

typedef struct {
  TcGuestSort sort;
  uint64_t value;               /* ID or unsigned integer */
  const char *text;             /* for TCG_TEXT or TCG_TAG only */
  size_t length;
} TcGuestValue;

typedef struct {
  const char *name;             /* logical source name (NUL-terminated) */
  const unsigned char *data;
  size_t length;
} TcGuestDocument;

/* Selected by the receiver before issuing its first public handle. For
   Megalodon these are verified, pinned grant manifests' ordered sexpr
   contents. For Dedukti they are named, checked source modules. */
typedef struct {
  const char *profile;
  const TcGuestDocument *documents;
  size_t count;
} TcGuestOptions;

typedef struct {
  const TcGuestValue *fields;
  size_t count;
} TcGuestReply;

/* Each returned field and its string storage remain valid through the next
   call on that same session or its close. No host FILE or wire encoding
   forms part of this interface. The owner serializes calls on one session. */
typedef struct {
  uint32_t version;
  size_t size;
  TcGuestStatus (*open)(const TcGuestOptions *options, void **session);
  TcGuestStatus (*call)(void *session, TcGuestAction action, TcGuestOpcode op,
                        const TcGuestValue *args, size_t count, TcGuestReply *reply);
  void (*close)(void *session);
} TcGuestProvider;

#ifdef __cplusplus
extern "C" {
#endif
const TcGuestProvider *tcg_mg_provider_v1(void);
const TcGuestProvider *tcg_dk_provider_v1(void);
#ifdef __cplusplus
}
#endif

#endif
