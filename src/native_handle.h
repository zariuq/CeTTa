#ifndef CETTA_NATIVE_HANDLE_H
#define CETTA_NATIVE_HANDLE_H

#include "atom.h"
#include "shared_transition.h"
#include <stdbool.h>
#include <stdint.h>

typedef void (*CettaNativeHandleFreeFn)(void *resource);

typedef struct CettaNativeHandleRegistry CettaNativeHandleRegistry;

typedef struct {
    size_t live;
    size_t slot_capacity;
    size_t index_capacity;
    /* Registry metadata only, excluding resource payloads and stale holders. */
    size_t storage_bytes;
} CettaNativeHandleStats;

struct CettaLibraryContext;

Atom *cetta_native_handle_atom(Arena *a, const char *kind, uint64_t id);
/* Opt in a registry resource to arena-backed holders. Copies to other arenas
 * retain it; the last holder's reset releases it. Explicit close invalidates
 * all aliases early, and context teardown invalidates surviving holders.
 * The visible (NativeHandle kind id) syntax is unchanged, but an identifier
 * manufactured by arithmetic or print/reparse is not an owning reference.
 * Other clients still release resources by explicit close or context teardown.
 * Borrowed resource use must not race explicit close or context teardown.
 * Acquired uses below allow close to revoke the slot while retaining payload. */
Atom *cetta_native_handle_owned_atom(struct CettaLibraryContext *ctx, Arena *a,
                                     const char *kind, uint64_t id);
bool cetta_native_handle_arg(Atom *arg, const char *expected_kind, uint64_t *id_out);

/* A barrier for graph walks looking only for owning identifiers.
 * Unknown facts require inspection. A positive bit still requires
 * the registry and ownership checks, even for an intact expression. */
static inline bool cetta_native_handle_id_absent(const Atom *term, void *unused) {
    (void)unused;
    return term && (term->structural_facts & (ATOM_STRUCTURAL_FACTS_VALID |
                                              ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID))
                       == ATOM_STRUCTURAL_FACTS_VALID;
}

bool cetta_native_handle_alloc(struct CettaLibraryContext *ctx, const char *kind,
                               void *resource, CettaNativeHandleFreeFn free_resource,
                               uint64_t *id_out);
/* The resource remains quiescent while its ownership is inspected. */
bool cetta_native_handle_set_storage(struct CettaLibraryContext *ctx, const char *kind,
    uint64_t id, CettaStorageVisitor storage);
/* Immutable resources can declare a conservative transitive payload footprint
 * for arena pacing. Registry metadata remains separately measured. */
bool cetta_native_handle_alloc_sized(struct CettaLibraryContext *ctx, const char *kind,
    void *resource, CettaNativeHandleFreeFn free_resource, size_t payload_bytes,
    uint64_t *id_out);
/* Beside other branches an operation on a handle keeps its resource until the
 * operation ends, also when another branch closes the handle, and has its
 * turn at it (shared_transition.h): one operation at a time.  Handles that
 * stand for one thing share its TURN.  A resource that never changes, or that
 * orders the operations on it itself, needs none (NULL). */
bool cetta_native_handle_set_turn(struct CettaLibraryContext *ctx,
                                  const char *kind, uint64_t id,
                                  CettaTurn *turn);
/* The turns of the handles among an operation's arguments, all of them before
 * it looks at any. */
void cetta_native_handle_arguments_take(struct CettaLibraryContext *ctx,
                                        Atom **args, uint32_t nargs);
void *cetta_native_handle_get(struct CettaLibraryContext *ctx, const char *kind,
                              uint64_t id);
/* Resolve only a holder belonging to this exact live registry owner. Equal
 * numeric IDs in another context, textual reconstructions and detached
 * holders refuse. The returned resource is borrowed under the same exclusive
 * use/close/context-lifetime rules as get. */
void *cetta_native_handle_get_owned(struct CettaLibraryContext *ctx,
    const char *kind, Atom *handle);
/* Copy data from an authenticated resource while close is excluded. The
 * reader must not retain the resource or call back into the registry. */
bool cetta_native_handle_read_owned(struct CettaLibraryContext *ctx, Atom *value,
                                    const char *kind,
                                    void (*read)(const void *resource, void *context),
                                    void *context);
bool cetta_native_handle_close(struct CettaLibraryContext *ctx, const char *kind,
                               uint64_t id);
/* Whether ATOM is a handle; *MADE_BY: the number of the step that made what it
 * stands for (CettaMaker), 0 where none did or it stands for nothing. */
bool cetta_native_handle_made_by(struct CettaLibraryContext *ctx, Atom *atom,
                                 uint64_t *made_by);
/* Close whatever carries that number. */
void cetta_native_handle_close_made_by(struct CettaLibraryContext *ctx,
                                       uint64_t made_by);
/* Counts committed live resources, independently of retained stale holders. */
size_t cetta_native_handle_count(const struct CettaLibraryContext *ctx);
CettaNativeHandleStats cetta_native_handle_stats(const struct CettaLibraryContext *ctx);
void cetta_native_handle_cleanup_all(struct CettaLibraryContext *ctx);

/* An acquired use keeps the resource alive after logical close. A lifetime
 * use grants no permission to read or mutate concurrently. Exclusive uses
 * exclude other cooperating exclusive users; borrowed get callers still need
 * their existing external exclusion. Neither mode pins library dependencies.
 * Keep the context and transitive services alive through use and finalization.
 *
 * Zero-initialize a record before first acquisition. Its address is part of
 * the issued ownership receipt: do not copy, reset or relocate an active record
 * except through use_move. The caller synchronizes access to that record and
 * keeps the input Atom's receiving arena alive through acquire. */
typedef enum {
    CETTA_NATIVE_HANDLE_USE_LIFETIME,
    CETTA_NATIVE_HANDLE_USE_EXCLUSIVE
} CettaNativeHandleUseMode;

struct CettaNativeHandleOwner;
typedef struct CettaNativeHandleUse {
    struct CettaNativeHandleUse *self;
    struct CettaNativeHandleOwner *owner;
    struct CettaNativeHandleUse *previous, *next;
    void *resource;
    CettaNativeHandleUseMode mode;
} CettaNativeHandleUse;

bool cetta_native_handle_acquire_owned(struct CettaLibraryContext *ctx,
    const char *kind, Atom *handle, CettaNativeHandleUseMode mode,
    CettaNativeHandleUse *use);
/* Valid only while this exact use remains held. Currency is a snapshot, not
 * fresh execution authority or protection against a subsequent close. */
void *cetta_native_handle_use_resource(const CettaNativeHandleUse *use);
bool cetta_native_handle_use_is_current(const CettaNativeHandleUse *use);
/* Exchange the payload of this exact owning handle under its current, sole
 * exclusive use. Equal IDs or payload addresses do not identify an owner.
 * Owning Atom
 * aliases retain their owner and ID and subsequently resolve the replacement.
 * Representation, finalizer and storage visitor stay the same. Any other
 * acquired use, including a lifetime use, refuses. Borrowed get callers
 * still require external exclusion, and the context remains live.
 *
 * On success, ownership of the previous payload passes to the caller, which
 * retires it with that representation's finalizer after releasing its pointer
 * keys. The output is a separate caller-owned pointer. The replacement must
 * be independently owned and of the same kind;
 * this operation grants no semantic authority to substitute it. On refusal
 * the use, owner, replacement and previous output are unchanged. */
bool cetta_native_handle_use_exchange(struct CettaLibraryContext *ctx,
    const char *kind, Atom *handle, CettaNativeHandleUse *use,
    void *replacement, void **previous);
bool cetta_native_handle_use_move(CettaNativeHandleUse *destination,
    CettaNativeHandleUse *source);
bool cetta_native_handle_use_release(CettaNativeHandleUse *use);
/* Visits the owning edge only. The containing allocation accounts for the
 * use record's bytes; the resource and ownership graph remain quiescent. */
void cetta_native_handle_use_storage(const void *use, CettaStorageCensus *census);

/* Relinquish exclusive operation admission while preserving this exact
 * lifetime receipt. Only an exclusive record can be demoted. Neither this
 * operation nor a lifetime fork changes the owner's slot currency. */
bool cetta_native_handle_use_demote(CettaNativeHandleUse *use);
/* Issue a lifetime-only receipt from an actually held source, including a
 * source whose slot has closed. The destination is distinct and empty; both
 * records remain stable and externally synchronized. This is not a new
 * execution admission, context pin or resumable continuation transfer. */
bool cetta_native_handle_use_fork_lifetime(CettaNativeHandleUse *destination,
    const CettaNativeHandleUse *source);

#ifdef CETTA_NATIVE_HANDLE_TEST_HOOKS
/* Fail an owner allocation after n successful owner allocations; -1 disables. */
void cetta_native_handle_test_fail_owner_after(long n);
/* Invokes the production reserve arithmetic without forging live owners. */
bool cetta_native_handle_test_reserve_use_count(size_t *count);
#endif

#endif /* CETTA_NATIVE_HANDLE_H */
