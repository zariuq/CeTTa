#ifndef CETTA_NATIVE_DISK_STORE_H
#define CETTA_NATIVE_DISK_STORE_H

#include "native_disk_index.h"

/* Generic publication owner over native_disk_index and native_journal.
 * Application records, indexes, receipts and policy remain MeTTa data/logic.
 * An existing private directory is one commit domain. No SQL is used.
 *
 * Locks are nonblocking and held only during snapshot opening, validation and
 * publication. No callback or external effect runs while a lock is held.
 * Use a separate handle per concurrent caller; views outlive their handle.
 */
typedef struct CettaDiskStore CettaDiskStore;
typedef struct CettaDiskStoreView CettaDiskStoreView;
typedef struct CettaDiskStoreBatch CettaDiskStoreBatch;
typedef enum {
    CETTA_STORE_OK, CETTA_STORE_ABSENT, CETTA_STORE_INVALID, CETTA_STORE_BUSY,
    CETTA_STORE_CONFLICT, CETTA_STORE_IO, CETTA_STORE_CORRUPT, CETTA_STORE_NOMEM,
    CETTA_STORE_LIMIT, CETTA_STORE_UNKNOWN, CETTA_STORE_VERSION,
    CETTA_STORE_RECOVERY_REQUIRED, CETTA_STORE_OWNERSHIP, CETTA_STORE_PROGRESS
} CettaDiskStoreStatus;
typedef struct { size_t key_bytes, value_bytes; } CettaDiskStoreLimits;
typedef enum { CETTA_STORE_POINT, CETTA_STORE_RANGE } CettaDiskStoreScopeKind;
typedef struct {
    CettaDiskStoreScopeKind kind;
    CettaDiskBytes lower, upper;
    bool has_lower, has_upper; /* POINT uses lower as its exact key. */
} CettaDiskStoreScope;

/* The directory and its parent entry must already exist durably. This owner
 * initializes the store inside it; it never creates parent directories.
 * Limits describe individual format items, not corpus or cache capacity.
 * On an existing store, the persisted limits apply. Creation is explicit;
 * an empty or damaged published manifest is corruption, never a new store.
 */
CettaDiskStoreLimits cetta_disk_store_limits(void);
CettaDiskStoreStatus cetta_disk_store_open(const char *directory, bool create,
    const CettaDiskStoreLimits *limits, CettaDiskStore **out);
/* Create/reopen the requested private leaf in an existing durable parent.
 * Its parent entry is synchronized before store initialization can succeed.
 * No ancestor directories are created; partial failure leaves the leaf for
 * a later retry. Existing-store ownership/corruption rules are unchanged. */
CettaDiskStoreStatus cetta_disk_store_open_created(const char *directory,
    const CettaDiskStoreLimits *limits,CettaDiskStore **out);
/* Select CDS3 only when creating a new store. Existing CDS2 stores reopen
 * unchanged; conversion is an explicit maintenance operation. */
CettaDiskStoreStatus cetta_disk_store_open_created_act(const char *directory,
    const CettaDiskStoreLimits *limits,CettaDiskStore **out);
/* Open for reading only. The base is mapped on demand instead of being read
 * and hashed first, so opening takes the same time at any size; lookups check
 * every bound. Operations that would write are refused. */
CettaDiskStoreStatus cetta_disk_store_open_readonly(const char *directory,
    const CettaDiskStoreLimits *limits,CettaDiskStore **out);
/* Read the current revision completely: every record and its digest, and the
 * base file's digest, structure and key order. */
CettaDiskStoreStatus cetta_disk_store_verify(CettaDiskStore *store);
/* Physical commit-domain equality only: no freshness or write authority. */
bool cetta_disk_store_view_same_domain(const CettaDiskStoreView *left,
    const CettaDiskStoreView *right);
bool cetta_disk_store_has_domain(const CettaDiskStore *store,
    const CettaDiskStoreView *view);
void cetta_disk_store_close(CettaDiskStore *store);
/* Duplicate a live publication capability into an independent owner handle.
 * It shares the directory identity, not mutable cache/confirmation state. */
CettaDiskStoreStatus cetta_disk_store_clone_owner(const CettaDiskStore *,CettaDiskStore **);
void cetta_disk_store_storage(const CettaDiskStore *,struct CettaStorageCensus *);
/* The caller holds its exclusive owner use. A lost post-publication reply
 * resource must use the same write gate as an uncertain filesystem reply. */
void cetta_disk_store_require_recovery(CettaDiskStore *store);
/* Owner handles of this process that are write-poisoned now: an uncertain
 * publication outcome that neither recover nor the last close has cleared.
 * A service that keeps one owner for its life must not serve past it. */
size_t cetta_disk_store_uncertain_owners(void);
CettaDiskStoreStatus cetta_disk_store_snapshot(CettaDiskStore *store, CettaDiskStoreView **out);
/* Own another descriptor for exactly this captured root, without reopening
 * the publisher or confirming a later revision. The source stays borrowed
 * only during this call; either view may then be closed independently. */
CettaDiskStoreStatus cetta_disk_store_view_clone(const CettaDiskStoreView *view,
    CettaDiskStoreView **out);
struct CettaStorageCensus;
void cetta_disk_store_view_storage_census(const CettaDiskStoreView *view,
    struct CettaStorageCensus *census);
/* Check a live, non-poisoned publisher against a captured view's physical
 * domain and epoch, without publishing or requiring the latest revision.
 * This does not replace atomic read/write validation at a later commit. */
CettaDiskStoreStatus cetta_disk_store_check_view(CettaDiskStore *store,
    const CettaDiskStoreView *view);
/* Successful snapshots confirm first-seen roots durably, including a root
 * published by a writer that died before its final synchronization. */
void cetta_disk_store_view_close(CettaDiskStoreView *view);
const CettaDiskRoot *cetta_disk_store_view_root(const CettaDiskStoreView *view);
uint64_t cetta_disk_store_view_revision(const CettaDiskStoreView *view);
const unsigned char *cetta_disk_store_view_epoch(const CettaDiskStoreView *view);
unsigned cetta_disk_store_view_format(const CettaDiskStoreView *);
typedef struct {
    unsigned format;
    uint64_t revision, base_bytes, delta_bytes, frozen_bytes;
    bool has_base,has_frozen;
} CettaDiskStoreInfo;
bool cetta_disk_store_view_info(const CettaDiskStoreView *,CettaDiskStoreInfo *);
/* Same-host physical commit-domain coordinates, independent of a snapshot's
 * logical epoch/revision. These readable coordinates grant no authority. */
bool cetta_disk_store_view_domain(const CettaDiskStoreView *,uintmax_t *device,uintmax_t *inode);

/* Logical reads through an owned captured view. Storage coordinates are
 * private to that view; callers never infer an occurrence identity from them.
 * Cursors/readers retain the captured backing independently of the opener. */
typedef struct { uint64_t reference, size; unsigned storage; } CettaDiskStoreBlob;
typedef struct CettaDiskStoreCursor CettaDiskStoreCursor;
typedef struct CettaDiskStoreBlobReader CettaDiskStoreBlobReader;
CettaDiskStoreLimits cetta_disk_store_view_limits(const CettaDiskStoreView *);
CettaDiskStatus cetta_disk_store_lookup(const CettaDiskStoreView *,
    CettaDiskBytes, CettaDiskStoreBlob *);
CettaDiskStatus cetta_disk_store_blob_read(const CettaDiskStoreView *,
    CettaDiskStoreBlob, uint64_t offset, void *, size_t capacity, size_t *written);
CettaDiskStatus cetta_disk_store_blob_reader_open(const CettaDiskStoreView *,
    CettaDiskStoreBlob, CettaDiskStoreBlobReader **);
CettaDiskStatus cetta_disk_store_blob_reader_read(CettaDiskStoreBlobReader *,
    uint64_t offset, void *, size_t capacity, size_t *written);
uint64_t cetta_disk_store_blob_reader_size(const CettaDiskStoreBlobReader *);
void cetta_disk_store_blob_reader_close(CettaDiskStoreBlobReader *);
void cetta_disk_store_blob_reader_storage(const CettaDiskStoreBlobReader *,struct CettaStorageCensus *);
CettaDiskStatus cetta_disk_store_blob_stream_open(const CettaDiskStoreView *,
    CettaDiskStoreBlob,CettaDiskStoreBlobReader **);
CettaDiskStatus cetta_disk_store_blob_stream_next(CettaDiskStoreBlobReader *,
    void *,size_t capacity,size_t *written);
CettaDiskStatus cetta_disk_store_cursor_open_range(const CettaDiskStoreView *,
    const CettaDiskBytes *lower, bool exclusive, const CettaDiskBytes *upper,
    CettaDiskStoreCursor **);
CettaDiskStatus cetta_disk_store_cursor_open_reverse_range(const CettaDiskStoreView *,
    const CettaDiskBytes *lower, bool exclusive, const CettaDiskBytes *upper,
    CettaDiskStoreCursor **);
CettaDiskStatus cetta_disk_store_cursor_next(CettaDiskStoreCursor *,
    CettaDiskBuffer *, CettaDiskStoreBlob *);
const CettaDiskStoreView *cetta_disk_store_cursor_view(const CettaDiskStoreCursor *);
void cetta_disk_store_cursor_storage_census(const CettaDiskStoreCursor *,
    struct CettaStorageCensus *);
void cetta_disk_store_cursor_close(CettaDiskStoreCursor *);

/* Initial conservative validation: epoch, domain and revision must match.
 * A snapshot is a read view, not a one-use protocol capability. Higher layers
 * own observation handles and durable application receipts. Accepted no-ops
 * also advance revision. All operations become visible through one root.
 * UNKNOWN poisons this handle for writing until recover verifies/synchronizes
 * the published root. It never authorizes replaying an external effect.
 */
CettaDiskStoreStatus cetta_disk_store_commit(CettaDiskStore *store,
    const CettaDiskStoreView *expected, const CettaDiskOp *operations, size_t count,
    CettaDiskStoreView **committed);
/* A volatile, disk-backed operation accumulator in this store's private
 * directory. Its file is unlinked immediately; close/crash discards it.
 * Staging changes no published data. Equal keys keep their last operation,
 * including put/remove/empty-value distinctions. Heap storage is bounded by
 * index traversal plus one input value, not by the operation count.
 * maximum bounds the retained spool extent; a refused append may temporarily
 * write one candidate beyond it before truncating its unpublished tail.
 * A failed truncation poisons the batch. The caller serializes batch uses.
 */
CettaDiskStoreStatus cetta_disk_store_batch_open(CettaDiskStore *store,
    const CettaDiskStoreView *view, uint64_t maximum, CettaDiskStoreBatch **out);
CettaDiskStoreStatus cetta_disk_store_batch_add(CettaDiskStoreBatch *batch,
    const CettaDiskOp *operations, size_t count);
bool cetta_disk_store_batch_info(const CettaDiskStoreBatch *batch,
    uint64_t *bytes, uint64_t *maximum, uint64_t *staged_operations);
void cetta_disk_store_batch_storage_census(const void *batch,struct CettaStorageCensus *census);
void cetta_disk_store_batch_close(CettaDiskStoreBatch *batch);
/* Publish the normalized operation map through the ordinary whole-revision
 * owner, synchronization and journal path. No user callback runs under lock.
 * This borrows a quiescent batch; it grants no owner/write authority and does
 * not supply an application retry receipt. UNKNOWN has the usual owner gate.
 */
CettaDiskStoreStatus cetta_disk_store_commit_batch(CettaDiskStore *store,
    const CettaDiskStoreView *expected, const CettaDiskStoreBatch *batch,
    CettaDiskStoreView **committed);
/* Validate every declared positive/negative read and write scope against the
 * captured root, and cover every operation by a write scope. Point and
 * [lower,upper) comparisons stream exact keys/values; no lossy projection or
 * whole-store revision is used. Callers must declare all influencing reads.
 */
CettaDiskStoreStatus cetta_disk_store_commit_scoped(CettaDiskStore *store,
    const CettaDiskStoreView *expected,
    const CettaDiskStoreScope *reads, size_t read_count,
    const CettaDiskStoreScope *writes, size_t write_count,
    const CettaDiskOp *operations, size_t count, CettaDiskStoreView **committed);
CettaDiskStoreStatus cetta_disk_store_recover(CettaDiskStore *store, CettaDiskStoreView **out);

/* Copy outside the writer lock. A changed root rejects only this maintenance
 * attempt. Readers keep old fds. Garbage collection preserves the current
 * generation and live builders; an old reader keeps an unlinked inode alive.
 */
CettaDiskStoreStatus cetta_disk_store_compact(CettaDiskStore *store, CettaDiskStoreView **out);
typedef struct CettaDiskCompaction CettaDiskCompaction;
typedef struct {
    unsigned phase;
    uint64_t source_revision, records, bytes_read, output_bytes;
} CettaDiskCompactionInfo;
/* Explicit ACT conversion/compaction. A job owns its publisher and frozen
 * cut. New commits use a new active delta while copying proceeds. Closing a
 * job abandons private construction; the frozen cut remains recoverable. */
CettaDiskStoreStatus cetta_disk_store_compact_act_open(CettaDiskStore *,
    size_t memory_bytes,CettaDiskCompaction **);
CettaDiskStoreStatus cetta_disk_store_compact_act_step(CettaDiskCompaction *,
    uint64_t byte_work,CettaDiskStoreView **);
bool cetta_disk_store_compact_act_info(const CettaDiskCompaction *,CettaDiskCompactionInfo *);
void cetta_disk_store_compact_act_storage(const CettaDiskCompaction *,struct CettaStorageCensus *);
void cetta_disk_store_compact_act_close(CettaDiskCompaction *);
CettaDiskStoreStatus cetta_disk_store_compact_act(CettaDiskStore *,CettaDiskStoreView **);
CettaDiskStoreStatus cetta_disk_store_collect(CettaDiskStore *store, uint64_t *removed);

/* A self-contained copy of exactly one captured revision into an existing,
 * empty private directory. Logical epoch/revision and bytes are preserved;
 * physical generation/root/domain are independent. The shared compactor
 * streams checked live records without retaining the corpus. No source
 * writer lock is held. Destination initialization/publication is exclusively
 * locked; a synced invalid manifest precedes data construction so an
 * interrupted backup cannot be initialized as an empty store with create.
 * OK follows segment+manifest+directory synchronization. UNKNOWN requires
 * opening/recovering that destination, not overwriting or blindly retrying.
 * The caller keeps view alive. It also owns the durable parent entry for the
 * destination directory, as for open(). Existing contents are never replaced.
 */
CettaDiskStoreStatus cetta_disk_store_backup(const CettaDiskStoreView *view,
    const char *destination);

/* A value's bytes in place, while the view is open. False when the value is
 * not in the mapped base; read it with cetta_disk_store_blob_read then. */
bool cetta_disk_store_blob_mmap_view(const CettaDiskStoreView *view,
    CettaDiskStoreBlob blob, CettaDiskBytes *out);

/* Replace a store's whole contents with records given in increasing key order.
 * They are written to a new base within memory_bytes (0 selects 64 MiB), and
 * one publication makes them visible. It is refused as a conflict if another
 * writer published after the load was opened. A busy store keeps the load
 * ready: call publish again. An imported file holds "KV01", then for each
 * record the key and value lengths as 32-bit little-endian numbers and the
 * bytes of both. */
typedef struct CettaDiskBulk CettaDiskBulk;
CettaDiskStoreStatus cetta_disk_store_bulk_open(CettaDiskStore *store,
    size_t memory_bytes, CettaDiskBulk **out);
CettaDiskStoreStatus cetta_disk_store_bulk_put(CettaDiskBulk *bulk,
    CettaDiskBytes key, CettaDiskBytes value);
CettaDiskStoreStatus cetta_disk_store_bulk_import_kv_file(CettaDiskBulk *bulk,
    const char *path, uint64_t *records_out);
CettaDiskStoreStatus cetta_disk_store_bulk_publish(CettaDiskBulk *bulk,
    bool verify, CettaDiskStoreView **out);
void cetta_disk_store_bulk_close(CettaDiskBulk *bulk);

#endif
