# Native memory collections

## Local quick start

The native service and generated-data test need GCC, Make, Python 3,
`pkg-config` and GMP development headers. No Rust build, model download,
Chroma, SQLite or Python embedding library is required for this test.
On Debian/Ubuntu, install `build-essential pkg-config python3 libgmp-dev`.

```bash
git clone --branch feature/our-cetta-unified https://github.com/godelclaw/CeTTa.git
cd CeTTa
make BUILD=core ENABLE_LIB_PROLOG=0 ENABLE_JSON_GSLT=0 \
  ENABLE_MANAGED_SYMBOLS=1 test-memory-collection
make BUILD=core ENABLE_LIB_PROLOG=0 ENABLE_JSON_GSLT=0 \
  ENABLE_MANAGED_SYMBOLS=1 install-memory-service MEMORY_SERVICE_INSTALL_ARGS=--enable
python3 examples/memory/native_collection.py
```

The last two commands install/start a **user** service on Linux/systemd and run
a two-record demonstration in a temporary named space. Without systemd, omit
`--enable`, start the installed `cetta-space-service` with your own private data
directory and socket, and pass `--socket` to the example. All paths are computed
from the current user or supplied arguments. No private configuration or
personal memory export is shipped. The generated-data test creates and removes
its own temporary storage; its small receipt stays under `runtime/`.

For an existing Chroma-backed application, follow the optional
[collection bridge guide](https://github.com/godelclaw/petta_lib_chromadb).
Run offline replay and shadow qualification before selecting native mode.

## Architecture

`lib/petta/lib_memory_collection.metta` implements collection policy in MeTTa:
profile validation, metadata matching, ID lookup, mutation plans, episode-link
updates, index invalidation and cosine retrieval. The C layer supplies owned
tensor values, bulk numeric kernels, binary transport and durable named spaces.
The Python adapter translates the existing collection interface into values;
it does not implement a second ranking or filtering policy.
The native query path has no NumPy or PyTorch dependency. Array libraries may
provide copying ingress through the buffer protocol, or serve as independent
benchmark oracles. Numerical queries execute in the CeTTa worker.

```
application / embedding provider
             |
NativeCollection: binary transport + revision checks
             |
    MeTTa collection program <--> disposable packed matrix
             |
     conditional service batch
             |
   named native space + journal/checkpoint
```

The authoritative records are `(Memory id revision profile tensor document
metadata)`. Metadata is an expression of string-key/value pairs. A separate
`MemoryProfile` record binds a space to its embedding profile. The profile
includes model identity/version when supplied, dimensions and cosine metric.
Missing historical model provenance must remain explicit during migration.

The matrix is derived from one captured source revision. Local writes retire
changed IDs from the base before scoring and selection. Their current records
form a bounded delta matrix; a deleted ID has no current delta row. The two
partitions each return at most `k` hits, then MeTTa merges those selections.
The matrix is normalized once when built; source embedding bytes are preserved.
The current policy compacts at 128 changed IDs and periodically reconstructs
the worker to reclaim its arena. Another writer's revision causes a coherent
snapshot refresh. Neither
recovery nor rebuilding invokes an embedding model: the records retain the
embedding bytes. Duplicate IDs in a reconstructed source are an error.

## Interface

`tools/memory_collection.py` exposes `NativeCollection` with `add`, `upsert`,
`get`, `query`, `count`, `update` (metadata patch) and `delete`.
It supports IDs, scalar metadata equality, `$eq`, `$and` and `$or`, including
time labels. Episode links are ordinary list-valued metadata. A `None` value
in a metadata patch removes that field. Unsupported filters fail explicitly.
This is the collection subset exercised by the memory bridge, not every Chroma
API. Operations requiring documents/metadata supply them explicitly.

Queries use exact cosine search and return nearest-first cosine distances.
Multiple query embeddings share one revision validation and one correlated
worker request. Each query is still evaluated separately in MeTTa; this is
transport batching, not a fused matrix-matrix kernel. Empty query batches
return empty results without constructing a worker.

`NativeCollection(..., profile_requests=True)` records worker decoding and
evaluation time, client encoding/decoding, transfer time and arena/symbol
allocation counters in `last_query_metrics`. Transfer time includes evaluation
and scheduling: it must not be called IPC overhead. Replies already use the
binary value protocol. Measurements omit some native encoding/cleanup work and
are diagnostic observations rather than exclusive CPU accounting.

The default `scan_tier="wide"` preserves the f64 scan. An opt-in
`scan_tier="f32"` builds a compact copy and row error certificates, screens
with outward score bounds, and reranks every surviving candidate with the
original f64 kernel. MeTTa composes these general tensor operations. Source
embeddings, profile identity, filter eligibility and tie order are preserved.
Unsupported rounding environments retain all rows. This tier adds storage,
build cost and selection work; it can be slower, especially on short vectors
or selective filters. Bounds may retain the entire corpus. Qualify it on the
target workload before selecting it. The C interval construction is tested,
not formally verified IEEE arithmetic.
Embeddings are finite, nonzero `f64` vectors of the declared dimension.
Candidates tied at the boundary retain source occurrence order. That order
can change after updates; callers must not infer an ID-based tie rule.
Metadata postings produce row masks before scoring. Boolean mask composition,
selected `matvec`, top-k and gather are general tensor primitives; MeTTa
composes them and resolves only selected record IDs. `query-reference` retains scalar MeTTa composition
for comparison. ANN search, arbitrary range/text filters and relevance quality
are separate capabilities.

`Tensor.from_buffer` in `tools/space_service_client.py` copies supported
contiguous Python buffers into CTN1 bytes. Supported buffer formats are `q`
(i64), `d` (f64) and `B` (u8), on little-endian hosts. Unsupported layouts and
dtypes require explicit conversion. `Tensor.vector` copies a Python sequence
directly into a packed f64 buffer. Neither path creates an Atom per component.
This is safe copying, not DLPack, a writable borrow or autograd interchange.

`tensor:stack`, `tensor:row-norms` and `tensor:cosine-rows` are reusable bulk
operations. Stack checks homogeneous vector shapes. Cosine rows consumes the
norms belonging to that immutable matrix; callers are responsible for pairing
them correctly. Row norms and query norm must be finite and positive.

## Matrix collections

A collection can also be served from one matrix file, without an atom per
record or a space service. The file is safetensors, and each column is a
tensor that NumPy, PyTorch and safetensors read as they are:

| Tensors | Type | Holds |
|---|---|---|
| `vectors` | [n d] f32 or f64; f16 and bf16 are copied to f32 | the rows |
| `ids.offsets`, `ids.bytes` | i64 [n + 1], u8 | the IDs, as an Arrow string column |
| `documents.offsets`, `documents.bytes` | i64 [n + 1], u8 | documents; `""` without |
| `revisions` | integers [n] | revisions; 0 without |
| `metadata.<key>` | integers, floats or BOOL [n] | one metadata key |
| `metadata.<key>.offsets`, `metadata.<key>.bytes` | i64 [n + 1], u8 | a key of strings |
| `metadata.<key>.present` | BOOL [n] | the rows that have the key; all without |

A `profile` metadata entry, when present, must match the collection's profile;
other tensors are ignored. Each tensor is mapped when CeTTa reads it as stored
and copied otherwise, so an i32 column does not copy the vectors. Rows of unit
length within 1e-5, as normalized f32 embeddings are, are used as stored;
scores are their inner products with the normalized query. Other rows are
normalized into an f64 copy. All three scan tiers apply. On an f32 matrix the
f32 tier is the full scan, since its screen would be the matrix itself.

Loading checks every ID, refuses two equal IDs and builds a hash table of them
for `get`. Metadata columns are checked as they load. Documents are checked as
they are read, so a file of any size opens at once, and only a request that
reaches a damaged document refuses.

A metadata value has its column's kind: a string, an integer, a float or a
boolean. `(Eq key value)` selects the rows whose column for the key holds the
value, of that kind: an integer never equals a float, as records compare.
`And` and `Or` combine masks of the columns. A hit is
`(MemoryInfo id revision document metadata)`, with the metadata in key order,
as records hold it. `get` returns rows by ID and `ids` the IDs a filter
selects; `records` and `query-reference` refuse a matrix collection, which
holds no records. A matrix collection takes no writes: `apply` and `load`
refuse with `matrix-read-only`. Each load replaces the collection only if it
succeeds; `reset` empties it.

```python
from memory_collection import MatrixCollection

collection = MatrixCollection("memories.safetensors", profile, worker_binary, scan_tier="int8")
found = collection.query([embedding], n_results=5, where={"kind": "note"})
rows = collection.get(ids=["first", "second"])
```

`NativeCollection.export_matrix(path)` writes the current view as such a file
(format `cetta-memory-matrix-v1`, with the profile and dimensions in its
metadata): the normalized f64 rows, IDs, documents, revisions and a column per
metadata key. A key takes one value per row and one kind; a row without it is
marked absent, and other metadata refuses to export. A matrix collection
exports the file it serves again, byte for byte. Other programs write the file
with NumPy and safetensors:

```python
import numpy as np
from safetensors.numpy import save_file

def strings(name, values):
    encoded = [v.encode() for v in values]
    offsets = np.zeros(len(encoded) + 1, dtype=np.int64)
    offsets[1:] = np.cumsum([len(e) for e in encoded])
    return {name + ".offsets": offsets,
            name + ".bytes": np.frombuffer(b"".join(encoded), dtype=np.uint8)}

def save_matrix(path, vectors, ids, profile, documents=None, metadata=None):
    """metadata maps each key to one value per row: strings, ints, floats or bools."""
    tensors = {"vectors": np.ascontiguousarray(vectors, dtype=np.float32), **strings("ids", ids)}
    if documents is not None:
        tensors.update(strings("documents", documents))
    for key, values in (metadata or {}).items():
        if isinstance(values[0], str):
            tensors.update(strings("metadata." + key, values))
        else:
            tensors["metadata." + key] = np.asarray(values)
    save_file(tensors, path, metadata={"profile": profile})
```

Here `profile` is the collection's profile identity, the first value that
`profile_identity` in `tools/memory_collection.py` returns. In MeTTa, the
requests are `(load-matrix-file profile dimensions path)` and
`(load-matrix profile dimensions ids matrix)`, where `ids` is `(Ids (id ...))`
or `(IdColumn offsets bytes)`; a fifth argument gives the other columns as a
file names them, `((name tensor) ...)`, with `(name tensor bool)` for
booleans. They answer `(LoadedMatrix n)`. `(export-matrix path)` answers
`(Exported n bytes)`. `make test-memory-matrix` checks every tier and column
kind against an independent oracle and rejects incorrect policies.

## Reusable row selectors

`lib/petta/lib_row_index.metta` provides an exact access method for aligned
metadata columns. `index:new` takes a view stamp, row count and mask cache
capacity. `index:insert` registers a row/key/value posting and clears cached
selectors. `index:mask` accepts `All`, `Eq`, `And` and `Or`, returns a Boolean
tensor and refuses a different view stamp. `index:describe` reports its stamp,
count, exactness, result kind and supported query classes. Unknown filters fail.
Cache capacity zero disables retained masks. Keys and values use MeTTa value
identity, preserving scalar type and floating bit distinctions.
The posting builder and its cache have one serialized owner. Concurrent
clients use separate derived indexes over admitted snapshots; shared concurrent
posting mutation is outside this access method's contract.

The caller must bind the stamp to the source, profile and row ordering it
admitted. Equal row counts do not establish compatibility. The memory adapter
checks the owner/source revision and embedding profile; the worker uses local
epochs for its immutable base and delta layouts. Retirement masks let an older
base remain usable without admitting its outdated records.

This access method can serve any client with aligned rows; it is not coupled
to a memory record shape. Existing symbolic match, PathMap and MORK indexes
still have their own interfaces. A future planner must distinguish exact
answers, sound candidate supersets requiring refinement, and approximate
results with measured recall. Reusing an index across domains requires a
query/projection map with a no-false-dismissal contract, or a declared
approximation. An informal similarity between domains is insufficient.

The [Lean composition model](https://github.com/godelclaw/MeTTapedia/blob/54ad5949ffbe4466218703cba09dbd2457317cdc/lean/pettaclaw/AgentMemory/NativeTensorRetrieval.lean)
proves stamped selector admission, Boolean filter transport, base retirement,
current-view reconstruction, deletion, compaction and the two-partition top-k
candidate bound. It assumes faithful postings and compatible finite scoring
and ordering. These are model laws; the C implementation, floating-point
arithmetic and transport are checked by the separate runtime qualification.

`memory:dispatch (index-status)` returns bounded view/base/delta counts for
qualification. `memory:dispatch (execution-profile)` reports the numeric
provider, dtype and reduction order. Neither exposes pointers or records. Indexes and caches are
disposable; the named space remains authoritative. Current record updates
replace the current value; this slice does not add bitemporal claim history.

## Processes and durability

Build `make BUILD=core space-service value-worker`. The output names include
the selected build configuration. `cetta-value-worker MODULE ENTRY` runs an
operator-selected MeTTa program over correlated CSP1/CAV1 stdin/stdout messages.
Its requests carry values, not generated source strings. It has its parent's
authority and is **not a sandbox for untrusted programs**.

The worker defaults to PeTTa's extended profile. Select Prime's default profile
with `--lang prime`; an optional `--num-threads N` sets the ordinary
evaluator's thread budget before loading
the module. `Worker(..., language="prime", num_threads=N)` exposes the same
choice in the Python client. The program in
`examples/space-service/prime_worker.metta` transforms captured rows through
ordinary evaluation. Fetch every page from one snapshot, pass the rows to
`work:transform`, and publish its completed outputs in a conditional batch
using the revision returned by that snapshot. A descriptor may predate the
query; its old revision is not the publication revision. A stale batch must
be refused rather than retried against a refreshed revision.

The separate space service still advertises `no-eval`. It accepts stored values
and conditional batches, never worker code. Native tensor clients require the
`tensor-ctn1-native` capability. This collection currently uses native spaces;
PathMap/MORK tensor ingress is not claimed by it.

Mutations use the captured revision. A lost response is reconciled through the
same request's retained receipt; absence remains uncertainty. Mutations are
never blindly resubmitted against a refreshed revision. Read-only snapshot
construction may restart after a lost connection or cursor. A dead query worker
is reconstructed. Successful durable writes remain successful even if updating
the disposable local view fails.

`scripts/install_memory_service.py --server SERVER --worker WORKER --enable`
installs a content-addressed release and the user `cetta-memory.service` unit.
The unit starts a dedicated private data directory and socket, restarts after
failure, and is enabled for the user's systemd session. Boot before login
requires that the host separately enable lingering for that user. Inspect with
`systemctl --user status cetta-memory.service` and `journalctl --user -u
cetta-memory.service`. Installation does not stop an already running owner;
restart that service at a suitable application boundary when changing binaries.
Use repeated `--dependent-service NAME.service` options to give agent user
services a `Wants`/`After` dependency on the owner. This orders startup without
stopping an agent merely because storage is temporarily restarting.

Service quotas are configurable (`--max-live-bytes`, `--max-query-bytes`,
`--max-snapshot-bytes`). A quota failure is an error, not an empty query result.
Clients bound batch and page sizes; the matrix remains memory-resident. Journal
compaction runs at the configured growth threshold and can also be requested.
Deletion removes current records;
older journals, exports, application logs and backups need their own retention
policy. No secure-erasure guarantee is made.

## Qualification and migration

Run `make BUILD=core test-memory-collection`. The generated 257-by-16 fixture
uses an independent scalar cosine reference. It exercises owned buffer ingress,
exact embedding round trips, malformed inputs, filters, updates, episode links,
deletion, stale writes, worker loss, owner restart and checkpoint reopening.
Inputs are generated from a seed and temporary stores are removed. The JSON
receipt records failure before any success claim.

`make BUILD=core test-tensor-native test-memory-index-mutations` additionally
checks stable masked selection, integer scores above binary64's exact range,
empty shapes, invalid selectors and deliberate incorrect MeTTa policies.
The mutation controls must reject omitted retirement, dropped delta results
and reused old delta versions. Run the
[resident collection benchmark](../../benchmarks/tensor/README.md) for warm
latency, write latency, selective filters, growth and optional Chroma recall.
Timing excludes embedding generation and model calls.

The optional `petta_lib_chromadb` bridge supplies consistent private export,
NumPy/Chroma replay, bounded background shadow comparisons, native activation
and verified rollback. All bridge writers must share its lock; raw Chroma
writers must be quiescent for migration. Shadow mode keeps Chroma authoritative;
native mode retains Chroma as a migration fallback. Qualification should include
real collection geometry, selective filters and restart, not only this small
generated fixture. Document-vector perturbations test numerical retrieval and
do not measure semantic relevance on actual user questions.

MeTTapedia's [MemoryCollection](https://github.com/godelclaw/MeTTapedia/blob/4b1028ae25d31ec5d105a5dd641cd37f83ac13da/lean/mettapedia/Mettapedia/Algebra/MemoryCollection.lean)
proves 20 laws of the keyed,
revision-bound model, including stale-write refusal, deletion after recovery,
view invalidation and shadow noninterference. Faithful native lookup, validation,
durable I/O and numerical ranking remain implementation obligations. Runtime
tests and mutation controls check those obligations separately.

## Per-query recall in PeTTa

Import `(library memory_groups)`. Given a socket and a named-space handle,
`memory:ensure-profile` installs the supplied profile ID and JSON description
on first use of an empty space. The description includes the positive integer
`embedding_output_dim`. Reopening checks the original description.

```metta
(memory:recall-space $socket $space $query 5
  (Or ((Kind "memory") (Kind "chunk"))) memory:nearest-l2 $rowLimit $leaseMs)
```

The two built-in selectors return ascending pairs
`(distance (MemoryInfo id revision document metadata))`. Select
`memory:nearest-l2` for the sum of squared coordinate differences or
`memory:nearest-cosine` for one minus cosine similarity. Both use the raw f64
vectors. Squared L2 admits a zero vector. Cosine requires nonzero directions and rescales them before taking a norm.
A failed eligible row fails the query. A normalized matrix alone cannot recover
the lengths needed for raw-vector recall. The legacy packed cosine query and its
scan tiers remain available for those matrices.

`(Kind name)` uses the row's `"type"` metadata. Historical rows without that
field match `(Kind "memory")`. Combine kind, `(Eq key value)` and
`(Exists key)` with `Not`, `And` or `Or`. Choosing `All` includes bookkeeping
rows stored as ordinary vector records. A group head can hold a source hash
without a vector. This representation also permits older cosine-only readers
to load the vector rows; those readers reject zero vectors on ingestion. Filtering happens before ranking and
before taking k. Both built-ins settle equal computed distances by lexicographic
order of the IDs' canonical binary encodings. Tests compare reference and f64
distances on their inputs at absolute or relative tolerance 1e-12. Tolerance
does not merge nearby distances into a tie. A squared distance too large for f64 yields a failure.

Both built-in selectors use one native index of the raw binary64 rows. A
compact copy of each direction supplies a certified dot-product interval.
Squared L2 also uses the original row and query lengths. The scan tests
eligibility before reading a row's compact codes. It rescans the original
coordinates wherever the bound can reach the current kth distance, including
an exact tie. A bounded heap retains at most k results. Unsupported screening
widths, floating environments, or unsafe squared-distance magnitudes take the
exact path. The original rows and stored profile remain authoritative.

For a custom score pass `(RankBy scorer)`. The store calls
`(scorer query row)` once per eligible row, reads a finite numeric distance,
and uses the same native bounded heap and canonical-ID tie order. Its result has
the same shape as the two built-in methods. A function that needs joint access
to all eligible records can still be passed directly as a selector. It receives
`(query k eligibleRows)` and chooses its own result shape and tie policy.
Each row has the form `(Memory id revision profile vector document metadata)`.

The durable API prepares a positioned snapshot on first read and rechecks
read authority on every query. A subscription belongs to a service boot, store,
principal, grant generation and pair of record tags. Between reads the owner
retains a bounded sequence of committed occurrence edits. Appending a matching
row prepares its direction codes and certificate once. Deletion frees the
row and reuses an existing prepared slot; it calls no vector quantizer.
Ordered deletion preserves the order of the surviving occurrences. An
unordered deletion moves the tail into the hole, including when that tail
or the removed atom belongs to another record kind. Custom selectors see
the resulting source order.

The underlying `space:project-since` request takes a store descriptor, row
and lease allowances, a cursor, the projected record head, and a guard head.
Pass `none` initially. A successful response contains
`(projection boot token descriptor status)`. Resume with
`(since boot token revision)`. A `current` status certifies the retained
revision. For `rebuild`, open the snapshot again. Otherwise `(edits batch ...)`
lists consecutive committed batches in order. Within a batch, `(put row)`
appends a matching occurrence, `skip` appends an unprojected slot, and
`(erase position)` removes one physical slot according to the store's ordering
mode. Initial `space:query-positions` pages return `(at position row)`.
Positions are zero-based. The guard head lets a change in descriptive data,
such as the embedding profile, request revalidation of the entire view.

Physical slot edits and query enumeration serve different purposes. An unordered
owner can enumerate a discrimination-trie leaf's duplicate occurrences together,
and its cold and warm access paths can differ at the same revision. A row scorer
or whole-collection selector follows the cursor used by an ordinary owner query.
For equal distances the built-in metrics compare canonical ID bytes. Equal IDs
are then ordered by occurrence in the owner's query. Unique-ID distance queries
can skip the enumeration request.

The read-authorized `space:query-order` operation takes the pattern, expected
boot and revision, row allowance and lease. It returns `slot-order` when the
cursor certifies ascending slots, or its matching slot coordinates in traversal
order. Coordinates travel as an i64 vector when they fit the frame and as
a paged snapshot otherwise. The worker validates the coordinates before
running a callback or settling a duplicate-ID tie. Fetching order reuses the
prepared vectors and certificates. An older owner can supply an ordinary row
snapshot for an order-sensitive read.

Each worker applies a contiguous edit sequence against its expected revision
under a lock. A new boot, unavailable history, change to the profile or failed
revalidation causes a fresh snapshot. Reads through older owners continue to
use their supported snapshot protocol. Row and lease allowances still apply.
Use `(Measured method)` to return
`(RecallAnswer hits (RecallStats examined eligible reranked codeBytes
certificateBytes exactVectorBytes heapPeak))`. The byte counts account for
vector and certificate payloads, excluding metadata, temporary buffers and
transport. For row scorers, `reranked` counts scorer invocations. Use
`(Reference memory:nearest-l2)` or `(Reference memory:nearest-cosine)` to
compare against the exhaustive reference on the same captured rows.

For update diagnostics, `(Measured (Maintenance method))` returns
`(RecallMaintenance totalPrepared lastPrepared lastRemoved answer)`.
The counts describe the current view and its latest transition. A warm
read repeats the counters. A new snapshot starts its own counts.

A resident collection worker accepts `(MemoryRecall profile query k filter selector)`
and `MemoryRecallMany` with a list of queries. To admit zero vectors at ingestion,
use `(load profile dimensions finite rows)` or the corresponding `insert` or
`upsert` form. `(index-fields keys)` chooses which metadata fields the worker
indexes. Other metadata remains readable and filters on it use the source rows.

## Atomic group replacement

`(memory:group-read socket space group)` returns a base containing the store
identity, group, generation, metadata and owned IDs. Prepare replacement rows
before publishing. Then call
`(memory:group-replace socket space base key profile dimensions domain metadata rows)`.
A single durable space transaction replaces the old rows and head and adds an
operation receipt. An empty replacement clears the group's rows. Other groups
and personal rows can coexist. Each group owns its row IDs exclusively. A
collision, stale base or refused batch leaves the previous version readable.
Use the group API for subsequent edits to owned rows.

`memory:group-refresh` packages the read/prepare/publish sequence. Its final
three arguments are caller-supplied functions. The reader receives the group
and returns `(GroupInput bytes)`; the identity function receives those bytes;
the preparer receives the group and the same bytes and returns
`(GroupPrepared metadata rows)`. Include embedding or chunking configuration
in the identity when a configuration change requires reindexing. A matching
identity skips preparation. A failed preparation publishes nothing.

A successful replacement returns `(SpaceCommitted (GroupVersion generation metadata ids))`.
Retain the base, key and payload across an uncertain reply. Resubmitting the
identical prepared command returns its durable result. Reusing the key for a
changed payload is refused. A concurrent write can invalidate the observed
space revision; retry the same prepared command after a definitive revision
conflict. A changed group generation requires a new preparation decision.
Replacements must fit one transaction under the service's configured limits.

The staged asymptotic gate `test-recall-screen-growth` checks counters and
answers at increasing row counts. It also checks a caller scorer with one
score per eligible row and an independent count of tie comparisons.
The resulting `recall-scan-<build-tag>` benchmark accepts row count, width
and query count. Supply `historical` for clustered unit vectors and a paired
incumbent cosine screen, or two little-endian f64 files containing raw rows
and queries. Each timed query is checked against exhaustive scoring, including
the order of equal-distance IDs. The paired incumbent time covers candidate
selection; the candidate time includes exact reranking.

The `test-recall-update-growth` asymptotic gate interleaves public writes and
both recall metrics on two store sizes. It asserts the number of prepared and
removed rows and checks each resulting winner.
