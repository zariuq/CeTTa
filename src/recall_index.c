#include "recall_index.h"
#include "int8_screen_kernel.h"
#include <float.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>

#if defined(__clang__)
#pragma clang fp contract(off)
#elif defined(__GNUC__)
#pragma GCC optimize ("fp-contract=off")
#endif

/* The normalized direction is evaluated using the public raw cosine query's
 * schedule, including its initial division by peak. Keep the wide vectors
 * with their owner. Only surviving rows are revisited. */
typedef struct { double scale, error, length; } Certificate;
typedef struct { const double *raw; double peak, inverse; void *payload; } ExactRow;
/* The initial contiguous run keeps the sequential scan fast. Additional
 * chunks grow without relocating or re-encoding an existing vector. */
enum { MORE_ROWS = 128 };
typedef struct { int8_t *codes; Certificate *cert; ExactRow *exact; } RowBlock;
struct CettaRecallIndex {
    size_t capacity, used, width, extra_count, extra_room;
    uint64_t preparations;
    bool compact;
    RowBlock base, *extra;
    double *scratch;
};
static RowBlock *block_at(const CettaRecallIndex *ix, size_t *row) {
    if (*row < ix->capacity) return (RowBlock *)&ix->base;
    *row -= ix->capacity;
    RowBlock *block=&ix->extra[*row / MORE_ROWS];
    *row %= MORE_ROWS;
    return block;
}
static void free_block(RowBlock b) { free(b.codes); free(b.cert); free(b.exact); }
static bool new_block(RowBlock *b, size_t n, size_t d, bool compact) {
    if (!n) { *b=(RowBlock){0}; return true; }
    if (n>SIZE_MAX/d || n>SIZE_MAX/sizeof(Certificate) || n>SIZE_MAX/sizeof(ExactRow)) return false;
    *b=(RowBlock){.codes=compact ? malloc(n*d) : NULL,.cert=malloc(n*sizeof(*b->cert)),.exact=malloc(n*sizeof(*b->exact))};
    if ((!compact || b->codes) && b->cert && b->exact) return true;
    free_block(*b); *b=(RowBlock){0}; return false;
}
static bool ensure_slot(CettaRecallIndex *ix) {
    if (ix->used<ix->capacity || (ix->used-ix->capacity)/MORE_ROWS<ix->extra_count) return true;
    if (ix->extra_count==ix->extra_room) {
        size_t n=ix->extra_room ? ix->extra_room*2 : 4;
        if (n<=ix->extra_room || n>SIZE_MAX/sizeof(RowBlock)) return false;
        RowBlock *blocks=realloc(ix->extra,n*sizeof(*blocks));
        if (!blocks) return false;
        ix->extra=blocks; ix->extra_room=n;
    }
    if (!new_block(&ix->extra[ix->extra_count], MORE_ROWS,ix->width,ix->compact)) return false;
    ix->extra_count++; return true;
}
static bool direction(const double *x, size_t width, double *u, ExactRow *r, double *length) {
    double peak = 0, sum = 0;
    for (size_t j = 0; j < width; ++j) {
        if (!isfinite(x[j])) return false;
        if (fabs(x[j]) > peak) peak = fabs(x[j]);
    }
    *r = (ExactRow){.raw = x, .peak = peak};
    if (!peak) {
        memset(u, 0, width * sizeof(*u)); *length = 0;
        return true;
    }
    for (size_t j = 0; j < width; ++j) {
        u[j] = x[j] / peak;
        sum += u[j] * u[j];
    }
    double norm = sqrt(sum);
    r->inverse = 1. / norm;
    *length = peak * norm;
    for (size_t j = 0; j < width; ++j) u[j] *= r->inverse;
    return true;
}

CettaRecallIndex *cetta_recall_create(size_t n, size_t d) {
    if (!d || d > SIZE_MAX / sizeof(double) || n > SIZE_MAX / d ||
        n > SIZE_MAX / sizeof(Certificate) || n > SIZE_MAX / sizeof(ExactRow)) return NULL;
    CettaRecallIndex *ix = calloc(1, sizeof(*ix));
    if (!ix) return NULL;
    ix->capacity = n; ix->width = d;
    ix->compact = cetta_int8_screen_admitted(d);
    ix->scratch = malloc(d * sizeof(double));
    if (!ix->scratch || !new_block(&ix->base,n,d,ix->compact)) { cetta_recall_free(ix); return NULL; }
    return ix;
}

void cetta_recall_free(CettaRecallIndex *ix) {
    if (!ix) return;
    free_block(ix->base);
    for (size_t i=0;i<ix->extra_count;i++) free_block(ix->extra[i]);
    free(ix->extra); free(ix->scratch); free(ix);
}

size_t cetta_recall_retained(const CettaRecallIndex *ix) {
    size_t slots=ix->capacity+ix->extra_count*MORE_ROWS;
    size_t bytes=sizeof(*ix)+ix->width*sizeof(double)+ix->extra_room*sizeof(RowBlock)
        + slots*(sizeof(Certificate)+sizeof(ExactRow));
    if (ix->base.codes) bytes+=ix->capacity*ix->width;
    for (size_t b=0;b<ix->extra_count;b++) if (ix->extra[b].codes) bytes+=MORE_ROWS*ix->width;
    return bytes;
}

bool cetta_recall_append(CettaRecallIndex *ix, const double *raw) {
    if (!raw || !ensure_slot(ix)) return false;
    size_t i=ix->used, d=ix->width;
    RowBlock *block=block_at(ix,&i);
    Certificate *c=&block->cert[i];
    *c = (Certificate){0};
    if (!direction(raw, d, ix->scratch, &block->exact[i], &c->length)) return false;
    if (ix->compact && !cetta_int8_screen_admitted(d)) ix->compact = false;
    double copy_norm, norm;
    if (ix->compact) {
        if (!cetta_int8_quantize(ix->scratch, d, block->codes+i*d,
                                &c->scale, &c->error, &copy_norm, &norm)) return false;
        c->error = fmax(c->error, nextafter(copy_norm - 1., INFINITY));
    }
    ix->used++; ix->preparations++;
    return true;
}

uint64_t cetta_recall_preparations(const CettaRecallIndex *ix) {
    return ix->preparations;
}

void cetta_recall_remove(CettaRecallIndex *ix,size_t slot) {
    size_t last=--ix->used;
    if (slot!=last) {
        RowBlock *dest=block_at(ix,&slot), *source=block_at(ix,&last);
        dest->cert[slot]=source->cert[last];
        dest->exact[slot]=source->exact[last];
        if (ix->compact) memcpy(dest->codes+slot*ix->width,source->codes+last*ix->width,ix->width);
    }
    size_t live_blocks=ix->used>ix->capacity ? 1+(ix->used-ix->capacity-1)/MORE_ROWS : 0;
    if (ix->extra_count>live_blocks+1) free_block(ix->extra[--ix->extra_count]);
}

void cetta_recall_attach(CettaRecallIndex *ix,size_t slot,void *payload) {
    RowBlock *block=block_at(ix,&slot); block->exact[slot].payload=payload;
}
void *cetta_recall_payload(const CettaRecallIndex *ix,size_t slot) {
    RowBlock *block=block_at(ix,&slot); return block->exact[slot].payload;
}

static ExactRow exact_at(const CettaRecallIndex *ix,size_t i) {
    RowBlock *block=block_at(ix,&i); return block->exact[i];
}

static bool better(CettaRecallView view, CettaRecallHit a, CettaRecallHit b) {
    if (view.compare_keys) {
        int cmp=view.compare_keys(a.key,b.key);
        if (cmp) return cmp<0;
    } else if (a.distance != b.distance) return a.distance < b.distance;
    return view.tie ? view.tie(view.context, a.row, b.row) < 0 : a.row < b.row;
}

static void sift(CettaRecallHit *heap, size_t n, size_t root, CettaRecallView view, CettaRecallHit value) {
    while (root < n/2) {
        size_t child = root*2+1;
        if (child+1 < n && better(view, heap[child], heap[child+1])) child++;
        if (!better(view, value, heap[child])) break;
        heap[root] = heap[child]; root = child;
    }
    heap[root] = value;
}

static void *offer(CettaRecallHit *heap, size_t *n, size_t k, CettaRecallView view, CettaRecallHit value) {
    if (!k) return value.key;
    if (*n == k) {
        if (!better(view, value, heap[0])) return value.key;
        void *retired=heap[0].key;
        sift(heap, *n, 0, view, value);
        return retired;
    }
    size_t child = (*n)++;
    while (child) {
        size_t parent = (child-1)/2;
        if (!better(view, heap[parent], value)) break;
        heap[child] = heap[parent]; child = parent;
    }
    heap[child] = value;
    return NULL;
}

static void finish(CettaRecallHit *heap, size_t n, CettaRecallView view) {
    while (n > 1) {
        CettaRecallHit root = heap[0], last = heap[--n];
        sift(heap, n, 0, view, last); heap[n] = root;
    }
}

const char *cetta_recall_rank(size_t rows, CettaRecallView view, CettaRecallScore score,
    size_t k, CettaRecallHit *hits, size_t *count, size_t *bad_row, CettaRecallStats *stats) {
    *count = 0; *bad_row = SIZE_MAX; *stats = (CettaRecallStats){0};
    size_t kept = 0;
    for (size_t i = 0; i < rows; ++i) {
        stats->examined++;
        if (view.eligible && !view.eligible(view.context, i)) continue;
        stats->eligible++;
        CettaRecallHit item={.row=i};
        if (!score(view.context, i, &item) || (!view.compare_keys && !isfinite(item.distance))) {
            if (view.drop_key) {
                if (item.key) view.drop_key(view.context,item.key);
                for (size_t j=0;j<kept;j++) view.drop_key(view.context,hits[j].key);
            }
            *bad_row = i; return "invalid-score";
        }
        stats->reranked++;
        void *retired=offer(hits,&kept,k,view,item);
        if (retired && view.drop_key) view.drop_key(view.context,retired);
    }
    finish(hits, kept, view); *count = kept; stats->heap_peak = kept;
    return NULL;
}

static double exact_distance(CettaRecallMetric metric, ExactRow row, const double *query,
    const double *unit_query, size_t d) {
    double sum = 0;
    if (metric == RECALL_SQUARED_L2) {
        for (size_t j = 0; j < d; ++j) { double diff = row.raw[j]-query[j]; sum += diff*diff; }
        return sum;
    }
    for (size_t j = 0; j < d; ++j) sum += ((row.raw[j]/row.peak)*row.inverse)*unit_query[j];
    return 1. - fmax(-1., fmin(1., sum));
}

/* Radius for the dot of the computed unit vectors. Both are of norm at most
 * 2. Cauchy-Schwarz uses the measured norms; the last term covers arithmetic
 * on unit vectors, scale products, and the final endpoints. For squared L2
 * the two rounded lengths and normalization schedules contribute O(d*eps)
 * times (|x|+|q|)^2; this also dominates squared-difference accumulation.
 * Outside the safe exponent range, use the direct reference for that row. */
static void distance_bounds(CettaRecallMetric metric, const Certificate *x, const Certificate *q,
    int32_t dot, double query_factor, double slack, double *lower, double *upper) {
    double center = (x->scale*q->scale)*(double)dot;
    /* The stored error dominates both the row residual and copy_norm - 1.
     * Thus err_x * norm_q + norm_copy_x * err_q <= err_x * (norm_q + err_q) + err_q. */
    double error = x->error * query_factor + q->error + slack;
    if (metric == RECALL_COSINE) {
        *lower = 1.-center-error; *upper = 1.-center+error;
        if (*lower < 0) *lower = 0;
        if (*upper > 2) *upper = 2;
        return;
    }
    double r = x->length, s = q->length;
    if (r > 1e150 || s > 1e150 || (r && r < 1e-140) || (s && s < 1e-140)) {
        *lower = -INFINITY; *upper = INFINITY; return;
    }
    double z = r*r + s*s - (2*r*s)*center;
    double radius = (2*r*s)*error + slack*(r+s)*(r+s) + DBL_MIN;
    *lower = fmax(0., z-radius); *upper = z+radius;
}

const char *cetta_recall_nearest(const CettaRecallIndex *ix, CettaRecallView view,
    CettaRecallMetric metric, const double *query, size_t k, bool reference,
    CettaRecallHit *hits, size_t *count, size_t *bad_row, CettaRecallStats *stats) {
    *count = 0; *bad_row = SIZE_MAX; *stats = (CettaRecallStats){0};
    size_t n = ix->used, d = ix->width, kept = 0;
    bool screened = !reference && k && n && ix->compact && cetta_int8_screen_admitted(d);
    double *unit = malloc(d*sizeof(double));
    int8_t *codes = screened ? malloc(d) : NULL;
    double *bounds = screened ? malloc(n*sizeof(double)) : NULL;
    const char *failure = NULL;
    ExactRow qrow;
    Certificate q = {0};
    if (!unit || (screened && (!codes || !bounds))) { failure="allocation-failure"; goto done; }
    if (!direction(query,d,unit,&qrow,&q.length)) { failure="nonfinite-vector"; goto done; }
    if (metric == RECALL_COSINE && !qrow.peak) { failure="zero-norm"; goto done; }
    uint32_t correction = 0;
    CettaInt8Dot dot = NULL;
    double query_factor = 0;
    if (screened) {
        double copy_norm, norm;
        if (!cetta_int8_quantize(unit,d,codes,&q.scale,&q.error,&copy_norm,&norm)) {
            failure="nonfinite-vector"; goto done;
        }
        query_factor = nextafter(norm + q.error, INFINITY);
        dot = cetta_int8_prepare_dot(codes,d,&correction);
    }
    double slack = (64.*(double)d+128.)*DBL_EPSILON;
    for (size_t first=0;first<n;) {
        size_t start=first;
        const RowBlock *block=block_at(ix,&start);
        size_t available=(first<ix->capacity ? ix->capacity : MORE_ROWS)-start;
        size_t count=n-first<available ? n-first : available;
        for (size_t j=0;j<count;j++) {
            size_t i=first+j, offset=start+j;
            stats->examined++;
            if (view.eligible && !view.eligible(view.context,i)) {
                if (screened) bounds[i] = NAN;
                continue;
            }
            stats->eligible++;
            const Certificate *row=&block->cert[offset];
            if (metric == RECALL_COSINE && !row->length) { *bad_row=i; failure="zero-norm"; goto done; }
            if (screened) {
                double hi;
                int32_t product = dot(block->codes+offset*d, codes, d, correction);
                distance_bounds(metric,row,&q,product,query_factor,slack,&bounds[i],&hi);
                stats->code_bytes += d; stats->certificate_bytes += sizeof(*row);
                /* Equal upper endpoints are interchangeable as witnesses. */
                if (kept < k || hi < hits[0].distance)
                    offer(hits,&kept,k,(CettaRecallView){0},(CettaRecallHit){.row=i,.distance=hi});
            }
        }
        first+=count;
    }
    /* Exact witness distances tighten the kth upper bound. Each witness is
     * removed from the second pass only after its exact value is retained. */
    if (screened && kept) {
        for (size_t j=0;j<kept;j++) {
            size_t i=hits[j].row;
            double value=exact_distance(metric,exact_at(ix,i),query,unit,d);
            stats->reranked++; stats->exact_bytes+=d*sizeof(double);
            if (!isfinite(value)) { *bad_row=i; failure="nonfinite-distance"; goto done; }
            hits[j].distance=value;
            bounds[i]=NAN;
        }
        /* Heapify the k rescored witnesses in place. */
        for (size_t j=kept/2;j>0;j--) sift(hits,kept,j-1,view,hits[j-1]);
    }
    for (size_t i = 0; i < n; ++i) {
        if (screened ? (!kept || !(bounds[i] <= hits[0].distance))
                     : (view.eligible && !view.eligible(view.context,i))) continue;
        double value = exact_distance(metric,exact_at(ix,i),query,unit,d);
        stats->reranked++; stats->exact_bytes += d*sizeof(double);
        if (!isfinite(value)) { *bad_row=i; failure="nonfinite-distance"; goto done; }
        offer(hits,&kept,k,view,(CettaRecallHit){.row=i,.distance=value});
    }
    finish(hits,kept,view); *count = kept; stats->heap_peak = kept;
done:
    free(bounds); free(codes); free(unit);
    return failure;
}
