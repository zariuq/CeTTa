#define _POSIX_C_SOURCE 200809L
#include "library_recall.h"
#include "library_space_service.h"
#include "atom_wire.h"
#include "eval.h"
#include "grounded.h"
#include "recall_index.h"
#include "tensor_dense_v1.h"
#include <math.h>
#include <stdlib.h>
#include <string.h>

static const char kind[] = "recall-index-v1";
typedef struct Record Record;
struct Record {
    Arena owner;
    Atom *record;
    unsigned char *key;
    size_t key_length, slot, position;
    const char *invalid;
    uint64_t priority;
    int64_t shift;
    Record *left, *right, *parent, *sibling;
};
typedef struct {
    Arena owner;
    Atom *profile, *local_source, *local_pattern;
    SpaceReadToken local_read;
    size_t width, count, used, span, invalid;
    uint64_t last_prepared;
    size_t last_removed;
    size_t revision;
    uint64_t serial;
    CettaRecallIndex *index;
    Record **buckets, *order;
    size_t bucket_count, repeated_ids;
    double *zero;
    bool positioned, ordered, poisoned;
    pthread_rwlock_t access;
} Records;

/* Sparse source coordinates. A node exists only for a projected row.
 * Ordered deletion shifts a suffix lazily; bag deletion moves the tail.
 * Source order is independent of the packed vector slots used by the scan. */
static void shift(Record *r,int64_t by) {
    if (r) { r->position=(size_t)((int64_t)r->position+by); r->shift+=by; }
}
static void descend(Record *r) {
    if (r && r->shift) { shift(r->left,r->shift); shift(r->right,r->shift); r->shift=0; }
}
static Record *join(Record *a,Record *b) {
    if (!a || !b) {
        Record *r=a ? a : b;
        if (r) r->parent=NULL;
        return r;
    }
    if (a->priority>b->priority) {
        descend(a); a->right=join(a->right,b); a->right->parent=a; a->parent=NULL; return a;
    }
    descend(b); b->left=join(a,b->left); b->left->parent=b; b->parent=NULL; return b;
}
static void split(Record *r,size_t at,Record **left,Record **right) {
    if (!r) { *left=*right=NULL; return; }
    descend(r); r->parent=NULL;
    if (r->position<at) {
        split(r->right,at,&r->right,right);
        if (r->right) r->right->parent=r;
        *left=r;
    } else {
        split(r->left,at,left,&r->left);
        if (r->left) r->left->parent=r;
        *right=r;
    }
}
static size_t source_position(const Record *r) {
    int64_t n=(int64_t)r->position;
    for (r=r->parent;r;r=r->parent) n+=r->shift;
    return (size_t)n;
}
static void order_slots(const Record *r,size_t *slots,size_t *next) {
    if (!r) return;
    order_slots(r->left,slots,next); slots[(*next)++]=r->slot; order_slots(r->right,slots,next);
}
static uint64_t node_priority(uint64_t serial) {
    uint64_t x=serial+UINT64_C(0x9e3779b97f4a7c15);
    x=(x^(x>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    x=(x^(x>>27))*UINT64_C(0x94d049bb133111eb);
    return x^(x>>31);
}

static bool tag(Atom *a, const char *name, size_t n) {
    return a && a->kind == ATOM_EXPR && a->expr.len == n && atom_is_symbol(a->expr.elems[0],name);
}
static bool natural(Atom *a, size_t *v) {
    if (!a || a->kind != ATOM_GROUNDED || a->ground.gkind != GV_INT || a->ground.ival < 0 ||
        (uint64_t)a->ground.ival > SIZE_MAX) return false;
    *v = (size_t)a->ground.ival; return true;
}
static const double *vector(Atom *a, size_t width) {
    if (!a || a->kind != ATOM_GROUNDED || a->ground.gkind != GV_TENSOR) return NULL;
    CettaDenseTensorV1 *v = a->ground.ptr;
    if (cetta_dense_tensor_v1_dtype(v) != CETTA_DENSE_TENSOR_V1_F64 ||
        cetta_dense_tensor_v1_rank(v) != 1 || cetta_dense_tensor_v1_count(v) != width) return NULL;
    return cetta_dense_tensor_v1_data(v);
}
static Atom *fault(Arena *a, Atom *id, const char *reason) {
    return atom_expr(a,(Atom *[]){atom_symbol(a,"MemoryFailure"),
        id ? atom_deep_copy(a,id) : atom_symbol(a,"query"),atom_symbol(a,reason)},3);
}
static void free_record(Record *r) {
    if (r) { free(r->key); arena_free(&r->owner); free(r); }
}
static Record *record_at(const Records *s,size_t slot) {
    return cetta_recall_payload(s->index,slot);
}
static void release(void *raw) {
    Records *s=raw;
    if (!s) return;
    for (size_t i=0;i<s->used;i++) free_record(record_at(s,i));
    free(s->buckets); free(s->zero); cetta_recall_free(s->index);
    pthread_rwlock_destroy(&s->access); arena_free(&s->owner); free(s);
}
static Records *open_rows(Atom *profile,size_t width,size_t count) {
    if (count>SIZE_MAX/sizeof(Record*) || width>SIZE_MAX/sizeof(double)) return NULL;
    Records *s=calloc(1,sizeof(*s));
    if (!s) return NULL;
    if (pthread_rwlock_init(&s->access,NULL)) { free(s); return NULL; }
    arena_init_detached(&s->owner);
    s->width=width; s->count=count; s->index=cetta_recall_create(count,width);
    s->zero=calloc(width,sizeof(double)); s->profile=atom_deep_copy(&s->owner,profile);
    if (!s->index || !s->zero || !s->profile) { release(s); return NULL; }
    return s;
}
static void storage(const void *raw,CettaStorageCensus *census) {
    const Records *s=raw;
    if (!s || !cetta_storage_object(census,s,sizeof(*s),CETTA_STORAGE_BLOCK)) return;
    if (pthread_rwlock_tryrdlock((pthread_rwlock_t *)&s->access)) {
        cetta_storage_refuse(census,"ProjectionUpdating"); return;
    }
    cetta_storage_array(census,s->buckets,s->bucket_count,sizeof(Record*),0);
    cetta_storage_array(census,s->zero,s->width,sizeof(double),0);
    cetta_storage_object(census,s->index,cetta_recall_retained(s->index),CETTA_STORAGE_BLOCK);
    for (size_t i=0;i<s->used;i++) {
        Record *r=record_at(s,i);
        cetta_storage_object(census,r,sizeof(*r),CETTA_STORAGE_BLOCK);
        cetta_storage_array(census,r->key,r->key_length,1,0); arena_storage_census(&r->owner,census);
    }
    arena_storage_census(&s->owner,census);
    pthread_rwlock_unlock((pthread_rwlock_t *)&s->access);
}
static size_t id_bucket(Record *r,size_t n) { return atom_hash(r->record->expr.elems[1])%n; }
static bool bucket_contains_id(const Record *head, const Record *key) {
    for (const Record *r=head; r; r=r->sibling)
        if (r->key_length==key->key_length && !memcmp(r->key,key->key,key->key_length)) return true;
    return false;
}
static bool reserve_rows(Records *s) {
    if (s->used>=s->bucket_count) {
        size_t rows=s->used>s->count ? s->used : s->count;
        if (rows>(SIZE_MAX-16)/2) return false;
        size_t n=rows*2+16;
        Record **table=calloc(n,sizeof(*table));
        if (!table) return false;
        for (size_t i=0;i<s->used;i++) {
            Record *r=record_at(s,i); size_t b=id_bucket(r,n); r->sibling=table[b]; table[b]=r;
        }
        free(s->buckets); s->buckets=table; s->bucket_count=n;
    }
    return true;
}
static bool put(Records *s,Atom *row,size_t pos) {
    if (!tag(row,"Memory",7) || !reserve_rows(s)) return false;
    Record *r=calloc(1,sizeof(*r));
    if (!r) return false;
    arena_init_detached(&r->owner); arena_set_block_capacity(&r->owner,512);
    r->record=atom_deep_copy(&r->owner,row);
    if (!r->record) goto fail;
    Atom **v=r->record->expr.elems;
    if (cetta_atom_wire_encode(v[1],&r->key,&r->key_length)!=ATOM_WIRE_OK) goto fail;
    const double *data=vector(v[4],s->width);
    if (!atom_eq(v[3],s->profile)) r->invalid="profile-or-dtype";
    else if (!data) r->invalid="dimensions";
    else if (!cetta_recall_append(s->index,data)) {
        for (size_t j=0;j<s->width;j++) if (!isfinite(data[j])) { r->invalid="nonfinite-vector"; break; }
        if (!r->invalid) goto fail;
    }
    if (r->invalid) {
        if (!cetta_recall_append(s->index,s->zero)) goto fail;
        s->invalid++;
    }
    if (s->bucket_count) {
        size_t b=id_bucket(r,s->bucket_count);
        if (bucket_contains_id(s->buckets[b],r)) ++s->repeated_ids;
        r->sibling=s->buckets[b]; s->buckets[b]=r;
    }
    r->slot=s->used; r->position=pos; r->priority=node_priority(s->serial++);
    cetta_recall_attach(s->index,s->used++,r); s->order=join(s->order,r);
    return true;
fail:
    free_record(r); return false;
}
static bool erase_position(Records *s,size_t pos) {
    if (pos>=s->span) return false;
    Record *left,*right,*gone,*tail=NULL;
    split(s->order,pos,&left,&right); split(right,pos+1,&gone,&right);
    if (s->ordered) shift(right,-1);
    else if (pos<s->span-1) {
        split(right,s->span-1,&right,&tail);
        if (tail) { descend(tail); tail->position=pos; right=join(tail,right); }
    }
    s->order=join(left,right); s->span--;
    if (!gone) return true;
    if (s->buckets) {
        Record **link=&s->buckets[id_bucket(gone,s->bucket_count)];
        while (*link!=gone) link=&(*link)->sibling;
        *link=gone->sibling;
        if (bucket_contains_id(s->buckets[id_bucket(gone,s->bucket_count)],gone)) --s->repeated_ids;
    }
    size_t i=gone->slot;
    Record *moved=record_at(s,--s->used); moved->slot=i;
    cetta_recall_remove(s->index,i);
    if (gone->invalid) s->invalid--;
    free_record(gone); s->last_removed++; return true;
}
static bool append(Records *s,Atom *row) {
    if (s->used==s->count) return false;
    size_t position=s->span;
    if (s->positioned) {
        if (!tag(row,"at",3) || !natural(row->expr.elems[1],&position) || position>=s->span ||
            (s->used && position<=record_at(s,s->used-1)->position)) return false;
        row=row->expr.elems[2];
    }
    if (!put(s,row,position)) return false;
    if (!s->positioned) s->span++;
    s->last_prepared=cetta_recall_preparations(s->index);
    return true;
}
static bool word(Atom *a, const char *text) {
    return a && a->kind==ATOM_GROUNDED && a->ground.gkind==GV_STRING &&
        atom_string_len(a)==strlen(text) && memcmp(a->ground.sval,text,strlen(text))==0;
}
static bool matches(Atom *filter, Atom *meta) {
    if (atom_is_symbol(filter,"All")) return true;
    if (tag(filter,"Not",2)) return !matches(filter->expr.elems[1],meta);
    bool conjunction=tag(filter,"And",2);
    if (conjunction || tag(filter,"Or",2)) {
        Atom *parts=filter->expr.elems[1];
        for (size_t i=0;i<parts->expr.len;i++)
            if (matches(parts->expr.elems[i],meta)!=conjunction) return !conjunction;
        return conjunction;
    }
    bool by_kind=tag(filter,"Kind",2), exists=tag(filter,"Exists",2), present=false;
    Atom *key=filter->expr.elems[1];
    if (meta->kind==ATOM_EXPR) for (size_t i=0;i<meta->expr.len;i++) {
        Atom *pair=meta->expr.elems[i];
        if (pair->kind!=ATOM_EXPR || pair->expr.len!=2) continue;
        if (by_kind ? !word(pair->expr.elems[0],"type") : !atom_eq(pair->expr.elems[0],key)) continue;
        present=true;
        if (exists || atom_eq(pair->expr.elems[1],by_kind ? key : filter->expr.elems[2])) return true;
    }
    return by_kind && !present && word(key,"memory");
}
static bool valid_filter(Atom *f) {
    if (atom_is_symbol(f,"All") || tag(f,"Eq",3) || tag(f,"Exists",2) || tag(f,"Kind",2)) return true;
    if (tag(f,"Not",2)) return valid_filter(f->expr.elems[1]);
    if (!tag(f,"And",2) && !tag(f,"Or",2)) return false;
    Atom *list=f->expr.elems[1];
    if (list->kind!=ATOM_EXPR) return false;
    for (size_t i=0;i<list->expr.len;i++) if (!valid_filter(list->expr.elems[i])) return false;
    return true;
}
typedef struct ScoreKey {
    Arena arena;
    ArenaMark empty;
    Atom *value;
    struct ScoreKey *next;
} ScoreKey;
typedef struct {
    Records *s;
    Atom *filter, *scorer, *query, *error;
    Space *space;
    Arena *output;
    Arena callback;
    ScoreKey *unused;
    size_t bad;
    size_t *sequence, *rank;
} Scan;
static bool eligible(void *context,size_t i) {
    Scan *scan=context;
    if (scan->sequence) i=scan->sequence[i];
    Record *r=record_at(scan->s,i);
    if (!matches(scan->filter,r->record->expr.elems[6])) return false;
    if (r->invalid && scan->bad==SIZE_MAX) scan->bad=i;
    return true;
}
static int compare_ids(void *context,size_t i,size_t j) {
    Records *s=((Scan *)context)->s;
    const Record *a=record_at(s,i), *b=record_at(s,j);
    size_t n=a->key_length < b->key_length ? a->key_length : b->key_length;
    int order=memcmp(a->key,b->key,n);
    if (order) return order;
    if (a->key_length!=b->key_length) return a->key_length>b->key_length ? 1 : -1;
    const size_t *rank=((Scan *)context)->rank;
    size_t x=rank ? rank[i] : source_position(a), y=rank ? rank[j] : source_position(b);
    return (x>y)-(x<y);
}
static int compare_keys(const void *left, const void *right) {
    const ScoreKey *a=left,*b=right;
    int order=0;
    /* Each score was admitted by the same numeric order at insertion. */
    (void)grounded_compare_numeric_atoms(a->value,b->value,&order);
    return order;
}
static void recycle_key(void *ctx,void *raw) {
    Scan *s=ctx; ScoreKey *key=raw;
    arena_reset(&key->arena,key->empty);
    key->next=s->unused; s->unused=key;
}
static void release_keys(Scan *s) {
    while (s->unused) {
        ScoreKey *key=s->unused; s->unused=key->next;
        arena_free(&key->arena); free(key);
    }
}
static bool custom_score(void *context,size_t i,CettaRecallHit *hit) {
    Scan *s=context;
    if (s->sequence) i=s->sequence[i];
    hit->row=i;
    if (s->bad!=SIZE_MAX || eval_native_interrupted()) return false;
    Arena *a=&s->callback;
    ArenaMark mark=arena_mark(a);
    Atom **values=NULL,*error=NULL;
    size_t count=0;
    Atom *call=atom_expr(a,(Atom *[]){s->scorer,s->query,record_at(s->s,i)->record},3);
    bool ok=eval_interaction_values(s->space,a,call,&values,&count,&error);
    if (error) s->error=atom_deep_copy(s->output,error);
    if (ok && count==1 && atom_is_error(values[0])) s->error=atom_deep_copy(s->output,values[0]);
    int order;
    ok=ok && count==1 && grounded_compare_numeric_atoms(values[0],values[0],&order) &&
       !(values[0]->kind==ATOM_GROUNDED && values[0]->ground.gkind==GV_FLOAT && !isfinite(values[0]->ground.fval));
    if (ok) {
        ScoreKey *key=s->unused;
        if (key) s->unused=key->next;
        else {
            key=malloc(sizeof(*key));
            if (key) { arena_init_detached(&key->arena); key->empty=arena_mark(&key->arena); }
        }
        if (!key) ok=false;
        else {
            hit->key=key;
            key->value=atom_deep_copy(&key->arena,values[0]);
            ok=key->value!=NULL;
        }
    }
    free(values); arena_reset(a,mark); return ok;
}
/* Build the inverse slot map from the sparse tree in one pass. Its storage
 * scales with matching occurrences even when the owner has many other rows. */
typedef struct { size_t position, slot_plus_one; } OrderEntry;
static OrderEntry *order_entry(OrderEntry *map,size_t mask,size_t position) {
    size_t i=(size_t)node_priority(position)&mask;
    while (map[i].slot_plus_one && map[i].position!=position) i=(i+1)&mask;
    return &map[i];
}
static void index_positions(const Record *root,int64_t shift,OrderEntry *map,size_t mask) {
    if (!root) return;
    size_t at=(size_t)((int64_t)root->position+shift);
    *order_entry(map,mask,at)=(OrderEntry){at,root->slot+1};
    shift+=root->shift;
    index_positions(root->left,shift,map,mask);
    index_positions(root->right,shift,map,mask);
}
static void free_order(Scan *scan) {
    free(scan->sequence); free(scan->rank);
}
static bool add_ordinal(Scan *scan,OrderEntry *map,size_t mask,size_t ordinal,size_t position) {
    size_t key=order_entry(map,mask,position)->slot_plus_one;
    if (!key || ordinal>=scan->s->used || scan->rank[key-1]!=SIZE_MAX) return false;
    scan->rank[key-1]=ordinal;
    if (scan->sequence) scan->sequence[ordinal]=key-1;
    return true;
}

/* Physical slots transport edits. An indexed query may enumerate those slots
 * in another order. Validate the entire permutation before any user callback. */
static Atom *prepare_order(Scan *scan,bool iterate,Atom *owner_order) {
    Records *s=scan->s;
    if (!s->used || (!iterate && !s->repeated_ids)) return NULL;
    if (s->positioned && !owner_order)
        return atom_expr2(scan->output,atom_symbol(scan->output,"RecallOrderRequired"),atom_int(scan->output,s->revision));
    if (iterate) {
        scan->sequence=malloc(s->used*sizeof(*scan->sequence));
        if (!scan->sequence) return fault(scan->output,NULL,"allocation-failure");
    }
    SpaceOccurrenceCursor cursor; space_occurrence_cursor_init_empty(&cursor);
    bool local=s->local_source!=NULL;
    if (local && (!space_read_token_is_current(s->local_read) ||
        !space_occurrence_cursor_init(eval_operand_space(s->local_source,false),s->local_pattern,&cursor))) {
        space_occurrence_cursor_release(&cursor);
        return fault(scan->output,NULL,"stale-order");
    }
    bool slots=local ? space_occurrence_cursor_in_slot_order(&cursor) :
                      !owner_order || atom_is_symbol(owner_order,"slot-order");
    bool valid=true;
    if (slots) {
        if (iterate) { size_t n=0; order_slots(s->order,scan->sequence,&n); valid=n==s->used; }
    } else {
        size_t capacity=1;
        while (capacity<=s->used && capacity<=SIZE_MAX/2) capacity*=2;
        if (capacity<=s->used || capacity>SIZE_MAX/2/sizeof(OrderEntry)) {
            space_occurrence_cursor_release(&cursor); return fault(scan->output,NULL,"capacity");
        }
        capacity*=2;
        size_t mask=capacity-1;
        OrderEntry *map=calloc(capacity,sizeof(*map));
        scan->rank=malloc(s->used*sizeof(*scan->rank));
        if (!map || !scan->rank) {
            free(map); space_occurrence_cursor_release(&cursor); return fault(scan->output,NULL,"allocation-failure");
        }
        index_positions(s->order,0,map,mask);
        for (size_t i=0;i<s->used;i++) scan->rank[i]=SIZE_MAX;
        if (local) {
            CettaIndex at; size_t n=0; SpaceOccurrenceCursorStep step;
            while ((step=space_occurrence_cursor_next(&cursor,&at,NULL))==SPACE_OCCURRENCE_CURSOR_ITEM)
                if (!add_ordinal(scan,map,mask,n++,at)) { valid=false; break; }
            valid=valid && step==SPACE_OCCURRENCE_CURSOR_END && n==s->used;
        } else if (owner_order->kind==ATOM_GROUNDED && owner_order->ground.gkind==GV_TENSOR) {
            CettaDenseTensorV1 *packed=owner_order->ground.ptr;
            valid=cetta_dense_tensor_v1_dtype(packed)==CETTA_DENSE_TENSOR_V1_I64 &&
                  cetta_dense_tensor_v1_rank(packed)==1 && cetta_dense_tensor_v1_count(packed)==s->used;
            const int64_t *positions=cetta_dense_tensor_v1_data(packed);
            for (size_t i=0;valid && i<s->used;i++)
                valid=positions[i]>=0 && (uint64_t)positions[i]<=SIZE_MAX &&
                      add_ordinal(scan,map,mask,i,(size_t)positions[i]);
        } else {
            valid=owner_order->kind==ATOM_EXPR && owner_order->expr.len==s->used;
            for (size_t i=0;valid && i<s->used;i++) {
                size_t at;
                valid=natural(owner_order->expr.elems[i],&at) && add_ordinal(scan,map,mask,i,at);
            }
        }
        free(map);
    }
    space_occurrence_cursor_release(&cursor);
    if (local && !space_read_token_is_current(s->local_read)) valid=false;
    return valid ? NULL : fault(scan->output,NULL,"invalid-owner-order");
}
static Atom *search(Arena *a,Space *space,Records *s,Atom *query,Atom *karg,Atom *filter,Atom *selector,Atom *owner_order) {
    if (s->used!=s->count || s->poisoned) return fault(a,NULL,"incomplete-index");
    if (!valid_filter(filter)) return fault(a,NULL,"invalid-filter");
    Scan scan={.s=s,.filter=filter,.space=space,.output=a,.query=query,.bad=SIZE_MAX};
    bool maintenance=tag(selector,"Maintenance",2);
    if (maintenance) selector=selector->expr.elems[1];
    bool reference=tag(selector,"Reference",2);
    if (reference) selector=selector->expr.elems[1];
    bool iterate=tag(selector,"RankBy",2) || atom_is_symbol(selector,"eligible");
    Atom *order_error=prepare_order(&scan,iterate,owner_order);
    if (order_error) { free_order(&scan); return order_error; }
    if (atom_is_symbol(selector,"eligible")) {
        Atom **rows=s->count ? malloc(s->count*sizeof(*rows)) : NULL;
        if (s->count && !rows) { free_order(&scan); return fault(a,NULL,"allocation-failure"); }
        CettaExprLen n=0;
        for (size_t i=0;i<s->count;i++) if (eligible(&scan,i))
            rows[n++]=atom_deep_copy(a,record_at(s,scan.sequence[i])->record);
        Atom *result=atom_expr(a,rows,n); free(rows); free_order(&scan);
        if (scan.bad!=SIZE_MAX) return fault(a,record_at(s,scan.bad)->record->expr.elems[1],record_at(s,scan.bad)->invalid);
        return result;
    }
    size_t k;
    if (!natural(karg,&k)) { free_order(&scan); return fault(a,NULL,"invalid-count"); }
    size_t cap=k<s->count ? k : s->count;
    CettaRecallHit *hits=cap ? malloc(cap*sizeof(*hits)) : NULL;
    if (cap && !hits) { free_order(&scan); return fault(a,NULL,"allocation-failure"); }
    CettaRecallView view={.context=&scan,.eligible=(!s->invalid && atom_is_symbol(filter,"All")) ? NULL : eligible,.tie=compare_ids};
    CettaRecallStats stats;
    size_t count=0,bad=SIZE_MAX; const char *failure=NULL;
    if (tag(selector,"RankBy",2)) {
        scan.scorer=selector->expr.elems[1];
        view.compare_keys=compare_keys; view.drop_key=recycle_key;
        arena_init_detached(&scan.callback);
        failure=cetta_recall_rank(s->count,view,custom_score,k,hits,&count,&bad,&stats);
        arena_free(&scan.callback);
    } else {
        const double *q=vector(query,s->width);
        bool cosine=atom_is_symbol(selector,"memory:nearest-cosine");
        if (!cosine && !atom_is_symbol(selector,"memory:nearest-l2")) failure="unknown-metric";
        else if (!q) failure="dimensions";
        else failure=cetta_recall_nearest(s->index,view,cosine ? RECALL_COSINE : RECALL_SQUARED_L2,
                                          q,k,reference,hits,&count,&bad,&stats);
    }
    if (scan.sequence && bad!=SIZE_MAX) bad=scan.sequence[bad];
    free_order(&scan);
    if (scan.bad!=SIZE_MAX) { bad=scan.bad; failure=record_at(s,bad)->invalid; }
    if (failure) {
        for (size_t i=0;i<count;i++) if (hits[i].key) recycle_key(&scan,hits[i].key);
        release_keys(&scan); free(hits); return scan.error ? scan.error : fault(a,bad==SIZE_MAX ? NULL : record_at(s,bad)->record->expr.elems[1],failure);
    }
    Atom **items=count ? malloc(count*sizeof(*items)) : NULL;
    if (count && !items) {
        for (size_t i=0;i<count;i++) if (hits[i].key) recycle_key(&scan,hits[i].key);
        release_keys(&scan); free(hits); return fault(a,NULL,"allocation-failure");
    }
    for (size_t i=0;i<count;i++) {
        Atom **row=record_at(s,hits[i].row)->record->expr.elems;
        Atom *info=atom_expr(a,(Atom *[]){atom_symbol(a,"MemoryInfo"),atom_deep_copy(a,row[1]),
            atom_deep_copy(a,row[2]),atom_deep_copy(a,row[5]),atom_deep_copy(a,row[6])},5);
        ScoreKey *key=hits[i].key;
        Atom *score=key ? atom_deep_copy(a,key->value) : atom_float(a,hits[i].distance);
        items[i]=atom_expr2(a,score,info);
        if (key) recycle_key(&scan,key);
    }
    Atom *result=atom_expr(a,items,(CettaExprLen)count);
    release_keys(&scan); free(items); free(hits);
    Atom *counters=atom_expr(a,(Atom *[]){atom_symbol(a,"RecallStats"),atom_int(a,stats.examined),
        atom_int(a,stats.eligible),atom_int(a,stats.reranked),atom_int(a,stats.code_bytes),
        atom_int(a,stats.certificate_bytes),atom_int(a,stats.exact_bytes),atom_int(a,stats.heap_peak)},8);
    Atom *answer=atom_expr3(a,atom_symbol(a,"RecallAnswer"),result,counters);
    if (!maintenance) return answer;
    return atom_expr(a,(Atom *[]){atom_symbol(a,"RecallMaintenance"),atom_int(a,cetta_recall_preparations(s->index)),
        atom_int(a,s->last_prepared),atom_int(a,s->last_removed),answer},5);
}

static bool apply_edit(Records *s,Atom *op,bool local) {
    if (atom_is_symbol(op,"skip")) { s->span++; return true; }
    if (tag(op,local ? "add" : "put",2)) {
        if (!put(s,op->expr.elems[1],s->span)) return false;
        s->span++; return true;
    }
    if (!local) {
        size_t pos;
        return tag(op,"erase",2) && natural(op->expr.elems[1],&pos) && erase_position(s,pos);
    }
    if (!tag(op,"remove",2) || !tag(op->expr.elems[1],"Memory",7)) return false;
    Atom *old=op->expr.elems[1];
    size_t pos=SIZE_MAX;
    if (s->bucket_count) for (Record *r=s->buckets[atom_hash(old->expr.elems[1])%s->bucket_count];r;r=r->sibling)
        if (atom_eq(r->record,old)) {
            size_t p=source_position(r);
            if (p<pos) pos=p;
        }
    return pos==SIZE_MAX || erase_position(s,pos);
}
static Atom *apply_changes(Arena *a,Records *s,Atom **args,bool local) {
    size_t before,after,span;
    Atom *batches=args[5];
    if (s->poisoned || local==s->positioned || s->used!=s->count || !natural(args[2],&before) ||
        !natural(args[3],&after) || after<=before || s->revision!=before ||
        batches->kind!=ATOM_EXPR) return fault(a,NULL,"stale-projection");
    if (local && args[4]->kind==ATOM_GROUNDED && args[4]->ground.gkind==GV_SPACE)
        span=space_length64(eval_operand_space(args[4],false));
    else if (!natural(args[4],&span)) return fault(a,NULL,"invalid-projection-span");
    uint64_t old=cetta_recall_preparations(s->index);
    s->last_removed=0;
    for (size_t b=(!local && batches->expr.len && atom_is_symbol(batches->expr.elems[0],"edits"));b<batches->expr.len;b++) {
        Atom *ops=batches->expr.elems[b];
        if (ops->kind!=ATOM_EXPR) goto invalid;
        for (size_t i=0;i<ops->expr.len;i++) if (!apply_edit(s,ops->expr.elems[i],local)) goto invalid;
    }
    if (s->span!=span) goto invalid;
    if (local && s->local_source) s->local_read=space_read_token(eval_operand_space(s->local_source,false));
    s->revision=after; s->last_prepared=cetta_recall_preparations(s->index)-old; s->count=s->used;
    return atom_int(a,s->count);
invalid:
    s->poisoned=true; return fault(a,NULL,"incomplete-projection-change");
}

/* The service reply is a read-authorized, boot-scoped edit sequence. Consume
 * it directly so the evaluator never expands individual update payloads. */
static Atom *projected_query(Arena *a, Space *space, Records *s, Atom **args) {
    Atom *reply=args[5], *retry=atom_symbol(a,"Reopen");
    if (!tag(reply,"reply",4) || !atom_is_symbol(reply->expr.elems[2],"ok")) return retry;
    Atom *p=reply->expr.elems[3];
    if (!tag(p,"projection",5) || !atom_eq(args[3],p->expr.elems[1]) || !atom_eq(args[4],p->expr.elems[2])) return retry;
    Atom *handle=p->expr.elems[3], *edits=p->expr.elems[4];
    size_t before,rev,limit;
    if (!tag(handle,"space",8) || !natural(args[2],&before) || !natural(handle->expr.elems[6],&rev) ||
        !natural(args[6],&limit)) return retry;
    bool changed=edits->kind==ATOM_EXPR && edits->expr.len && atom_is_symbol(edits->expr.elems[0],"edits");
    if (!changed && !atom_is_symbol(edits,"current")) return retry;
    if (changed) {
        if (pthread_rwlock_trywrlock(&s->access)) return retry;
        Atom *call[]={NULL,NULL,args[2],handle->expr.elems[6],handle->expr.elems[7],edits};
        Atom *updated=apply_changes(a,s,call,false);
        pthread_rwlock_unlock(&s->access);
        if (tag(updated,"MemoryFailure",3)) return retry;
    }
    if (pthread_rwlock_tryrdlock(&s->access)) return retry;
    Atom *answer=retry;
    if (!s->poisoned && s->revision==rev && (changed || before==rev)) {
        if (s->count>limit) answer=atom_expr(a,(Atom *[]){atom_symbol(a,"reply"),atom_deep_copy(a,reply->expr.elems[1]),
                                  atom_symbol(a,"error"),atom_symbol(a,"query-row-limit")},4);
        else {
            Atom *method=args[10];
            bool measured=tag(method,"Measured",2);
            if (measured) method=method->expr.elems[1];
            bool native=measured || tag(method,"RankBy",2) || tag(method,"Reference",2) || tag(method,"Maintenance",2)
                || atom_is_symbol(method,"memory:nearest-cosine") || atom_is_symbol(method,"memory:nearest-l2");
            answer=search(a,space,s,args[7],args[8],args[9],native ? method : atom_symbol(a,"eligible"),NULL);
            if (native && !measured && tag(answer,"RecallAnswer",3)) answer=answer->expr.elems[1];
            else if (!native && !tag(answer,"MemoryFailure",3) && !tag(answer,"RecallOrderRequired",2)) answer=atom_expr2(a,atom_symbol(a,"RecallRows"),answer);
        }
    }
    pthread_rwlock_unlock(&s->access);
    return answer;
}

/* Reuse the normal space transport and request identity. The decoded edit
 * body stays in a temporary arena; only selected answers leave this call. */
static Atom *live_query(CettaLibraryContext *ctx,Space *space,Arena *a,Records *s,Atom **args) {
    Atom *handle=args[3];
    if (!tag(handle,"space",8) || pthread_rwlock_tryrdlock(&s->access)) return atom_symbol(a,"Reopen");
    size_t before=s->revision;
    pthread_rwlock_unlock(&s->access);
    Arena scratch; arena_init_detached(&scratch);
    Atom *rev=atom_int(&scratch,before);
    Atom *since=atom_expr(&scratch,(Atom *[]){atom_symbol(&scratch,"since"),args[4],args[5],rev},4);
    Atom *rid=cetta_space_service_dispatch(ctx,&scratch,atom_symbol(&scratch,"__cetta_lib_space_id"),NULL,0);
    Atom *req=atom_expr(&scratch,(Atom *[]){atom_symbol(&scratch,"request"),rid,atom_symbol(&scratch,"project-since"),
                 handle->expr.elems[1],handle->expr.elems[2],args[6],args[7],since,
                 atom_symbol(&scratch,"Memory"),atom_symbol(&scratch,"MemoryProfile")},10);
    Atom *reply=cetta_space_service_dispatch(ctx,&scratch,atom_symbol(&scratch,"__cetta_lib_space_call"),
                 (Atom *[]){args[2],req,atom_int(&scratch,5000)},3);
    Atom *params[]={NULL,NULL,rev,args[4],args[5],reply,args[6],args[8],args[9],args[10],args[11]};
    Atom *answer=projected_query(a,space,s,params);
    if (tag(answer,"RecallOrderRequired",2))
        answer=atom_expr(a,(Atom *[]){answer->expr.elems[0],answer->expr.elems[1],
            atom_deep_copy(a,args[4]),atom_deep_copy(a,args[1])},4);
    arena_free(&scratch);
    return answer;
}

Atom *cetta_recall_dispatch(CettaLibraryContext *ctx,Space *space,Arena *a,Atom **args,uint32_t n) {
    if (!n) return fault(a,NULL,"invalid-command");
    bool from_space=atom_is_symbol(args[0],"from-space");
    bool layout=atom_is_symbol(args[0],"layout");
    if ((from_space && (n==4 || n==5)) || (atom_is_symbol(args[0],"new") && n==4) || (layout && n==7)) {
        size_t width,count;
        Space *source=NULL;
        if (!natural(args[2],&width) || !width) return fault(a,NULL,"dimensions");
        if (from_space) {
            if (args[3]->kind!=ATOM_GROUNDED || args[3]->ground.gkind!=GV_SPACE) return fault(a,NULL,"invalid-space");
            source=eval_operand_space(args[3],false); count=space_length64(source);
        } else if (!natural(args[3],&count)) return fault(a,NULL,"invalid-count");
        if (count>UINT32_MAX) return fault(a,NULL,"capacity");
        Records *s=open_rows(args[1],width,count);
        if (!s) return fault(a,NULL,"allocation-failure");
        if (layout) {
            size_t revision;
            if (!natural(args[4],&s->span) || !natural(args[5],&revision)) { release(s); return fault(a,NULL,"invalid-layout"); }
            s->revision=revision; s->positioned=true; s->ordered=atom_is_symbol(args[6],"native-ordered");
        } else if (from_space) {
            s->ordered=space_is_ordered(source);
            s->local_source=atom_deep_copy(&s->owner,args[3]);
            if (n==5) s->local_pattern=atom_deep_copy(&s->owner,args[4]);
            else {
                Atom *parts[7]={atom_symbol(&s->owner,"Memory")};
                const char *names[]={"id","rev","profile","vector","doc","meta"};
                for (size_t i=0;i<6;i++) parts[i+1]=atom_var(&s->owner,names[i]);
                s->local_pattern=atom_expr(&s->owner,parts,7);
            }
            s->local_read=space_read_token(source);
            SpaceOccurrenceCursor cursor;
            space_occurrence_cursor_init_empty(&cursor);
            bool ready = space_occurrence_cursor_init_scan(source, &cursor);
            SpaceOccurrenceCursorStep step = SPACE_OCCURRENCE_CURSOR_END;
            CettaIndex at;
            while (ready && (step=space_occurrence_cursor_next(&cursor,&at,NULL))==SPACE_OCCURRENCE_CURSOR_ITEM)
                ready=append(s,space_occurrence_cursor_atom(&cursor,at));
            space_occurrence_cursor_release(&cursor);
            if (!ready || step!=SPACE_OCCURRENCE_CURSOR_END || s->used!=count) {
                release(s); return fault(a,NULL,"incomplete-source");
            }
        }
        uint64_t id;
        if (!cetta_native_handle_alloc(ctx,kind,s,release,&id)) { release(s); return fault(a,NULL,"allocation-failure"); }
        if (!cetta_native_handle_set_storage(ctx,kind,id,storage)) {
            cetta_native_handle_close(ctx,kind,id); return fault(a,NULL,"allocation-failure");
        }
        /* Its own lock orders the operations: a query may run a scoring
         * function of the program's. */
        (void)cetta_native_handle_set_turn(ctx,kind,id,NULL);
        Atom *h=cetta_native_handle_owned_atom(ctx,a,kind,id);
        if (!h) { cetta_native_handle_close(ctx,kind,id); return fault(a,NULL,"allocation-failure"); }
        return h;
    }
    if (n<2) return fault(a,NULL,"invalid-command");
    bool add=atom_is_symbol(args[0],"append"), bind=atom_is_symbol(args[0],"bind");
    bool local=atom_is_symbol(args[0],"local");
    bool writer=add || bind || local;
    CettaNativeHandleUse use={0};
    if (!cetta_native_handle_acquire_owned(ctx,kind,args[1],CETTA_NATIVE_HANDLE_USE_LIFETIME,&use))
        return fault(a,NULL,"closed-or-busy-index");
    Records *s=cetta_native_handle_use_resource(&use);
    if (atom_is_symbol(args[0],"live") && n==12) {
        Atom *answer=live_query(ctx,space,a,s,args);
        cetta_native_handle_use_release(&use); return answer;
    }
    Atom *result;
    int lock=writer ? pthread_rwlock_trywrlock(&s->access) : pthread_rwlock_tryrdlock(&s->access);
    if (lock) result=fault(a,NULL,"busy-projection");
    else {
        if (add && n==3 && args[2]->kind==ATOM_EXPR && !s->poisoned) {
            for (size_t i=0;i<args[2]->expr.len;i++) if (!append(s,args[2]->expr.elems[i])) { s->poisoned=true; break; }
            result=s->poisoned ? fault(a,NULL,"invalid-record") : atom_int(a,s->used);
        } else if (bind && n==3 && !s->positioned && s->used==s->count && natural(args[2],&s->revision))
            result=atom_int(a,s->count);
        else if (local && n==6) result=apply_changes(a,s,args,true);
        else if (atom_is_symbol(args[0],"query") && (n==6 || n==7 || n==8)) {
            size_t rev;
            result=n>=7 && (!natural(args[6],&rev) || rev!=s->revision) ? fault(a,NULL,"stale-projection")
                : search(a,space,s,args[2],args[3],args[4],args[5],n==8 ? args[7] : NULL);
        } else result=fault(a,NULL,"invalid-command");
        pthread_rwlock_unlock(&s->access);
    }
    cetta_native_handle_use_release(&use);
    return result;
}
