/* Pure in-memory MIR JIT runtime for Cesta-admitted C11 units and
   build-time admitted `--instantiable` templates.
   Zero subprocess primitives (no fork/execvp/system/popen/mkdtemp): safe to
   link directly into host runtimes such as CeTTa opt. */
#define _POSIX_C_SOURCE 200809L
#define _DEFAULT_SOURCE
#include "cesta_mir.h"
#include "cesta.h"
#include "digest.h"
#include "jit_params.h"
#include "mir.h"
#include "mir-gen.h"
#include "c2mir.h"

#include <limits.h>
#include <setjmp.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

typedef struct {
    char *name;
    bool pure;
    void *addr;
} MirExport;

/* ---- MIR_init2 byte-accounting heap & code allocators -------------------- */

typedef struct {
    void *ptr;
    size_t size;
    unsigned char state; /* 0 = empty, 1 = used, 2 = tombstone */
} AllocSlot;

typedef struct {
    size_t size;
    size_t pad; /* preserves 16-byte max_align_t alignment */
} DefaultAllocHdr;

typedef struct {
    struct MIR_alloc mir_alloc;
    struct MIR_code_alloc mir_code_alloc;
    bool has_custom_heap;
    CeMirHeapAlloc custom_heap;
    bool has_custom_code;
    CeMirCodeAlloc custom_code;
    size_t max_heap_bytes;
    size_t max_code_bytes;
    size_t heap_bytes;
    size_t heap_peak_bytes;
    size_t code_bytes;
    size_t code_peak_bytes;
    /* Open-addressed pointer->size map used only when custom_heap is supplied. */
    AllocSlot *slots;
    size_t slot_cap;
    size_t slot_used;
    size_t slot_filled;
} CeMirAllocState;

struct CeMirModule {
    MIR_context_t ctx;
    CeMirAllocState *alloc_state;
    bool gen_inited;
    FILE *debug_file;
    MirExport *exports;
    size_t nexports;
};

static size_t ptr_hash(const void *p) {
    uintptr_t x = (uintptr_t)p;
    x ^= x >> 33;
    x *= (uintptr_t)0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    x *= (uintptr_t)0xc4ceb9fe1a85ec53ULL;
    x ^= x >> 33;
    return (size_t)x;
}

static bool ptr_map_grow(CeMirAllocState *st) {
    size_t new_cap = st->slot_cap ? st->slot_cap * 2u : 256u;
    AllocSlot *ns = calloc(new_cap,sizeof(*ns));
    if (!ns) return false;
    size_t mask = new_cap - 1u;
    for (size_t i = 0; i < st->slot_cap; ++i) {
        if (st->slots[i].state != 1) continue;
        size_t idx = ptr_hash(st->slots[i].ptr) & mask;
        while (ns[idx].state == 1) idx = (idx + 1u) & mask;
        ns[idx] = st->slots[i];
    }
    free(st->slots);
    st->slots = ns;
    st->slot_cap = new_cap;
    st->slot_filled = st->slot_used;
    return true;
}

static bool ptr_map_put(CeMirAllocState *st, void *ptr, size_t size) {
    if (!st->slot_cap || (st->slot_filled + 1u) * 10u >= st->slot_cap * 7u) {
        if (!ptr_map_grow(st)) return false;
    }
    size_t mask = st->slot_cap - 1u;
    size_t idx = ptr_hash(ptr) & mask;
    size_t tomb = SIZE_MAX;
    for (;;) {
        if (st->slots[idx].state == 0) {
            size_t dst = tomb != SIZE_MAX ? tomb : idx;
            if (tomb == SIZE_MAX) ++st->slot_filled;
            st->slots[dst] = (AllocSlot){ptr,size,1};
            ++st->slot_used;
            return true;
        }
        if (st->slots[idx].state == 2) {
            if (tomb == SIZE_MAX) tomb = idx;
        } else if (st->slots[idx].ptr == ptr) {
            st->slots[idx].size = size;
            return true;
        }
        idx = (idx + 1u) & mask;
    }
}

static bool ptr_map_take(CeMirAllocState *st, void *ptr, size_t *out_size) {
    if (!st->slot_cap) return false;
    size_t mask = st->slot_cap - 1u;
    size_t idx = ptr_hash(ptr) & mask;
    for (;;) {
        if (st->slots[idx].state == 0) return false;
        if (st->slots[idx].state == 1 && st->slots[idx].ptr == ptr) {
            *out_size = st->slots[idx].size;
            st->slots[idx].state = 2;
            st->slots[idx].ptr = NULL;
            --st->slot_used;
            return true;
        }
        idx = (idx + 1u) & mask;
    }
}

static bool heap_charge(CeMirAllocState *st, size_t delta) {
    if (delta > SIZE_MAX - st->heap_bytes) return false;
    st->heap_bytes += delta;
    if (st->heap_bytes > st->heap_peak_bytes) st->heap_peak_bytes = st->heap_bytes;
    return true;
}

static void heap_credit(CeMirAllocState *st, size_t delta) {
    st->heap_bytes = delta <= st->heap_bytes ? st->heap_bytes - delta : 0u;
}

static void *tracked_malloc(size_t size, void *ud) {
    CeMirAllocState *st = (CeMirAllocState *)ud;
    if (size > SIZE_MAX - sizeof(DefaultAllocHdr)) return NULL;
    if (!heap_charge(st,size)) return NULL;
    if (st->has_custom_heap) {
        void *p = st->custom_heap.malloc_fn(size,st->custom_heap.user_data);
        if (!p || !ptr_map_put(st,p,size)) {
            if (p) st->custom_heap.free_fn(p,st->custom_heap.user_data);
            heap_credit(st,size);
            return NULL;
        }
        return p;
    }
    DefaultAllocHdr *h = malloc(sizeof(*h) + size);
    if (!h) { heap_credit(st,size); return NULL; }
    h->size = size;
    h->pad = 0u;
    return (void *)(h + 1);
}

static void *tracked_calloc(size_t num, size_t size, void *ud) {
    CeMirAllocState *st = (CeMirAllocState *)ud;
    if (num && size > (SIZE_MAX - sizeof(DefaultAllocHdr)) / num) return NULL;
    size_t total = num * size;
    if (!heap_charge(st,total)) return NULL;
    if (st->has_custom_heap) {
        void *p = st->custom_heap.calloc_fn(num,size,st->custom_heap.user_data);
        if (!p || !ptr_map_put(st,p,total)) {
            if (p) st->custom_heap.free_fn(p,st->custom_heap.user_data);
            heap_credit(st,total);
            return NULL;
        }
        return p;
    }
    DefaultAllocHdr *h = calloc(1,sizeof(*h) + total);
    if (!h) { heap_credit(st,total); return NULL; }
    h->size = total;
    h->pad = 0u;
    return (void *)(h + 1);
}

static void *tracked_realloc(void *ptr, size_t old_size, size_t new_size, void *ud) {
    CeMirAllocState *st = (CeMirAllocState *)ud;
    if (!ptr) return tracked_malloc(new_size,ud);
    if (new_size > SIZE_MAX - sizeof(DefaultAllocHdr)) return NULL;
    if (st->has_custom_heap) {
        size_t tracked_old = old_size;
        bool had = ptr_map_take(st,ptr,&tracked_old);
        size_t cur_old = had ? tracked_old : old_size;
        if (new_size > cur_old && !heap_charge(st,new_size - cur_old)) {
            if (had) ptr_map_put(st,ptr,cur_old);
            return NULL;
        }
        void *p = st->custom_heap.realloc_fn(ptr,old_size,new_size,st->custom_heap.user_data);
        if (!p) {
            if (new_size > cur_old) heap_credit(st,new_size - cur_old);
            if (had) ptr_map_put(st,ptr,cur_old);
            return NULL;
        }
        if (new_size < cur_old) heap_credit(st,cur_old - new_size);
        if (!ptr_map_put(st,p,new_size)) {
            /* Allocation succeeded; keep live accounting conservative. */
        }
        return p;
    }
    DefaultAllocHdr *oh = ((DefaultAllocHdr *)ptr) - 1;
    size_t cur_old = oh->size;
    if (new_size > cur_old && !heap_charge(st,new_size - cur_old)) return NULL;
    DefaultAllocHdr *nh = realloc(oh,sizeof(*nh) + new_size);
    if (!nh) {
        if (new_size > cur_old) heap_credit(st,new_size - cur_old);
        return NULL;
    }
    if (new_size < cur_old) heap_credit(st,cur_old - new_size);
    nh->size = new_size;
    nh->pad = 0u;
    return (void *)(nh + 1);
}

static void tracked_free(void *ptr, void *ud) {
    CeMirAllocState *st = (CeMirAllocState *)ud;
    if (!ptr) return;
    if (st->has_custom_heap) {
        size_t sz = 0u;
        if (ptr_map_take(st,ptr,&sz)) heap_credit(st,sz);
        st->custom_heap.free_fn(ptr,st->custom_heap.user_data);
        return;
    }
    DefaultAllocHdr *h = ((DefaultAllocHdr *)ptr) - 1;
    heap_credit(st,h->size);
    free(h);
}

static void *tracked_mem_map(size_t len, void *ud) {
    CeMirAllocState *st = (CeMirAllocState *)ud;
    if (len > SIZE_MAX - st->code_bytes) return NULL;
    /* MIR's code_init() speculatively requests a 128 MiB virtual reserve per
       context and gracefully falls back to exact page-granularity mappings if
       that speculative reserve returns NULL. Skip >=16 MiB reserves so caching
       many small JIT regions never consumes gigabytes of virtual address space. */
    if (st->code_bytes == 0u && len >= (16u * 1024u * 1024u)) return NULL;
    void *p = NULL;
    if (st->has_custom_code) {
        p = st->custom_code.mem_map(len,st->custom_code.user_data);
        if (!p) return NULL;
    } else {
        p = mmap(NULL,len,PROT_EXEC,MAP_PRIVATE | MAP_ANONYMOUS,-1,0);
        if (p == (void *)-1) return NULL;
    }
    st->code_bytes += len;
    if (st->code_bytes > st->code_peak_bytes) st->code_peak_bytes = st->code_bytes;
    return p;
}

static int tracked_mem_unmap(void *addr, size_t len, void *ud) {
    CeMirAllocState *st = (CeMirAllocState *)ud;
    st->code_bytes = len <= st->code_bytes ? st->code_bytes - len : 0u;
    if (st->has_custom_code) return st->custom_code.mem_unmap(addr,len,st->custom_code.user_data);
    return munmap(addr,len);
}

static int tracked_mem_protect(void *addr, size_t len, MIR_mem_protect_t prot, void *ud) {
    CeMirAllocState *st = (CeMirAllocState *)ud;
    bool writable = (prot == PROT_WRITE_EXEC);
    if (st->has_custom_code) return st->custom_code.mem_protect(addr,len,writable,st->custom_code.user_data);
    int flags = writable ?
#if defined(__riscv)
        (PROT_WRITE | PROT_READ | PROT_EXEC)
#else
        (PROT_WRITE | PROT_EXEC)
#endif
        : (PROT_READ | PROT_EXEC);
    return mprotect(addr,len,flags);
}

static CeMirAllocState *alloc_state_create(const CeMirOptions *opts) {
    CeMirAllocState *st = calloc(1,sizeof(*st));
    if (!st) return NULL;
    if (opts) {
        st->max_heap_bytes = opts->max_heap_bytes;
        st->max_code_bytes = opts->max_code_bytes;
        if (opts->heap_alloc && opts->heap_alloc->malloc_fn && opts->heap_alloc->calloc_fn &&
            opts->heap_alloc->realloc_fn && opts->heap_alloc->free_fn) {
            st->has_custom_heap = true;
            st->custom_heap = *opts->heap_alloc;
        }
        if (opts->code_alloc && opts->code_alloc->mem_map && opts->code_alloc->mem_unmap &&
            opts->code_alloc->mem_protect) {
            st->has_custom_code = true;
            st->custom_code = *opts->code_alloc;
        }
    }
    st->mir_alloc = (struct MIR_alloc){
        .malloc = tracked_malloc,
        .calloc = tracked_calloc,
        .realloc = tracked_realloc,
        .free = tracked_free,
        .user_data = st
    };
    st->mir_code_alloc = (struct MIR_code_alloc){
        .mem_map = tracked_mem_map,
        .mem_unmap = tracked_mem_unmap,
        .mem_protect = tracked_mem_protect,
        .user_data = st
    };
    return st;
}

static void alloc_state_free(CeMirAllocState *st) {
    if (!st) return;
    free(st->slots);
    free(st);
}

/* ---- Helpers & Manifest Verification ------------------------------------- */

static double now_us(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC,&ts);
    return (double)ts.tv_sec * 1e6 + (double)ts.tv_nsec * 1e-3;
}

static void set_err(char *buf, size_t cap, const char *fmt, ...) {
    if (!buf || !cap) return;
    va_list ap;
    va_start(ap,fmt);
    vsnprintf(buf,cap,fmt,ap);
    va_end(ap);
}

static void sha256_bytes(const void *data, size_t len, char hex[65]) {
    CeDigest d;
    ce_digest_init(&d);
    ce_digest_update(&d,data,len);
    ce_digest_finish(&d,hex);
}

static bool is_sym(const CeAtom *a, const char *word) {
    return a && a->kind == CE_ATOM_SYMBOL && ce_is(a->text,word);
}

static bool is_form(const CeAtom *a, const char *word) {
    return a && a->kind == CE_ATOM_LIST && a->len && is_sym(a->items[0],word);
}

static const CeAtom *find_form(const CeAtom *list, const char *word) {
    for (size_t i = 1; list && list->kind == CE_ATOM_LIST && i < list->len; ++i)
        if (is_form(list->items[i],word)) return list->items[i];
    return NULL;
}

/* Thread-local error catch around MIR_link / MIR_gen / MIR_alloc so errors never
   abort the host process. */
static _Thread_local jmp_buf g_mir_jmp;
static _Thread_local bool g_mir_catching = false;
static _Thread_local char g_mir_err[512];
static _Thread_local char g_mir_rejected_sym[128];

static void MIR_NO_RETURN mir_error_trap(MIR_error_type_t type, const char *fmt, ...) {
    (void)type;
    va_list ap;
    va_start(ap,fmt);
    vsnprintf(g_mir_err,sizeof(g_mir_err),fmt,ap);
    va_end(ap);
    if (g_mir_catching) longjmp(g_mir_jmp,1);
    fprintf(stderr,"cesta-mir: MIR fatal error: %s\n",g_mir_err);
    abort();
}

/* Fail-closed import resolver: every permitted symbol is registered upfront via
   MIR_load_external; any other symbol is explicitly refused. */
static void *strict_reject_resolver(const char *name) {
    snprintf(g_mir_rejected_sym,sizeof(g_mir_rejected_sym),"%s",name ? name : "<null>");
    return NULL;
}

typedef struct {
    const unsigned char *data;
    size_t len;
    size_t pos;
} MemReader;

static int mem_getc(void *ctx) {
    MemReader *r = (MemReader *)ctx;
    if (r->pos >= r->len) return EOF;
    return (int)r->data[r->pos++];
}

static void *find_host_symbol(const CeMirOptions *opts, CeText name) {
    if (!opts) return NULL;
    for (size_t i = 0; i < opts->nsymbols; ++i)
        if (opts->symbols[i].name && ce_is(name,opts->symbols[i].name))
            return opts->symbols[i].addr;
    return NULL;
}

static bool parse_u64_atom(const CeAtom *a, unsigned long long *out) {
    if (!a || a->kind != CE_ATOM_SYMBOL || !a->text.len) return false;
    unsigned long long v = 0;
    for (size_t i = 0; i < a->text.len; ++i) {
        unsigned c = a->text.data[i];
        if (c < '0' || c > '9') return false;
        v = v * 10 + (c - '0');
    }
    *out = v;
    return true;
}

static int parse_mode_rank(const char *mode) {
    if (!mode || !strcmp(mode,"borrow-write")) return 1;
    if (!strcmp(mode,"pure")) return 0;
    if (!strcmp(mode,"host")) return 2;
    return -1;
}

static int effect_atom_rank(const CeAtom *sym) {
    if (is_sym(sym,"pure")) return 0;
    if (is_sym(sym,"borrow-write")) return 1;
    if (is_sym(sym,"host-effect")) return 2;
    return -1;
}

static bool foreign_in_allowlist(const CeMirOptions *opts, CeText name) {
    if (!opts) return false;
    for (size_t i = 0; i < opts->nallow_foreign; ++i)
        if (opts->allow_foreign[i] && ce_is(name,opts->allow_foreign[i])) return true;
    return false;
}

static const char *host_abi_name(void) {
#if defined(__aarch64__)
    if (sizeof(void *) == 8 && sizeof(long) == 8) return "aarch64-aapcs64-lp64";
#elif defined(__x86_64__) || defined(_M_X64)
    if (sizeof(void *) == 8 && sizeof(long) == 8) return "x86_64-sysv-lp64";
    if (sizeof(void *) == 8 && sizeof(long) == 4) return "x86_64-windows-llp64";
#elif defined(__i386__)
    if (sizeof(void *) == 4) return "i386-sysv-ilp32";
#endif
    return NULL;
}

static MIR_item_t find_func_item(MIR_context_t ctx, const char *name) {
    for (MIR_module_t m = DLIST_HEAD(MIR_module_t,*MIR_get_module_list(ctx));
         m != NULL; m = DLIST_NEXT(MIR_module_t,m)) {
        for (MIR_item_t item = DLIST_HEAD(MIR_item_t,m->items);
             item != NULL; item = DLIST_NEXT(MIR_item_t,item)) {
            if (item->item_type == MIR_func_item && item->u.func &&
                item->u.func->name && !strcmp(item->u.func->name,name))
                return item;
        }
    }
    return NULL;
}

static bool has_pp_directive(const char *src, size_t len) {
    size_t i = 0;
    while (i < len) {
        size_t p = i;
        while (p < len && (src[p] == ' ' || src[p] == '\t' || src[p] == '\r')) ++p;
        if (p < len && src[p] == '#') return true;
        while (i < len && src[i] != '\n') ++i;
        if (i < len) ++i;
    }
    return false;
}

static bool verify_manifest_common(const CeAtom *manifest, const CeMirOptions *opts,
                                   bool expect_instantiable,
                                   const char *input_bytes, size_t input_len,
                                   const CeAtom **out_exports, const CeAtom **out_imports,
                                   const CeAtom **out_schema,
                                   CeMirStats *stats, char *error, size_t error_cap) {
    int req_mode = parse_mode_rank(opts ? opts->mode : NULL);
    if (req_mode < 0) {
        set_err(error,error_cap,"unknown requested JIT mode '%s'",opts->mode);
        return false;
    }
    const CeAtom *closed_atom = find_form(manifest,"closed-tu");
    const CeAtom *inst_atom = find_form(manifest,"instantiable");
    const CeAtom *rver_atom = find_form(manifest,"renderer-version");
    const CeAtom *target_atom = find_form(manifest,"target");
    const CeAtom *abi_atom = find_form(manifest,"abi");
    const CeAtom *char_atom = find_form(manifest,"char-signed");
    const CeAtom *pp_lines_atom = find_form(manifest,"pp-lines");
    const CeAtom *hdr_inl_atom = find_form(manifest,"header-inlines");
    const CeAtom *globals_atom = find_form(manifest,"globals");
    const CeAtom *sha_atom = find_form(manifest,expect_instantiable ? "body-sha256" : "c-sha256");
    const CeAtom *ssha_atom = find_form(manifest,"source-sha256");
    const CeAtom *exports_atom = find_form(manifest,"exports");
    const CeAtom *imports_atom = find_form(manifest,"imports");
    const CeAtom *schema_atom = find_form(manifest,"static-params-schema");

    unsigned long long closed_flag = 0, inst_flag = 0, rver = 0;
    unsigned long long m_pp_lines = 0, m_hdr_inlines = 0, m_globals = 0;

    if (expect_instantiable) {
        if (!inst_atom || inst_atom->len != 2 || !parse_u64_atom(inst_atom->items[1],&inst_flag) || inst_flag != 1) {
            set_err(error,error_cap,"ce_mir_compile_instance requires an instantiable manifest ((instantiable 1))");
            return false;
        }
        if (!rver_atom || rver_atom->len != 2 || !parse_u64_atom(rver_atom->items[1],&rver) ||
            rver != CE_JIT_RENDERER_VERSION) {
            set_err(error,error_cap,"MIR backend refuses manifest renderer-version %llu (expected %u)",
                    rver,CE_JIT_RENDERER_VERSION);
            return false;
        }
        if (!schema_atom || schema_atom->len < 2) {
            set_err(error,error_cap,"instantiable JIT manifest is missing (static-params-schema ...)");
            return false;
        }
    } else {
        if (inst_atom) {
            set_err(error,error_cap,"ce_mir_compile_admitted refuses instantiable template manifest; use ce_mir_compile_instance");
            return false;
        }
    }

    if (!sha_atom || sha_atom->len != 2 || sha_atom->items[1]->kind != CE_ATOM_TEXT ||
        sha_atom->items[1]->text.len != 64 || !exports_atom || !imports_atom) {
        set_err(error,error_cap,"JIT manifest is missing required fields");
        return false;
    }
    if (ssha_atom && ssha_atom->len == 2 && ssha_atom->items[1]->kind == CE_ATOM_TEXT &&
        ssha_atom->items[1]->text.len == 64) {
        memcpy(stats->source_sha256,ssha_atom->items[1]->text.data,64);
        stats->source_sha256[64] = '\0';
    }

    char digest[65];
    sha256_bytes(input_bytes,input_len,digest);
    if (memcmp(digest,sha_atom->items[1]->text.data,64) != 0) {
        set_err(error,error_cap,"%s SHA-256 disagrees with JIT manifest (tampered or stale)",
                expect_instantiable ? "instantiable body" : "admitted C11 source");
        return false;
    }
    memcpy(stats->c_sha256,digest,65);

    if (!closed_atom || closed_atom->len != 2 || !parse_u64_atom(closed_atom->items[1],&closed_flag) ||
        closed_flag != 1) {
        set_err(error,error_cap,"JIT manifest is not a closed preprocessed translation unit ((closed-tu 1) required)");
        return false;
    }
    if (!target_atom || target_atom->len != 2 || target_atom->items[1]->kind != CE_ATOM_TEXT ||
        !ce_is(target_atom->items[1]->text,"mir")) {
        set_err(error,error_cap,"MIR backend refuses manifest admitted for target '%.*s' (expected 'mir')",
                target_atom && target_atom->len == 2 ? (int)target_atom->items[1]->text.len : 7,
                target_atom && target_atom->len == 2 ? (const char *)target_atom->items[1]->text.data : "missing");
        return false;
    }
    const char *expected_abi = host_abi_name();
    unsigned long long m_char_signed = 0, expected_char_signed = (CHAR_MIN < 0) ? 1ULL : 0ULL;
    if (!expected_abi || !abi_atom || abi_atom->len != 2 || abi_atom->items[1]->kind != CE_ATOM_TEXT ||
        !ce_is(abi_atom->items[1]->text,expected_abi)) {
        set_err(error,error_cap,"MIR backend refuses manifest ABI '%.*s' (host ABI is '%s')",
                abi_atom && abi_atom->len == 2 ? (int)abi_atom->items[1]->text.len : 7,
                abi_atom && abi_atom->len == 2 ? (const char *)abi_atom->items[1]->text.data : "missing",
                expected_abi ? expected_abi : "unsupported");
        return false;
    }
    if (!char_atom || char_atom->len != 2 || !parse_u64_atom(char_atom->items[1],&m_char_signed) ||
        m_char_signed != expected_char_signed) {
        set_err(error,error_cap,"MIR backend refuses manifest char-signed %llu (host is %llu)",
                m_char_signed,expected_char_signed);
        return false;
    }
    if (!pp_lines_atom || pp_lines_atom->len != 2 || !parse_u64_atom(pp_lines_atom->items[1],&m_pp_lines) ||
        !hdr_inl_atom || hdr_inl_atom->len != 2 || !parse_u64_atom(hdr_inl_atom->items[1],&m_hdr_inlines) ||
        !globals_atom || globals_atom->len != 2 || !parse_u64_atom(globals_atom->items[1],&m_globals)) {
        set_err(error,error_cap,"JIT manifest is missing budget/globals metadata");
        return false;
    }
    if (opts && opts->max_pp_lines && m_pp_lines > opts->max_pp_lines) {
        set_err(error,error_cap,"manifest pp-lines %llu exceeds requested max_pp_lines %zu",
                m_pp_lines,opts->max_pp_lines);
        return false;
    }
    if (opts && opts->max_header_inlines && m_hdr_inlines > opts->max_header_inlines) {
        set_err(error,error_cap,"manifest header-inlines %llu exceeds requested max_header_inlines %zu",
                m_hdr_inlines,opts->max_header_inlines);
        return false;
    }
    if (m_globals != 0 && ((opts && opts->no_globals) || req_mode < 2)) {
        set_err(error,error_cap,"manifest globals %llu forbidden under requested mode/policy",m_globals);
        return false;
    }
    if (has_pp_directive(input_bytes,input_len)) {
        set_err(error,error_cap,"admitted closed C11 snapshot unexpectedly contains a preprocessing directive");
        return false;
    }

    size_t nexports = exports_atom->len > 1 ? exports_atom->len - 1 : 0;
    size_t nimports = imports_atom->len > 1 ? imports_atom->len - 1 : 0;
    if (!nexports) {
        set_err(error,error_cap,"JIT manifest contains no verified exports");
        return false;
    }
    for (size_t i = 0; i < nexports; ++i) {
        const CeAtom *exp = exports_atom->items[i + 1];
        if (!is_form(exp,"export") || exp->len < 3 || exp->items[1]->kind != CE_ATOM_SYMBOL) {
            set_err(error,error_cap,"malformed export entry in JIT manifest");
            return false;
        }
        const CeAtom *eff = find_form(exp,"effect");
        int erank = (eff && eff->len == 2) ? effect_atom_rank(eff->items[1]) : -1;
        if (erank < 0 || erank > req_mode) {
            set_err(error,error_cap,"manifest export '%.*s' effect '%.*s' exceeds requested mode '%s'",
                    (int)exp->items[1]->text.len,exp->items[1]->text.data,
                    eff && eff->len == 2 ? (int)eff->items[1]->text.len : 7,
                    eff && eff->len == 2 ? (const char *)eff->items[1]->text.data : "unknown",
                    opts && opts->mode ? opts->mode : "borrow-write");
            return false;
        }
    }
    for (size_t i = 0; i < nimports; ++i) {
        const CeAtom *imp = imports_atom->items[i + 1];
        if (!is_form(imp,"import") || imp->len < 2 || imp->items[1]->kind != CE_ATOM_SYMBOL) {
            set_err(error,error_cap,"malformed import entry in JIT manifest");
            return false;
        }
        const CeAtom *kind = find_form(imp,"kind");
        bool is_trap = kind && kind->len == 2 && is_sym(kind->items[1],"trap");
        if (!is_trap) {
            if (opts && opts->nallow_foreign > 0) {
                if (!foreign_in_allowlist(opts,imp->items[1]->text)) {
                    set_err(error,error_cap,"manifest foreign symbol '%.*s' is not in requested allow_foreign list",
                            (int)imp->items[1]->text.len,imp->items[1]->text.data);
                    return false;
                }
            } else if (req_mode < 2) {
                set_err(error,error_cap,"manifest foreign symbol '%.*s' forbidden under requested mode",
                        (int)imp->items[1]->text.len,imp->items[1]->text.data);
                return false;
            }
        }
        if (!find_host_symbol(opts,imp->items[1]->text)) {
            set_err(error,error_cap,"required external symbol '%.*s' is not bound in host capability table",
                    (int)imp->items[1]->text.len,imp->items[1]->text.data);
            return false;
        }
    }
    *out_exports = exports_atom;
    *out_imports = imports_atom;
    if (out_schema) *out_schema = schema_atom;
    return true;
}

static bool check_mem_budgets(const CeMirAllocState *st, char *error, size_t error_cap) {
    if (st->max_heap_bytes && st->heap_peak_bytes > st->max_heap_bytes) {
        set_err(error,error_cap,"MIR heap budget exceeded (%zu peak > max_heap_bytes %zu)",
                st->heap_peak_bytes,st->max_heap_bytes);
        return false;
    }
    if (st->max_code_bytes && st->code_peak_bytes > st->max_code_bytes) {
        set_err(error,error_cap,"MIR code-page budget exceeded (%zu peak > max_code_bytes %zu)",
                st->code_peak_bytes,st->max_code_bytes);
        return false;
    }
    return true;
}

static bool compile_verified_tu(const char *c_source, size_t c_len,
                                const CeAtom *exports_atom, const CeAtom *imports_atom,
                                const char *source_name, const CeMirOptions *opts,
                                CeMirModule **out_module, CeMirStats *stats,
                                char *error, size_t error_cap) {
    if (has_pp_directive(c_source,c_len)) {
        set_err(error,error_cap,"instantiated C11 translation unit unexpectedly contains a preprocessing directive");
        return false;
    }
    size_t nexports = exports_atom->len - 1;
    size_t nimports = imports_atom->len - 1;

    CeMirAllocState *volatile alloc_state = alloc_state_create(opts);
    if (!alloc_state) { set_err(error,error_cap,"out of memory"); return false; }

    CeMirModule *volatile mod = NULL;
    MIR_context_t volatile ctx = NULL;
    volatile bool c2mir_inited = false;
    volatile bool gen_inited = false;
    char *diag_buf = NULL;
    size_t diag_len = 0;
    FILE *volatile diag_file = NULL;
    FILE *volatile debug_file = NULL;
    bool ok = false;

    ctx = MIR_init2(&alloc_state->mir_alloc,&alloc_state->mir_code_alloc);
    if (!ctx) { set_err(error,error_cap,"MIR_init2 failed"); goto done; }
    g_mir_err[0] = '\0';
    g_mir_rejected_sym[0] = '\0';
    MIR_set_error_func(ctx,mir_error_trap);
    if (!check_mem_budgets(alloc_state,error,error_cap)) goto done;

    g_mir_catching = true;
    if (setjmp(g_mir_jmp) == 0) {
        c2mir_init(ctx);
        c2mir_inited = true;
    } else {
        g_mir_catching = false;
        set_err(error,error_cap,"MIR c2mir_init trap: %s",g_mir_err);
        goto done;
    }
    g_mir_catching = false;

    diag_file = open_memstream(&diag_buf,&diag_len);
    struct c2mir_options copts = {0};
    copts.message_file = diag_file ? diag_file : stderr;
    copts.no_prepro_p = 1; /* Compile the EXACT closed TU snapshot without re-preprocessing. */
    copts.ignore_warnings_p = 1;

    MemReader reader = {(const unsigned char *)c_source,c_len,0};
    double t0 = now_us();
    volatile int compiled = 0;
    g_mir_catching = true;
    if (setjmp(g_mir_jmp) == 0) {
        compiled = c2mir_compile(ctx,&copts,mem_getc,&reader,
                                 source_name ? source_name : "<cesta-jit>",NULL);
    } else {
        g_mir_catching = false;
        set_err(error,error_cap,"MIR compile trap: %s",g_mir_err);
        goto done;
    }
    g_mir_catching = false;
    stats->c2mir_us = now_us() - t0;

    if (diag_file) { fclose(diag_file); diag_file = NULL; }
    if (!compiled) {
        set_err(error,error_cap,"c2mir compilation failed: %.*s",
                (int)(diag_len > 360 ? 360 : diag_len),diag_buf ? diag_buf : "");
        goto done;
    }
    if (!check_mem_budgets(alloc_state,error,error_cap)) goto done;

    double t1 = now_us();
    for (MIR_module_t m = DLIST_HEAD(MIR_module_t,*MIR_get_module_list(ctx));
         m != NULL; m = DLIST_NEXT(MIR_module_t,m)) {
        MIR_load_module(ctx,m);
    }
    MIR_load_external(ctx,"memcpy",(void *)(uintptr_t)memcpy);
    MIR_load_external(ctx,"memmove",(void *)(uintptr_t)memmove);
    MIR_load_external(ctx,"memset",(void *)(uintptr_t)memset);
    MIR_load_external(ctx,"memcmp",(void *)(uintptr_t)memcmp);
    for (size_t i = 0; i < nimports; ++i) {
        CeText sym = imports_atom->items[i + 1]->items[1]->text;
        char *cname = malloc(sym.len + 1);
        if (!cname) { set_err(error,error_cap,"out of memory"); goto done; }
        memcpy(cname,sym.data,sym.len);
        cname[sym.len] = '\0';
        void *addr = find_host_symbol(opts,sym);
        MIR_load_external(ctx,cname,addr);
        free(cname);
    }

    volatile bool interpret = opts && opts->interpret;
    volatile bool lazy = opts && opts->lazy;
    volatile unsigned opt = (opts && opts->opt_level <= 3) ? opts->opt_level : 2u;
    g_mir_catching = true;
    if (setjmp(g_mir_jmp) == 0) {
        if (!interpret) {
            MIR_gen_init(ctx);
            gen_inited = true;
            MIR_gen_set_optimize_level(ctx,opt);
            if (opts && opts->gen_debug_path) {
                debug_file = fopen(opts->gen_debug_path,"wb");
                if (!debug_file) {
                    g_mir_catching = false;
                    set_err(error,error_cap,"cannot open MIR gen debug file '%s'",opts->gen_debug_path);
                    goto done;
                }
                MIR_gen_set_debug_file(ctx,debug_file);
                MIR_gen_set_debug_level(ctx,opts->gen_debug_level > 0 ? opts->gen_debug_level : 1);
            }
            MIR_link(ctx,lazy ? MIR_set_lazy_gen_interface : MIR_set_gen_interface,
                     strict_reject_resolver);
        } else {
            MIR_link(ctx,MIR_set_interp_interface,strict_reject_resolver);
        }
    } else {
        g_mir_catching = false;
        if (g_mir_rejected_sym[0]) {
            set_err(error,error_cap,"MIR link refused undeclared external symbol '%s' (%s)",
                    g_mir_rejected_sym,g_mir_err);
        } else {
            set_err(error,error_cap,"MIR link/codegen failed: %s",g_mir_err);
        }
        goto done;
    }
    g_mir_catching = false;

    mod = calloc(1,sizeof(*mod));
    if (!mod) { set_err(error,error_cap,"out of memory"); goto done; }
    mod->ctx = ctx;
    mod->alloc_state = alloc_state;
    mod->gen_inited = gen_inited;
    mod->debug_file = debug_file;
    debug_file = NULL;
    mod->exports = calloc(nexports,sizeof(*mod->exports));
    if (!mod->exports) { set_err(error,error_cap,"out of memory"); goto done; }
    mod->nexports = nexports;

    for (size_t i = 0; i < nexports; ++i) {
        const CeAtom *exp = exports_atom->items[i + 1];
        CeText fname = exp->items[1]->text;
        const CeAtom *spec = find_form(exp,"specializable");
        char *cname = malloc(fname.len + 1);
        if (!cname) { set_err(error,error_cap,"out of memory"); goto done; }
        memcpy(cname,fname.data,fname.len);
        cname[fname.len] = '\0';
        MIR_item_t item = find_func_item(ctx,cname);
        if (!item || !item->addr) {
            set_err(error,error_cap,"admitted export '%s' missing from MIR module",cname);
            free(cname);
            goto done;
        }
        mod->exports[i].name = cname;
        mod->exports[i].pure = spec && spec->len == 2 && is_sym(spec->items[1],"1");
        mod->exports[i].addr = item->addr;
    }
    stats->link_gen_us = now_us() - t1;
    stats->nexports = nexports;
    stats->nimports = nimports;

    /* After eager native code generation, MIR_gen's SSA/GVN/register-allocator
       scratch buffers are no longer needed while compiled code stays live in
       ctx->machine_code_ctx until MIR_finish(). Lazy mode keeps MIR_gen live. */
    if (gen_inited && !lazy) {
        MIR_gen_finish(ctx);
        gen_inited = false;
        if (debug_file) { fclose(debug_file); debug_file = NULL; }
    }
    c2mir_finish(ctx);
    c2mir_inited = false;
    if (!check_mem_budgets(alloc_state,error,error_cap)) goto done;
    mod->gen_inited = gen_inited;
    stats->heap_bytes = alloc_state->heap_bytes;
    stats->heap_peak_bytes = alloc_state->heap_peak_bytes;
    stats->code_bytes = alloc_state->code_bytes;
    stats->code_peak_bytes = alloc_state->code_peak_bytes;

    *out_module = mod;
    mod = NULL;
    ctx = NULL;
    alloc_state = NULL;
    gen_inited = false;
    ok = true;

done:
    if (debug_file) fclose(debug_file);
    if (diag_file) fclose(diag_file);
    free(diag_buf);
    if (mod) {
        if (mod->exports) {
            for (size_t i = 0; i < mod->nexports; ++i) free(mod->exports[i].name);
            free(mod->exports);
        }
        free(mod);
    }
    if (ctx) {
        g_mir_catching = true;
        if (setjmp(g_mir_jmp) == 0) {
            if (gen_inited) MIR_gen_finish(ctx);
            if (c2mir_inited) c2mir_finish(ctx);
            MIR_finish(ctx);
        }
        g_mir_catching = false;
    }
    alloc_state_free(alloc_state);
    return ok;
}

bool ce_mir_compile_admitted(const char *c_source, size_t c_len,
                             const char *manifest_text, size_t manifest_len,
                             const char *source_name,
                             const CeMirOptions *opts,
                             CeMirModule **out_module,
                             CeMirStats *out_stats,
                             char *error, size_t error_cap) {
    if (!c_source || !manifest_text || !out_module) {
        set_err(error,error_cap,"invalid arguments to ce_mir_compile_admitted");
        return false;
    }
    *out_module = NULL;
    if (opts && (opts->ndefines > 0 || opts->nparams > 0)) {
        set_err(error,error_cap,
                "ce_mir_compile_admitted refuses post-admission -D/--param specialization; use ce_mir_compile_instance or fresh cesta jit-check");
        return false;
    }
    CeMirStats stats = {0};
    CeArena arena = {0};
    CeError ce_err = {{0},0};
    CeAtom *manifest = NULL;
    bool ok = false;

    CeText mtext = ce_text(&arena,manifest_text,manifest_len);
    if (!ce_atom_read(&arena,mtext,&manifest,&ce_err) ||
        !is_form(manifest,"cesta") || manifest->len < 3 ||
        !is_sym(manifest->items[1],"jit-manifest/1")) {
        set_err(error,error_cap,"expected (cesta jit-manifest/1 ...): %s",ce_err.message);
        goto done;
    }

    const CeAtom *exports_atom = NULL, *imports_atom = NULL;
    if (!verify_manifest_common(manifest,opts,false,c_source,c_len,
                                &exports_atom,&imports_atom,NULL,&stats,error,error_cap))
        goto done;
    if (!compile_verified_tu(c_source,c_len,exports_atom,imports_atom,source_name,opts,
                             out_module,&stats,error,error_cap))
        goto done;
    if (out_stats) *out_stats = stats;
    ok = true;
done:
    ce_arena_free(&arena);
    return ok;
}

static bool instantiate_body_in_arena(CeArena *arena,
                                      const char *body_source, size_t body_len,
                                      const CeAtom *schema_atom,
                                      const CeMirParam *params, size_t nparams,
                                      CeText *out_c, char *error, size_t error_cap) {
    CeError ce_err = {{0},0};
    CeJitParam *sp = NULL;
    size_t nsp = 0;
    if (!ce_jit_params_parse_block(arena,schema_atom,&sp,&nsp,&ce_err)) {
        set_err(error,error_cap,"malformed static-params-schema: %s",ce_err.message);
        return false;
    }
    CeJitParamKV *kvs = nparams ? ce_alloc(arena,nparams * sizeof(*kvs)) : NULL;
    for (size_t i = 0; i < nparams; ++i) {
        kvs[i] = (CeJitParamKV){params[i].name,params[i].value};
    }
    if (!ce_jit_params_apply_kv(sp,nsp,kvs,nparams,&ce_err)) {
        set_err(error,error_cap,"%s",ce_err.message);
        return false;
    }
    CeText decls = {0};
    if (!ce_jit_params_render_concrete(arena,sp,nsp,&decls,&ce_err)) {
        set_err(error,error_cap,"%s",ce_err.message);
        return false;
    }
    CeText body = {(unsigned char *)body_source,body_len};
    if (!ce_jit_params_splice_slot(arena,body,decls,out_c,&ce_err)) {
        set_err(error,error_cap,"%s",ce_err.message);
        return false;
    }
    if (has_pp_directive((const char *)out_c->data,out_c->len)) {
        set_err(error,error_cap,"instantiated translation unit contains a preprocessing directive");
        return false;
    }
    return true;
}

bool ce_mir_render_instance(const char *body_source, size_t body_len,
                            const char *manifest_text, size_t manifest_len,
                            const CeMirParam *params, size_t nparams,
                            char **out_c, size_t *out_len,
                            char *error, size_t error_cap) {
    if (!body_source || !manifest_text || !out_c) {
        set_err(error,error_cap,"invalid arguments to ce_mir_render_instance");
        return false;
    }
    *out_c = NULL;
    if (out_len) *out_len = 0;
    CeArena arena = {0};
    CeError ce_err = {{0},0};
    CeAtom *manifest = NULL;
    bool ok = false;

    CeText mtext = ce_text(&arena,manifest_text,manifest_len);
    if (!ce_atom_read(&arena,mtext,&manifest,&ce_err) ||
        !is_form(manifest,"cesta") || manifest->len < 3 ||
        !is_sym(manifest->items[1],"jit-manifest/1")) {
        set_err(error,error_cap,"expected (cesta jit-manifest/1 ...): %s",ce_err.message);
        goto done;
    }
    const CeAtom *inst_atom = find_form(manifest,"instantiable");
    const CeAtom *rver_atom = find_form(manifest,"renderer-version");
    const CeAtom *sha_atom = find_form(manifest,"body-sha256");
    const CeAtom *schema_atom = find_form(manifest,"static-params-schema");
    unsigned long long inst_flag = 0, rver = 0;
    if (!inst_atom || inst_atom->len != 2 || !parse_u64_atom(inst_atom->items[1],&inst_flag) || inst_flag != 1 ||
        !rver_atom || rver_atom->len != 2 || !parse_u64_atom(rver_atom->items[1],&rver) ||
        rver != CE_JIT_RENDERER_VERSION || !sha_atom || sha_atom->len != 2 ||
        sha_atom->items[1]->kind != CE_ATOM_TEXT || sha_atom->items[1]->text.len != 64 ||
        !schema_atom || schema_atom->len < 2) {
        set_err(error,error_cap,"manifest is not a valid instantiable v%u manifest",CE_JIT_RENDERER_VERSION);
        goto done;
    }
    char digest[65];
    sha256_bytes(body_source,body_len,digest);
    if (memcmp(digest,sha_atom->items[1]->text.data,64) != 0) {
        set_err(error,error_cap,"instantiable body SHA-256 disagrees with manifest");
        goto done;
    }
    if (has_pp_directive(body_source,body_len)) {
        set_err(error,error_cap,"instantiable body contains a preprocessing directive");
        goto done;
    }
    CeText inst_c = {0};
    if (!instantiate_body_in_arena(&arena,body_source,body_len,schema_atom,params,nparams,&inst_c,error,error_cap))
        goto done;
    char *copy = malloc(inst_c.len + 1);
    if (!copy) { set_err(error,error_cap,"out of memory"); goto done; }
    memcpy(copy,inst_c.data,inst_c.len);
    copy[inst_c.len] = '\0';
    *out_c = copy;
    if (out_len) *out_len = inst_c.len;
    ok = true;
done:
    ce_arena_free(&arena);
    return ok;
}

bool ce_mir_compile_instance(const char *body_source, size_t body_len,
                             const char *manifest_text, size_t manifest_len,
                             const char *source_name,
                             const CeMirOptions *opts,
                             CeMirModule **out_module,
                             CeMirStats *out_stats,
                             char *error, size_t error_cap) {
    if (!body_source || !manifest_text || !out_module) {
        set_err(error,error_cap,"invalid arguments to ce_mir_compile_instance");
        return false;
    }
    *out_module = NULL;
    if (opts && opts->ndefines > 0) {
        set_err(error,error_cap,"ce_mir_compile_instance refuses post-admission -D macro specialization");
        return false;
    }
    CeMirStats stats = {0};
    CeArena arena = {0};
    CeError ce_err = {{0},0};
    CeAtom *manifest = NULL;
    bool ok = false;

    double t0 = now_us();
    CeText mtext = ce_text(&arena,manifest_text,manifest_len);
    if (!ce_atom_read(&arena,mtext,&manifest,&ce_err) ||
        !is_form(manifest,"cesta") || manifest->len < 3 ||
        !is_sym(manifest->items[1],"jit-manifest/1")) {
        set_err(error,error_cap,"expected (cesta jit-manifest/1 ...): %s",ce_err.message);
        goto done;
    }

    const CeAtom *exports_atom = NULL, *imports_atom = NULL, *schema_atom = NULL;
    if (!verify_manifest_common(manifest,opts,true,body_source,body_len,
                                &exports_atom,&imports_atom,&schema_atom,&stats,error,error_cap))
        goto done;

    CeText inst_c = {0};
    if (!instantiate_body_in_arena(&arena,body_source,body_len,schema_atom,
                                   opts ? opts->params : NULL,opts ? opts->nparams : 0,
                                   &inst_c,error,error_cap))
        goto done;
    sha256_bytes(inst_c.data,inst_c.len,stats.c_sha256);
    stats.admit_us = now_us() - t0;

    if (!compile_verified_tu((const char *)inst_c.data,inst_c.len,
                             exports_atom,imports_atom,source_name,opts,
                             out_module,&stats,error,error_cap))
        goto done;
    if (out_stats) *out_stats = stats;
    ok = true;
done:
    ce_arena_free(&arena);
    return ok;
}

void *ce_mir_lookup(const CeMirModule *module, const char *symbol) {
    if (!module || !symbol) return NULL;
    for (size_t i = 0; i < module->nexports; ++i)
        if (!strcmp(module->exports[i].name,symbol)) return module->exports[i].addr;
    return NULL;
}

bool ce_mir_is_pure(const CeMirModule *module, const char *symbol) {
    if (!module || !symbol) return false;
    for (size_t i = 0; i < module->nexports; ++i)
        if (!strcmp(module->exports[i].name,symbol)) return module->exports[i].pure;
    return false;
}

size_t ce_mir_memory_bytes(const CeMirModule *module,
                           size_t *out_heap_bytes,
                           size_t *out_code_bytes) {
    size_t h = (module && module->alloc_state) ? module->alloc_state->heap_bytes : 0u;
    size_t c = (module && module->alloc_state) ? module->alloc_state->code_bytes : 0u;
    if (out_heap_bytes) *out_heap_bytes = h;
    if (out_code_bytes) *out_code_bytes = c;
    return h + c;
}

void ce_mir_unload(CeMirModule *module) {
    if (!module) return;
    if (module->exports) {
        for (size_t i = 0; i < module->nexports; ++i) free(module->exports[i].name);
        free(module->exports);
    }
    if (module->ctx) {
        if (module->gen_inited) MIR_gen_finish(module->ctx);
        MIR_finish(module->ctx);
    }
    alloc_state_free(module->alloc_state);
    if (module->debug_file) fclose(module->debug_file);
    free(module);
}
