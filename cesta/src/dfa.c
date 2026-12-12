#include "cesta.h"

#include <stdlib.h>
#include <string.h>

typedef struct { int state, symbol; } Acceptance;
typedef struct {
    CeNfaState *nfa;
    size_t nnfa, words;
    Acceptance *accepts;
    size_t naccepts, accept_cap;
    uint64_t *subsets;
    uint64_t *subset_hashes;
    size_t state_cap;
    int *hash_table;
    size_t hash_cap;
    uint64_t *eps;
    int *active;
    CeDFA *dfa;
    int *stack;
} Builder;

static unsigned ctz64(uint64_t x) {
    unsigned n = 0;
    if (!(x & UINT64_C(0xffffffff))) { n += 32; x >>= 32; }
    if (!(x & UINT64_C(0x0000ffff))) { n += 16; x >>= 16; }
    if (!(x & UINT64_C(0x000000ff))) { n += 8;  x >>= 8;  }
    if (!(x & UINT64_C(0x0000000f))) { n += 4;  x >>= 4;  }
    if (!(x & UINT64_C(0x00000003))) { n += 2;  x >>= 2;  }
    if (!(x & UINT64_C(0x00000001))) { n += 1; }
    return n;
}

static bool has(const uint64_t *set, size_t bit) {
    return (set[bit/64] & (UINT64_C(1) << (bit%64))) != 0;
}

static void closure(Builder *b, uint64_t *set, int state) {
    if (has(set,(size_t)state)) return;
    size_t len = 0;
    set[state/64] |= UINT64_C(1) << (state%64); b->stack[len++] = state;
    while (len) {
        CeNfaState n = b->nfa[b->stack[--len]];
        if (!n.epsilon) continue;
        for (size_t i = 0; i < 2; ++i) if (n.out[i] >= 0 && !has(set,(size_t)n.out[i])) {
            set[n.out[i]/64] |= UINT64_C(1) << (n.out[i]%64);
            b->stack[len++] = n.out[i];
        }
    }
}

static uint64_t hash_subset(const uint64_t *set, size_t words, bool *empty_out) {
    uint64_t h = UINT64_C(14695981039346656037);
    uint64_t any = 0;
    for (size_t i = 0; i < words; ++i) {
        uint64_t v = set[i];
        any |= v;
        h ^= v;
        h *= UINT64_C(1099511628211);
    }
    h ^= h >> 33;
    h *= UINT64_C(0xff51afd7ed558ccd);
    h ^= h >> 33;
    *empty_out = any == 0;
    return h;
}

static void rehash(Builder *b) {
    size_t next_cap = b->hash_cap ? b->hash_cap*2 : 256;
    int *table = ce_resize(NULL,next_cap,sizeof(*table));
    for (size_t i = 0; i < next_cap; ++i) table[i] = -1;
    size_t mask = next_cap-1;
    for (size_t id = 0; id < b->dfa->len; ++id) {
        size_t slot = (size_t)b->subset_hashes[id] & mask;
        while (table[slot] >= 0) slot = (slot+1) & mask;
        table[slot] = (int)id;
    }
    free(b->hash_table);
    b->hash_table = table;
    b->hash_cap = next_cap;
}

static int intern(Builder *b, const uint64_t *set) {
    bool empty = true;
    uint64_t h = hash_subset(set,b->words,&empty);
    if (empty) return -1;
    if (!b->hash_cap || (b->dfa->len+1)*2 > b->hash_cap) rehash(b);
    size_t mask = b->hash_cap-1;
    size_t slot = (size_t)h & mask;
    size_t bytes = b->words*sizeof(*set);
    while (b->hash_table[slot] >= 0) {
        int existing = b->hash_table[slot];
        if (b->subset_hashes[existing] == h &&
            !memcmp(set,b->subsets+(size_t)existing*b->words,bytes))
            return existing;
        slot = (slot+1) & mask;
    }
    size_t id = b->dfa->len++;
    if (b->dfa->len > b->state_cap) {
        b->state_cap = b->state_cap ? b->state_cap*2 : 64;
        b->dfa->states = ce_resize(b->dfa->states,b->state_cap,sizeof(*b->dfa->states));
        b->subsets = ce_resize(b->subsets,b->state_cap*b->words,sizeof(*b->subsets));
        b->subset_hashes = ce_resize(b->subset_hashes,b->state_cap,sizeof(*b->subset_hashes));
    }
    memcpy(b->subsets+id*b->words,set,bytes);
    b->subset_hashes[id] = h;
    b->hash_table[slot] = (int)id;
    CeDfaState *state = &b->dfa->states[id]; state->symbol = -1;
    for (size_t c = 0; c < 256; ++c) state->transitions[c] = -1;
    for (size_t i = 0; i < b->naccepts; ++i) if (has(set,(size_t)b->accepts[i].state)) {
        state->symbol = b->accepts[i].symbol; break;
    }
    return (int)id;
}

static void add_accept(Builder *b, int state, int symbol) {
    if (b->naccepts == b->accept_cap) {
        b->accept_cap = b->accept_cap ? b->accept_cap*2 : 64;
        b->accepts = ce_resize(b->accepts,b->accept_cap,sizeof(*b->accepts));
    }
    b->accepts[b->naccepts++] = (Acceptance){state,symbol};
}

bool ce_dfa_prepare(const CeGrammar *g, CeDFA *out, CeError *error) {
    memset(out,0,sizeof(*out));
    Builder b = {.nnfa=g->nnfa,.dfa=out};
    for (size_t i = 0; i < g->nsymbols; ++i) if (g->symbols[i].kind == CE_LITERAL && !g->symbols[i].virtual_token && !g->symbols[i].identifier_spelling)
        b.nnfa += g->symbols[i].name.len+1;
    if (!b.nnfa) return ce_error(error,0,"lexer has no terminals");
    b.nfa = ce_resize(NULL,b.nnfa,sizeof(*b.nfa));
    if (g->nnfa) memcpy(b.nfa,g->nfa,g->nnfa*sizeof(*g->nfa));
    b.words = (b.nnfa+63)/64;
    b.stack = ce_resize(NULL,b.nnfa,sizeof(*b.stack));
    b.active = ce_resize(NULL,b.nnfa,sizeof(*b.active));
    uint64_t *start = calloc(b.words,sizeof(*start));
    uint64_t *next = calloc(b.words,sizeof(*next));
    if (!start || !next) { fputs("cesta: out of memory\n",stderr); exit(2); }
    size_t used = g->nnfa;
    for (size_t i = 0; i < g->nsymbols; ++i) {
        CeSymbol s = g->symbols[i];
        if (s.kind != CE_LITERAL || s.virtual_token || s.identifier_spelling || !s.name.len) continue;
        size_t begin = used;
        for (size_t j = 0; j <= s.name.len; ++j) {
            CeNfaState n = {{{0}}, {-1,-1}, j == s.name.len};
            if (j < s.name.len) {
                unsigned c = s.name.data[j]; n.bytes.word[c/64] |= UINT64_C(1) << (c%64);
                n.out[0] = (int)used+1;
            }
            b.nfa[used++] = n;
        }
        closure(&b,start,(int)begin);
        add_accept(&b,(int)used-1,(int)i);
    }
    for (size_t i = 0; i < g->nlex; ++i) {
        closure(&b,start,g->lex[i].start);
        add_accept(&b,g->lex[i].end,g->lex[i].symbol);
    }
    /* Precompute epsilon closures for every NFA state once. */
    b.eps = calloc(used*b.words,sizeof(*b.eps));
    if (!b.eps) { fputs("cesta: out of memory\n",stderr); exit(2); }
    for (size_t i = 0; i < used; ++i) closure(&b,b.eps+i*b.words,(int)i);
    /* Partition bytes 0..255 into exact NFA transition equivalence classes. */
    uint64_t cls_mask[256][4];
    size_t nclasses = 1;
    for (int w = 0; w < 4; ++w) cls_mask[0][w] = ~UINT64_C(0);
    for (size_t i = 0; i < used && nclasses < 256; ++i) {
        if (b.nfa[i].epsilon) continue;
        const uint64_t *m = b.nfa[i].bytes.word;
        size_t cur = nclasses;
        for (size_t k = 0; k < cur && nclasses < 256; ++k) {
            uint64_t in[4], out_m[4], has_in = 0, has_out = 0;
            for (int w = 0; w < 4; ++w) {
                in[w] = cls_mask[k][w] & m[w];
                out_m[w] = cls_mask[k][w] & ~m[w];
                has_in |= in[w];
                has_out |= out_m[w];
            }
            if (has_in && has_out) {
                memcpy(cls_mask[k],out_m,sizeof out_m);
                memcpy(cls_mask[nclasses++],in,sizeof in);
            }
        }
    }
    unsigned char byte_class[256] = {0};
    for (size_t k = 0; k < nclasses; ++k)
        for (unsigned w = 0; w < 4; ++w) {
            uint64_t bits = cls_mask[k][w];
            while (bits) {
                unsigned bit = ctz64(bits);
                bits &= bits-1;
                byte_class[w*64+bit] = (unsigned char)k;
            }
        }
    (void)intern(&b,start);
    for (size_t state = 0; state < out->len; ++state) {
        const uint64_t *sub = b.subsets+state*b.words;
        size_t nactive = 0;
        uint64_t active_bytes[4] = {0,0,0,0};
        for (size_t w = 0; w < b.words; ++w) {
            uint64_t bits = sub[w];
            while (bits) {
                unsigned bit = ctz64(bits);
                bits &= bits-1;
                size_t idx = w*64+bit;
                if (idx < used && !b.nfa[idx].epsilon) {
                    b.active[nactive++] = (int)idx;
                    for (int bw = 0; bw < 4; ++bw) active_bytes[bw] |= b.nfa[idx].bytes.word[bw];
                }
            }
        }
        int class_target[256];
        for (size_t k = 0; k < nclasses; ++k) class_target[k] = -2;
        for (unsigned c = 0; c < 256; ++c) {
            unsigned cls = byte_class[c];
            int target = class_target[cls];
            if (target == -2) {
                unsigned cw = c/64;
                uint64_t cb = UINT64_C(1) << (c%64);
                if (!(active_bytes[cw] & cb)) {
                    target = -1;
                } else {
                    memset(next,0,b.words*sizeof(*next));
                    for (size_t a = 0; a < nactive; ++a) {
                        const CeNfaState *n = &b.nfa[b.active[a]];
                        if ((n->bytes.word[cw] & cb) && n->out[0] >= 0) {
                            const uint64_t *ec = b.eps+(size_t)n->out[0]*b.words;
                            for (size_t w = 0; w < b.words; ++w) next[w] |= ec[w];
                        }
                    }
                    target = intern(&b,next);
                }
                class_target[cls] = target;
            }
            out->states[state].transitions[c] = target;
        }
    }
    free(b.subsets); free(b.subset_hashes); free(b.hash_table); free(b.eps);
    free(b.active); free(b.nfa); free(b.accepts); free(b.stack); free(start); free(next);
    return true;
}

void ce_dfa_free(CeDFA *dfa) { free(dfa->states); memset(dfa,0,sizeof(*dfa)); }

static bool begins(CeText source, size_t offset, CeText prefix) {
    return prefix.len <= source.len-offset && (!prefix.len || !memcmp(source.data+offset,prefix.data,prefix.len));
}

bool ce_dfa_lex(const CeGrammar *g, const CeDFA *dfa, CeText source, CeTokens *out, CeError *error) {
    memset(out,0,sizeof(*out)); size_t capacity = 0;
    for (size_t pos = 0; pos < source.len;) {
        unsigned c = source.data[pos];
        if (c == ' ' || (c >= 9 && c <= 13)) { ++pos; continue; }
        bool comment = false;
        for (size_t i = 0; i < g->ncomments; ++i) {
            CeComment def = g->comments[i];
            if (!def.open.len || !begins(source,pos,def.open)) continue;
            size_t begin = pos; pos += def.open.len;
            if (!def.close.len) while (pos < source.len && source.data[pos] != '\n') ++pos;
            else {
                while (pos < source.len && !begins(source,pos,def.close)) ++pos;
                if (pos == source.len) { ce_tokens_free(out); return ce_error(error,begin,"unterminated source comment"); }
                pos += def.close.len;
            }
            comment = true; break;
        }
        if (comment) continue;
        size_t end = pos; int symbol = -1, state = 0;
        for (size_t i = pos; i < source.len; ++i) {
            state = dfa->states[state].transitions[source.data[i]];
            if (state < 0) break;
            if (dfa->states[state].symbol >= 0) { symbol = dfa->states[state].symbol; end = i+1; }
        }
        if (symbol < 0) { ce_tokens_free(out); return ce_error(error,pos,"no lexical rule accepts byte 0x%02x",source.data[pos]); }
        if (out->len == capacity) { capacity = capacity ? capacity*2 : 256; out->data = ce_resize(out->data,capacity,sizeof(*out->data)); }
        out->data[out->len++] = (CeToken){symbol,{source.data+pos,end-pos},pos}; pos = end;
    }
    ce_lex_rewrite(g,out); return true;
}
