/* Sufficient split windows for byte scanners. In particular these checks
 * apply before knowing whether the source is tokenizable. Neither a token
 * nor the prefix of a comment can see the other side of a chosen boundary.
 * Workers publish in input order, including the first diagnostic. */
#include "lexical.h"

#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static bool pairs(const GsltByteMachine *m, CeByteSet blocked[256]) {
    /* Overapproximate all possible starts by all automaton rows. */
    CeByteSet *next_bytes=calloc(m->rows,sizeof(*next_bytes));
    if (!next_bytes) return false;
    for (uint32_t q=1;q<m->rows;++q)
        for (unsigned b=0;b<256;++b) if (gslt_byte_edge(m,q,b))
            next_bytes[q].word[b/64]|=UINT64_C(1)<<(b%64);
    for (uint32_t q=1;q<m->rows;++q) {
        for (unsigned a=0;a<256;++a) {
            uint32_t next=(uint32_t)gslt_byte_edge(m,q,a);
            if (!next) continue;
            for (unsigned j=0;j<4;++j)
                blocked[a].word[j]|=next_bytes[next].word[j];
        }
    }
    free(next_bytes);
    return true;
}

static bool spells(const uint64_t *letters, size_t n, CeText source, size_t i) {
    if (n>source.len-i) return false;
    for (size_t j=0;j<n;++j)
        if ((uint8_t)letters[j]!=source.data[i+j]) return false;
    return true;
}

/* Every potential opener counts, even inside a quoted token. Looking for
 * a complete closer after the most recent opener suffices for all earlier
 * ones of the same kind. A closer may itself straddle a proposed cut. */
static size_t partition(const CeLexPlan *p, CeText source, size_t *cuts, size_t wanted) {
    CeByteSet blocked[256]={0};
    if (!pairs(&p->machine,blocked)) return 1;
    size_t count=(p->nstarts-CE_LEX_COMMENTS)/4;
    size_t *active=count ? calloc(count,sizeof(*active)) : NULL;
    if (count && !active) return 1;
    size_t n=1, open=0, stop=0, width=source.len/wanted;
    for (size_t i=0;i<source.len && n<wanted;++i) {
        unsigned b=source.data[i];
        if (i>=n*width && i>=stop && !open &&
            !(blocked[source.data[i-1]].word[b/64] & (UINT64_C(1)<<(b%64))))
            cuts[n++]=i;
        for (size_t j=0;j<count;++j) {
            const uint32_t *d=p->starts+CE_LEX_COMMENTS+j*4;
            if (d[0]==d[1]) continue;
            if (spells(p->delimiter+d[0],d[1]-d[0],source,i)) {
                if (!active[j]) ++open;
                active[j]=i+d[1]-d[0];
            }
            if (!active[j] || i<active[j]) continue;
            size_t len=d[2]-d[1];
            if (len ? spells(p->delimiter+d[1],len,source,i) : b=='\n') {
                active[j]=0;
                --open;
                if (stop<i+len) stop=i+len;
            }
        }
    }
    free(active);
    return n;
}

typedef struct {
    const CeLexPlan *plan;
    CeText source;
    CeTokens tokens;
    CeError error;
    pthread_t thread;
    bool started, ok;
} Slice;

static void *read_slice(void *data) {
    Slice *s=data;
    s->ok=ce_lex_full(s->plan,s->source,&s->tokens,&s->error);
    return NULL;
}

bool ce_lex_parallel(const CeLexPlan *p, CeText source, size_t workers,
                     size_t *parts, CeTokens *out, CeError *error) {
    *out=(CeTokens){0};
    if (parts) *parts=1;
    if (!p || !p->starts || !source.data || source.len<2 || workers<2 || p->contextual)
        return ce_lex_full(p,source,out,error);
    long online=sysconf(_SC_NPROCESSORS_ONLN);
    if (online<2) return ce_lex_full(p,source,out,error);
    if (workers>(size_t)online) workers=(size_t)online;
    if (workers>source.len) workers=source.len;
    if (source.len>SIZE_MAX/sizeof(CeToken)) return ce_error(error,0,"lexical work space overflow");
    size_t *cuts=calloc(workers+1,sizeof(size_t));
    if (!cuts) return ce_lex_full(p,source,out,error);
    size_t n=partition(p,source,cuts,workers);
    cuts[n]=source.len;
    Slice *s=n>1 ? calloc(n,sizeof(*s)) : NULL;
    if (!s) { free(cuts); return ce_lex_full(p,source,out,error); }
    if (parts) *parts=n;
    for (size_t j=0;j<n;++j) {
        s[j].plan=p;
        s[j].source=(CeText){source.data+cuts[j],cuts[j+1]-cuts[j]};
        if (j) s[j].started=!pthread_create(&s[j].thread,NULL,read_slice,s+j);
    }
    for (size_t j=0;j<n;++j) if (!s[j].started) read_slice(s+j);
    bool ok=true;
    size_t total=0;
    for (size_t j=0;j<n;++j) {
        if (s[j].started && pthread_join(s[j].thread,NULL)) abort();
        if (ok && !s[j].ok) {
            ok=ce_error(error,cuts[j]+s[j].error.offset,"%s",s[j].error.message);
        }
        total+=s[j].tokens.len;
    }
    if (ok && total) {
        out->data=malloc(total*sizeof(*out->data));
        if (!out->data) ok=ce_error(error,0,"cannot join token records");
    }
    for (size_t j=0;j<n;++j) {
        if (ok) for (size_t k=0;k<s[j].tokens.len;++k) {
            CeToken t=s[j].tokens.data[k];
            t.offset+=cuts[j];
            out->data[out->len++]=t;
        }
        ce_tokens_free(&s[j].tokens);
    }
    free(s);
    free(cuts);
    return ok;
}
