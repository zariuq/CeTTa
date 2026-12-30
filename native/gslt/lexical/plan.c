/* Preparation has two boundaries. The same ordered family used by Cesta's
 * bootstrap feeds the regular-span compiler used by SyntaxGSLT. Its immutable
 * program is the input to both projections, ordered selection and alternatives. */
#include "lexical.h"

#include <limits.h>
#include <stdlib.h>
#include <string.h>

/* Allocation order depends on the order in which the host evaluated
 * regular-expression arguments. Start at the ordered roots and ends,
 * then visit successors in port order. Only named or reachable states
 * contribute to the key. Zero in numbers denotes an undiscovered state. */
static int visit(int old, int *numbers, int *order, int *count) {
    if (!numbers[old]) {
        order[*count]=old;
        numbers[old]=++*count;
    }
    return numbers[old]-1;
}

bool gslt_ordered_lexicon(CeArena *arena, const CeGrammar *g, CeLexicon *out, CeError *error) {
    CeLexicon a={0};
    if (!ce_lexicon(arena,g,&a,error)) return false;
    int *order=ce_alloc(arena,a.len*sizeof(*order));
    int *numbers=ce_alloc(arena,a.len*sizeof(*numbers));
    int count=0;
    for (size_t j=0;j<a.count;++j) {
        CeLexRule *r=a.rules+j;
        if ((size_t)r->start>=a.len || (size_t)r->end>=a.len)
            return ce_error(error,0,"invalid lexical endpoint");
        r->start=visit(r->start,numbers,order,&count);
        r->end=visit(r->end,numbers,order,&count);
    }
    CeNfaState *states=ce_alloc(arena,a.len*sizeof(*states));
    for (int j=0;j<count;++j) {
        CeNfaState n=a.states[order[j]];
        for (unsigned k=0;k<2;++k) if (n.out[k]>=0) {
            if ((size_t)n.out[k]>=a.len) return ce_error(error,0,"invalid lexical transition");
            n.out[k]=visit(n.out[k],numbers,order,&count);
        }
        states[j]=n;
    }
    *out=(CeLexicon){states,(size_t)count,a.rules,a.count};
    return true;
}

static bool member(CeByteSet set, unsigned b) {
    return (set.word[b/64] >> (b%64)) & 1;
}

/* Maximal disjoint intervals of one byte class, including zero and 255. */
static uint32_t intervals(CeByteSet bytes, CettaLpNativeUnicodeRange *ranges) {
    uint32_t n=0;
    for (unsigned b=0;b<256;) {
        if (!member(bytes,b)) { ++b; continue; }
        unsigned first=b++;
        while (b<256 && member(bytes,b)) ++b;
        if (ranges) ranges[n]=(CettaLpNativeUnicodeRange){first,b-1};
        ++n;
    }
    return n;
}

static bool determinize(CeArena *a, const CeLexicon *lex, RSDFAV1Program *dfa, CeError *error) {
    uint32_t *starts=ce_alloc(a,lex->count*sizeof(*starts));
    RSDFAV1NfaAccept *ends=ce_alloc(a,lex->count*sizeof(*ends));
    for (uint32_t i=0;i<lex->count;++i) {
        starts[i]=(uint32_t)lex->rules[i].start;
        ends[i]=(RSDFAV1NfaAccept){(uint32_t)lex->rules[i].end,i};
    }
    RSDFAV1NfaEdge *edges=ce_alloc(a,2*lex->len*sizeof(*edges));
    uint32_t n=0;
    for (uint32_t i=0;i<lex->len;++i) {
        const CeNfaState *s=lex->states+i;
        if (s->epsilon) {
            for (unsigned j=0;j<2;++j) if (s->out[j]>=0)
                edges[n++]=(RSDFAV1NfaEdge){i,(uint32_t)s->out[j],RSDFA_V1_NFA_EPSILON,NULL,0};
        } else if (s->out[0]>=0) {
            uint32_t count=intervals(s->bytes,NULL);
            if (!count) continue;
            CettaLpNativeUnicodeRange *ranges=ce_alloc(a,count*sizeof(*ranges));
            intervals(s->bytes,ranges);
            edges[n++]=(RSDFAV1NfaEdge){i,(uint32_t)s->out[0],RSDFA_V1_NFA_RANGES,ranges,count};
        }
    }
    uint32_t k=(uint32_t)lex->count;
    RSDFAV1Nfa nfa={(uint32_t)lex->len,starts,k,edges,n,ends,k,k};
    RSDFAV1Plan plan={0};
    RSDFAV1BuildOutcome outcome;
    char why[256]={0};
    bool ok=rsdfa_v1_plan_build(&nfa,UINT32_MAX,UINT32_MAX,&plan,&outcome,why,sizeof why) &&
            outcome==RSDFA_V1_BUILD_COMPLETED &&
            rsdfa_v1_plan_export_program(&plan,dfa,why,sizeof why);
    rsdfa_v1_plan_free(&plan);
    return ok || ce_error(error,0,"cannot prepare token automaton: %s",*why ? why : "index limit");
}

/* Only a suffix past an acceptance can be traversed again on rollback.
 * In its nonaccepting graph, every cycle meets a DFS back-edge target.
 * Index just those targets. Removing them leaves paths of bounded length.
 * A failed suffix records all such visits, each keyed by its input position.
 * No table is needed when all overrun paths are bounded. */
static uint32_t mark_cycles(const RSDFAV1Program *p, uint32_t *label) {
    typedef struct { uint32_t row, next; } Visit;
    CeArena tmp={0};
    Visit *path=ce_alloc(&tmp,p->state_len*sizeof(*path));
    uint8_t *color=ce_alloc(&tmp,p->state_len);
    uint32_t cols=0;
    for (uint32_t root=0;root<p->state_len;++root) {
        if (!p->states[root].accept_len) continue;
        size_t depth=1;
        path[0]=(Visit){root,0};
        while (depth) {
            Visit *v=path+depth-1;
            const RSDFAV1ProgramState *s=p->states+v->row;
            if (v->next==s->transition_len) {
                color[v->row]=2;
                --depth;
                continue;
            }
            uint32_t next=p->transitions[s->transition_begin+v->next++].target;
            if (p->states[next].accept_len) continue;
            if (color[next]==0) {
                color[next]=1;
                path[depth++]=(Visit){next,0};
            } else if (color[next]==1 && !label[next]) {
                label[next]=UINT32_C(0x80000000) | cols++;
            }
        }
    }
    ce_arena_free(&tmp);
    return cols;
}

/* Two bytes share a column exactly when they have the same transitions
 * in all states. A column address includes its stride so no product of
 * a state number and a dynamic alphabet size is needed on the hot path. */
static void pack_columns(CeArena *arena, const uint64_t *dense, GsltByteMachine *m) {
    uint64_t *columns=ce_alloc(arena,256*sizeof(*columns));
    uint64_t hash[256]={0};
    uint32_t rep[256], slot[512]={0};
    for (uint32_t q=1;q<m->rows;++q)
        for (unsigned b=0;b<256;++b)
            hash[b]=(hash[b]^dense[(size_t)q*256+b])*UINT64_C(1099511628211);
    for (unsigned b=0;b<256;++b) {
        unsigned k=(unsigned)(hash[b]^(hash[b]>>32))&511;
        while (slot[k]) {
            unsigned x=rep[slot[k]-1];
            uint32_t q=1;
            while (q<m->rows && dense[(size_t)q*256+b]==dense[(size_t)q*256+x]) ++q;
            if (q==m->rows) break;
            k=(k+1)&511;
        }
        if (!slot[k]) { rep[m->classes]=b; slot[k]=++m->classes; }
        columns[b]=(uint64_t)(slot[k]-1)*m->rows;
    }
    uint64_t *edges=ce_alloc(arena,(size_t)m->classes*m->rows*sizeof(*edges));
    for (unsigned c=0;c<m->classes;++c)
        for (uint32_t q=1;q<m->rows;++q)
            edges[(size_t)c*m->rows+q]=dense[(size_t)q*256+rep[c]];
    m->edges=edges;
    m->columns=columns;
}

bool gslt_byte_machine(CeArena *arena, const RSDFAV1Program *p,
                       GsltByteMachine *out, CeError *error) {
    char why[256];
    if (!rsdfa_v1_program_validate(p,why,sizeof why)) return ce_error(error,0,"%s",why);
    if (p->state_len>INT32_MAX || p->tag_len>INT32_MAX ||
        p->states[p->start_state].accept_len)
        return ce_error(error,0,"expected positive token lengths and 31-bit state and tag indices");
    for (uint32_t i=0;i<p->transition_len;++i)
        if (p->transitions[i].high>255)
            return ce_error(error,0,"a byte scanner requires a byte alphabet");
    for (uint32_t i=0;i<p->state_len;++i) {
        const RSDFAV1ProgramState *s=p->states+i;
        if (s->accept_len!=s->eof_accept_len ||
            (s->accept_len && memcmp(p->accept_tags+s->accept_begin,p->eof_accept_tags+s->eof_accept_begin,
                                     s->accept_len*sizeof(uint32_t))))
            return ce_error(error,0,"EOF-sensitive acceptance needs an EOF observation");
    }
    GsltByteMachine m={.start=p->start_state+1,.rows=p->state_len+1,
                       .kinds=p->tag_len,.tag_count=p->accept_tag_len};
    CeArena tmp={0};
    uint64_t *edges=ce_alloc(&tmp,(size_t)m.rows*256*sizeof(*m.edges));
    uint32_t *offsets=ce_alloc(arena,((size_t)m.rows+1)*sizeof(*m.offsets));
    uint32_t *tags=ce_alloc(arena,m.tag_count*sizeof(*m.tags));
    if (m.tag_count) memcpy(tags,p->accept_tags,m.tag_count*sizeof(*m.tags));
    uint32_t *label=ce_alloc(&tmp,p->state_len*sizeof(*label));
    for (uint32_t i=0;i<p->state_len;++i) {
        const RSDFAV1ProgramState *s=p->states+i;
        offsets[i+1]=s->accept_begin;
        if (s->accept_len) label[i]=p->accept_tags[s->accept_begin]+1;
    }
    offsets[m.rows]=m.tag_count;
    m.memo_columns=mark_cycles(p,label);
    for (uint32_t i=0;i<p->state_len;++i) {
        const RSDFAV1ProgramState *s=p->states+i;
        uint64_t *row=edges+((size_t)i+1)*256;
        for (uint32_t k=0;k<s->transition_len;++k) {
            RSDFAV1ProgramTransition t=p->transitions[s->transition_begin+k];
            uint64_t edge=((uint64_t)label[t.target]<<32) | (t.target+1);
            for (unsigned b=t.low;b<=t.high;++b) row[b]=edge;
        }
    }
    pack_columns(arena,edges,&m);
    ce_arena_free(&tmp);
    m.offsets=offsets;
    m.tags=tags;
    *out=m;
    return true;
}

/* First-byte dispatch retains authored opener order. The prefix function
 * tells a matcher how much of a block closer survives a mismatch. */
static bool trivia(CeLexPlan *plan, const CeGrammar *g, CeError *error) {
    if (g->ncomments>(UINT32_MAX-258)/4) return ce_error(error,0,"too many comment declarations");
    for (size_t i=0;i<g->ncomments;++i) {
        CeComment c=g->comments[i];
        if (c.open.len>UINT32_MAX-plan->ndelimiter ||
            c.close.len>UINT32_MAX-plan->ndelimiter-c.open.len)
            return ce_error(error,0,"comment delimiter index overflow");
        plan->ndelimiter+=c.open.len+c.close.len;
    }
    plan->nstarts=258+4*g->ncomments;
    uint32_t *table=plan->starts=ce_alloc(&plan->storage,plan->nstarts*sizeof(*table));
    uint64_t *text=plan->delimiter=ce_alloc(&plan->storage,plan->ndelimiter*sizeof(*text));
    table[256]=plan->machine.start;
    table[257]=plan->machine.memo_columns;
    uint32_t at=0;
    for (size_t i=g->ncomments;i>0;--i) {
        CeComment c=g->comments[i-1];
        if (!c.open.len) continue;
        uint32_t row=(uint32_t)(258+4*(i-1));
        uint8_t b=c.open.data[0];
        table[row+3]=table[b];
        table[b]=row;
        table[row]=at;
        for (size_t j=0;j<c.open.len;++j) text[at++]=c.open.data[j];
        uint32_t base=table[row+1]=at;
        uint32_t keep=0;
        for (uint32_t j=0;j<c.close.len;++j) {
            uint8_t ch=c.close.data[j];
            text[at++]=((uint64_t)(base+keep)<<8) | ch;
            while (keep && ch!=c.close.data[keep]) keep=(uint32_t)(text[base+keep]>>8)-base;
            if (j && ch==c.close.data[keep]) ++keep;
        }
        table[row+2]=at;
    }
    table[' ']=1;
    for (unsigned i=9;i<=13;++i) table[i]=1;
    return true;
}

/* The low word maps definition IDs to physical symbols. The high word
 * indexes rows by the preceding physical symbol. Later pair declarations
 * win, so scan a row in reverse declaration order. Zero means no symbol. */
static bool rewrites(CeLexPlan *p, const CeGrammar *g, const CeLexicon *a, CeError *error) {
    size_t base=1+(a->count>g->nsymbols ? a->count : g->nsymbols);
    p->contextual=g->npairs!=0;
    if (g->npairs>(UINT32_MAX-base)/2) return ce_error(error,0,"too many contextual rewrites");
    p->nspellings=base+2*g->npairs;
    uint64_t *map=p->spellings=ce_alloc(&p->storage,p->nspellings*sizeof(*map));
    for (size_t k=0;k<a->count;++k) {
        int symbol=a->rules[k].symbol;
        for (size_t j=0;j<g->nspellings;++j)
            if (g->spellings[j].physical==symbol) symbol=g->spellings[j].target;
        map[k+1]=(uint64_t)(symbol+1);
    }
    for (size_t j=0;j<g->npairs;++j) {
        int prev=g->pairs[j].previous;
        if (prev< -1 || (prev>=0 && (size_t)prev>=g->nsymbols))
            return ce_error(error,0,"invalid contextual symbol");
        if (map[prev+1]>>32) continue;
        map[prev+1]|=(uint64_t)base<<32;
        for (size_t i=g->npairs;i>0;--i) {
            CeLexPair pair=g->pairs[i-1];
            if (pair.previous==prev)
                map[base++]=((uint64_t)(pair.target+1)<<32) | (uint32_t)(pair.physical+1);
        }
        ++base;
    }
    p->nspellings=base;
    return true;
}

static bool fits(const CeLexicon *a, const CeFrozenLexicon *b) {
    if (a->len!=b->len || a->count!=b->machine.kinds) return false;
    for (size_t j=0;j<a->count;++j)
        if ((uint32_t)a->rules[j].start!=b->ends[j][0] ||
            (uint32_t)a->rules[j].end!=b->ends[j][1]) return false;
    for (size_t j=0;j<a->len;++j) {
        const CeNfaState *x=a->states+j, *y=b->states+j;
        if (x->epsilon!=y->epsilon || x->out[0]!=y->out[0] || x->out[1]!=y->out[1] ||
            memcmp(x->bytes.word,y->bytes.word,sizeof x->bytes.word)) return false;
    }
    return true;
}

bool ce_lex_select(const CeGrammar *g, const CeFrozenLexicon *bank, size_t count,
                   CeLexPlan *out, CeError *error) {
    CeArena tmp={0};
    CeLexPlan p={0};
    CeLexicon a={0};
    RSDFAV1Program dfa={0};
    bool ok=gslt_ordered_lexicon(&tmp,g,&a,error);
    for (size_t i=0;ok && i<count;++i) if (fits(&a,bank+i)) {
        p.machine=bank[i].machine;
        p.frozen=true;
        break;
    }
    if (ok && a.count && !p.frozen) {
        ok=determinize(&tmp,&a,&dfa,error) && gslt_byte_machine(&p.storage,&dfa,&p.machine,error);
    } else if (ok && !a.count) {
        /* A language admitting only empty text or trivia has no token definitions. */
        p.machine.start=1;
        p.machine.rows=2;
        p.machine.classes=1;
        p.machine.edges=ce_alloc(&p.storage,2*sizeof(uint64_t));
        p.machine.columns=ce_alloc(&p.storage,256*sizeof(uint64_t));
        p.machine.offsets=ce_alloc(&p.storage,3*sizeof(uint32_t));
    }
    if (ok) ok=trivia(&p,g,error) && rewrites(&p,g,&a,error);
    rsdfa_v1_program_free(&dfa);
    ce_arena_free(&tmp);
    if (ok) *out=p;
    else ce_lex_plan_free(&p);
    return ok;
}

bool ce_lex_plan(const CeGrammar *g, CeLexPlan *out, CeError *error) {
    return ce_lex_select(g,NULL,0,out,error);
}

void ce_lex_plan_free(CeLexPlan *p) {
    ce_arena_free(&p->storage);
    *p=(CeLexPlan){0};
}
