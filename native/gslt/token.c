/* Token carriers are regular languages over Unicode scalars. Parse the
 * Reg fragment of the LBNF document grammar with Cesta. The lexical
 * alphabet and wiring of compound expressions come from the same
 * presentations used by the source reader. The shared DFA compiler
 * builds the object-signature table and the reader keeps its states. */
#define _POSIX_C_SOURCE 200809L
#include "presentation.h"
#include "../../experiments/gslt2parse_foundation/native/regular_span_dfa_v1.h"
#include "../../src/utf8.h"
#include <stdio.h>
#include <stdlib.h>

typedef enum { RX_ALT, RX_SEQ, RX_STAR, RX_MINUS, RX_RANGE, RX_ANY, RX_EPS, RX_EMPTY } RxKind;
typedef struct Rx {
    RxKind kind;
    uint32_t lo, hi;
    const struct Rx *a, *b;
} Rx;

typedef struct {
    unsigned count;
    unsigned edges[4][2];
} Wiring;
#include "token_rules.h"

static const Rx epsilon={.kind=RX_EPS}, empty_language={.kind=RX_EMPTY};

static const Rx *expression(CeArena *a, Rx term) {
    Rx *r=ce_alloc(a,sizeof(*r));
    *r=term;
    return r;
}

static const Rx *word(CeArena *a, CeText raw, bool alternatives, bool single, CeError *error) {
    size_t pos=0, len=0;
    CeText text;
    if (!ce_quoted_value(a,raw,&pos,&text,error) || pos!=raw.len) return NULL;
    uint32_t *points=ce_alloc(a,text.len*sizeof(*points));
    for (pos=0;pos<text.len;) {
        uint32_t width;
        if (!cetta_utf8_decode_one(text.data,text.len,pos,points+len,&width)) return NULL;
        ++len;
        pos+=width;
    }
    if (single && len!=1) return NULL;
    const Rx *r=alternatives?&empty_language:&epsilon;
    for (size_t i=0;i<len;++i) {
        uint32_t lo=points[i];
        while (alternatives && i+1<len && points[i]+1==points[i+1]) ++i;
        const Rx *range=expression(a,(Rx){.kind=RX_RANGE,.lo=lo,.hi=points[i]});
        r=expression(a,(Rx){.kind=alternatives?RX_ALT:RX_SEQ,.a=r,.b=range});
    }
    return r;
}

static const Rx *regular(CeArena *a, const CeGrammar *g, CeTree *p, CeError *error) {
    if (p->production<0) return NULL;
    CeText op=g->productions[p->production].label;
    if (ce_is(op,"REps")) return &epsilon;
    if (ce_is(op,"RAny")) return &rx_any;
    if (ce_is(op,"RDigit")) return &rx_digit;
    if (ce_is(op,"RLetter")) return &rx_letter;
    if (ce_is(op,"RUpper")) return &rx_upper;
    if (ce_is(op,"RLower")) return &rx_lower;
    if (ce_is(op,"RAlts") || ce_is(op,"RSeqs") || ce_is(op,"RChar"))
        return word(a,p->children[0]->spelling,ce_is(op,"RAlts"),ce_is(op,"RChar"),error);
    if (!p->len) return NULL;
    const Rx *x=regular(a,g,p->children[0],error);
    if (!x) return NULL;
    if (ce_is(op,"ROpt")) return expression(a,(Rx){.kind=RX_ALT,.a=&epsilon,.b=x});
    if (ce_is(op,"RPlus") || ce_is(op,"RStar")) {
        const Rx *star=expression(a,(Rx){.kind=RX_STAR,.a=x});
        return ce_is(op,"RStar")?star:expression(a,(Rx){.kind=RX_SEQ,.a=x,.b=star});
    }
    if (p->len!=2 || !(ce_is(op,"RSeq") || ce_is(op,"RMinus") || ce_is(op,"RAlt"))) return NULL;
    const Rx *y=regular(a,g,p->children[1],error);
    return y?expression(a,(Rx){.kind=ce_is(op,"RAlt")?RX_ALT:ce_is(op,"RMinus")?RX_MINUS:RX_SEQ,
                               .a=x,.b=y}):NULL;
}

/* Reuse the token spellings of the original parse, including the
 * distinction between a quoted character and a punctuation literal. */
static const Rx *read_pattern(GsltReader *o, CeArena *a, CeTree *items) {
    if (!items) return &rx_ident;
    CeGrammar g={0};
    CeForest forest={.root=-1};
    CeTokens tokens={ce_alloc(a,items->len*sizeof(CeToken)),items->len};
    CeTree *tree=NULL;
    const Rx *result=NULL;
    CeText text=ce_text(a,token_grammar,sizeof(token_grammar)-1);
    if (!ce_grammar_read(&g,text,o->error) || !ce_grammar_finish(&g,o->error) || !g.nentries) goto done;
    for (size_t i=0;i<items->len;++i) {
        CeTree *part=items->children[i];
        if (part->production<0) goto done;
        CeProduction prod=o->grammar->productions[part->production];
        if (prod.len!=1 || part->len>1) goto done;
        CeSymbol sym=o->grammar->symbols[prod.rhs[0]];
        bool literal=!part->len || ce_is(prod.label,"RegName");
        CeText value=part->len?part->children[0]->spelling:sym.name;
        CeText name=literal?value:sym.name;
        size_t k=0;
        while (k<g.nsymbols && (g.symbols[k].kind!=(literal?CE_LITERAL:CE_TOKEN) ||
                                !ce_equal(g.symbols[k].name,name))) ++k;
        if (k==g.nsymbols) goto done;
        tokens.data[i]=(CeToken){(int)k,value,part->offset};
    }
    if (ce_parse(&g,&tokens,g.entries[0],&forest,o->error) &&
        ce_tree_from_forest(&g,&forest,&tokens,a,&tree,o->error))
        result=regular(a,&g,tree,o->error);
done:
    ce_forest_free(&forest);
    ce_grammar_free(&g);
    return result;
}

typedef struct {
    CeArena *arena;
    RSDFAV1NfaEdge *edges;
    uint32_t states, count, capacity;
} Machine;

static bool edge(Machine *m, uint32_t from, uint32_t to,
                 const CettaLpNativeUnicodeRange *ranges, uint32_t n) {
    if (m->count==m->capacity) {
        if (m->capacity>UINT32_MAX/2) return false;
        uint32_t capacity=m->capacity?m->capacity*2:32;
        m->edges=ce_resize(m->edges,capacity,sizeof(*m->edges));
        m->capacity=capacity;
    }
    m->edges[m->count++]=(RSDFAV1NfaEdge){from,to,n?RSDFA_V1_NFA_RANGES:RSDFA_V1_NFA_EPSILON,ranges,n};
    return true;
}

static bool interval(Machine *m, uint32_t from, uint32_t to, uint32_t lo, uint32_t hi) {
    CettaLpNativeUnicodeRange *range=ce_alloc(m->arena,sizeof(*range));
    *range=(CettaLpNativeUnicodeRange){lo,hi};
    return edge(m,from,to,range,1);
}

static bool automaton(CeArena *, const Rx *, RSDFAV1Program *);

static bool difference(Machine *m, const Rx *x, uint32_t from, uint32_t to) {
    RSDFAV1Program left={0}, right={0}, product={0};
    RSDFAV1BuildOutcome outcome;
    bool ok=false;
    if (!automaton(m->arena,x->a,&left) || !automaton(m->arena,x->b,&right) ||
        !rsdfa_v1_program_tag_difference(&left,0,&right,0,UINT32_MAX,UINT32_MAX,&product,&outcome,NULL,0) ||
        outcome!=RSDFA_V1_BUILD_COMPLETED || product.state_len>UINT32_MAX-m->states) goto done;
    uint32_t base=m->states;
    m->states+=product.state_len;
    if (!edge(m,from,base+product.start_state,NULL,0)) goto done;
    for (uint32_t i=0;i<product.state_len;++i) {
        RSDFAV1ProgramState s=product.states[i];
        if (s.accept_len && !edge(m,base+i,to,NULL,0)) goto done;
        for (uint32_t j=0;j<s.transition_len;++j) {
            RSDFAV1ProgramTransition e=product.transitions[s.transition_begin+j];
            if (!interval(m,base+i,base+e.target,e.low,e.high)) goto done;
        }
    }
    ok=true;
done:
    rsdfa_v1_program_free(&left);
    rsdfa_v1_program_free(&right);
    rsdfa_v1_program_free(&product);
    return ok;
}

static bool connect(Machine *m, const Rx *x, uint32_t from, uint32_t to) {
    static const CettaLpNativeUnicodeRange scalars[]={{0,0xd7ff},{0xe000,0x10ffff}};
    if (x->kind==RX_EMPTY) return true;
    if (x->kind==RX_EPS) return edge(m,from,to,NULL,0);
    if (x->kind==RX_ANY) return edge(m,from,to,scalars,2);
    if (x->kind==RX_RANGE) return interval(m,from,to,x->lo,x->hi);
    if (x->kind==RX_MINUS) return difference(m,x,from,to);
    if (m->states>UINT32_MAX-4) return false;
    uint32_t n=m->states, ports[]={from,to,n,n+1,n+2,n+3};
    m->states+=x->b?4:2;
    const Wiring *w=wiring+x->kind;
    for (unsigned i=0;i<w->count;++i)
        if (!edge(m,ports[w->edges[i][0]],ports[w->edges[i][1]],NULL,0)) return false;
    return connect(m,x->a,n,n+1) && (!x->b || connect(m,x->b,n+2,n+3));
}

static bool automaton(CeArena *a, const Rx *x, RSDFAV1Program *dfa) {
    Machine m={.arena=a,.states=2};
    RSDFAV1Plan plan={0};
    RSDFAV1BuildOutcome outcome;
    uint32_t start=0;
    RSDFAV1NfaAccept end={1,0};
    bool ok=connect(&m,x,0,1);
    RSDFAV1Nfa nfa={m.states,&start,1,m.edges,m.count,&end,1,1};
    ok=ok && rsdfa_v1_plan_build(&nfa,UINT32_MAX,UINT32_MAX,&plan,&outcome,NULL,0) &&
        outcome==RSDFA_V1_BUILD_COMPLETED && rsdfa_v1_plan_export_program(&plan,dfa,NULL,0);
    rsdfa_v1_plan_free(&plan);
    free(m.edges);
    return ok;
}

/* Only paths that can reach an accepting state denote words. In
 * particular a cycle left by language subtraction can be dead. */
static void mark_words(CeArena *a, GsltToken *token) {
    typedef struct Prior { size_t state; struct Prior *next; } Prior;
    Prior **reverse=ce_alloc(a,token->count*sizeof(*reverse));
    size_t *queue=ce_alloc(a,token->count*sizeof(*queue));
    size_t used=0;
    for (size_t i=0;i<token->count;++i) {
        GsltState *s=token->states+i;
        if ((s->productive=s->accepts)) queue[used++]=i;
        for (size_t j=0;j<s->count;++j) {
            uint32_t target=s->edges[j].target;
            Prior *p=ce_alloc(a,sizeof(*p));
            *p=(Prior){i,reverse[target]};
            reverse[target]=p;
        }
    }
    for (size_t i=0;i<used;++i) for (Prior *p=reverse[queue[i]];p;p=p->next) {
        GsltState *s=token->states+p->state;
        if (s->productive) continue;
        s->productive=true;
        queue[used++]=p->state;
    }
}

static bool save_token(CeArena *a, GsltToken *token, const RSDFAV1Program *dfa) {
    char *data=NULL;
    size_t bytes=0;
    FILE *out=open_memstream(&data,&bytes);
    if (!out) return false;
    token->count=dfa->state_len;
    token->start=dfa->start_state;
    token->states=ce_alloc(a,token->count*sizeof(*token->states));
    fprintf(out,"(dfa %u",dfa->start_state);
    for (uint32_t i=0;i<dfa->state_len;++i) {
        RSDFAV1ProgramState s=dfa->states[i];
        GsltState *state=token->states+i;
        state->accepts=s.accept_len || s.eof_accept_len;
        state->count=s.transition_len;
        state->edges=ce_alloc(a,state->count*sizeof(*state->edges));
        fprintf(out," (%d",state->accepts);
        for (uint32_t j=0;j<s.transition_len;++j) {
            RSDFAV1ProgramTransition e=dfa->transitions[s.transition_begin+j];
            state->edges[j]=(GsltInterval){e.low,e.high,e.target};
            fprintf(out," (%u %u %u)",e.low,e.high,e.target);
        }
        fputc(')',out);
    }
    fputc(')',out);
    bool ok=!ferror(out);
    if (fclose(out)) ok=false;
    if (ok) token->table=(const char *)ce_text(a,(const unsigned char *)data,bytes).data;
    free(data);
    return ok;
}

bool gslt_token(GsltReader *o, Theory *t, const char *sort, CeTree *items) {
    const GsltToken *earlier=token_at(t,sort);
    if (earlier)
        return earlier->source==items ||
               (earlier->source && items && ce_tree_equal(o->grammar,earlier->source,items)) ||
               ce_error(o->error,items?items->offset:0,"conflicting token declarations for %s",sort);
    GsltToken *token=ce_alloc(o->arena,sizeof(*token));
    CeArena local={0};
    const Rx *x=!items && same(sort,"Char")?&rx_any:read_pattern(o,&local,items);
    RSDFAV1Program dfa={0};
    bool ok=x && automaton(&local,x,&dfa) && save_token(o->arena,token,&dfa);
    if (ok) mark_words(&local,token);
    rsdfa_v1_program_free(&dfa);
    ce_arena_free(&local);
    if (!ok) return ce_error(o->error,items?items->offset:0,"invalid token language for %s",sort);
    token->sort=sort;
    token->source=items;
    token->next=t->tokens;
    t->tokens=token;
    return true;
}

bool gslt_token_accepts(const GsltToken *token, const char *text) {
    const GsltState *s=token->states+token->start;
    size_t n=strlen(text);
    for (size_t pos=0;pos<n;) {
        uint32_t cp, width;
        if (!cetta_utf8_decode_one((const unsigned char *)text,n,pos,&cp,&width)) return false;
        pos+=width;
        size_t i=0, stop=s->count;
        while (i<stop) {
            size_t k=i+(stop-i)/2;
            if (s->edges[k].last<cp) i=k+1;
            else stop=k;
        }
        if (i==s->count || cp<s->edges[i].first) return false;
        s=token->states+s->edges[i].target;
    }
    return s->accepts;
}
