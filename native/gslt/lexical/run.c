/* Invoke a linked, admitted image. A whole run borrows the same input,
 * including across pauses. Results stay private until the closing step. */
#include "lexical.h"
#include "scan.h"
#include "entry.h"

#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

_Static_assert(sizeof(CeToken)==32 && offsetof(CeToken,symbol)==0 &&
               offsetof(CeToken,text.data)==8 && offsetof(CeToken,text.len)==16 &&
               offsetof(CeToken,offset)==24,"source span record layout");

bool ce_lex_begin(CeLexRun *run, const CeLexPlan *p, CeText source, CeError *error) {
    if (!p || !p->starts || (source.len && !source.data))
        return ce_error(error,0,"invalid lexical plan or input");
    size_t cols=p->machine.memo_columns;
    if (source.len>SIZE_MAX/sizeof(CeToken) || (cols && source.len>SIZE_MAX/cols))
        return ce_error(error,0,"lexical work space overflow");
    *run=(CeLexRun){.plan=p,.source=source,.status=CE_LEX_PAUSED};
    return true;
}

bool ce_lex_grow(CeLexRun *r, CeText buffer, CeError *error) {
    if (!r->plan || (r->status!=CE_LEX_PAUSED && r->status!=CE_LEX_OPEN) ||
        r->saved[8] || !buffer.data || buffer.len<=r->source.len ||
        (r->exposed && memcmp(r->source.data,buffer.data,r->exposed)))
        return ce_error(error,0,"cannot replace a closed or changed lexical prefix");
    size_t cols=r->plan->machine.memo_columns;
    if (buffer.len>SIZE_MAX/sizeof(CeToken) || (cols && buffer.len>SIZE_MAX/cols))
        return ce_error(error,0,"lexical work space overflow");
    /* No token has had its source pointer installed yet. */
    r->source=buffer;
    return true;
}

/* Bit (position * columns + column) keeps its identity when the buffer
 * grows. Exposing a small prefix of a large reservation costs only that
 * prefix. A partial last byte survives the next grant unchanged. */
static bool reserve_marks(CeLexRun *r, size_t exposed) {
    size_t bits=exposed*r->plan->machine.memo_columns;
    size_t bytes=bits/8+(bits%8!=0);
    if (bytes<=r->memo_bytes) return true;
    if (bytes<2*r->memo_bytes) bytes=2*r->memo_bytes;
    uint8_t *extended=realloc(r->failed,bytes);
    if (!extended) return false;
    memset(extended+r->memo_bytes,0,bytes-r->memo_bytes);
    r->failed=extended;
    r->memo_bytes=bytes;
    return true;
}

static bool reserve(CeLexRun *r, size_t count) {
    if (r->capacity>=count) return true;
    if (count>r->source.len) return false;
    size_t capacity=r->capacity ? 2*r->capacity : 16;
    if (capacity<count) capacity=count;
    if (capacity>r->source.len) capacity=r->source.len;
    CeToken *p=realloc(r->pending,capacity*sizeof(*p));
    if (!p) return false;
    r->pending=p;
    r->capacity=capacity;
    return true;
}

static CeLexResult fault(CeLexRun *r, CeError *error, const char *why) {
    ce_error(error,r->saved[0],"%s",why);
    return r->status=CE_LEX_FAULT;
}

static bool invoke(CeLexRun *r, uint64_t limit, TcIsaRuntimeFrame *f) {
    const CeLexPlan *p=r->plan;
    const GsltByteMachine *m=&p->machine;
    TcWordSpans spans={0};
    TC_WORD_SPAN(spans,ce_scan,input,r->source.data,r->exposed);
    TC_WORD_SPAN(spans,ce_scan,edges,m->edges,(size_t)m->rows*m->classes);
    TC_WORD_SPAN(spans,ce_scan,columns,m->columns,256);
    TC_WORD_SPAN(spans,ce_scan,starts,p->starts,p->nstarts);
    TC_WORD_SPAN(spans,ce_scan,delimiter,p->delimiter,p->ndelimiter);
    TC_WORD_SPAN(spans,ce_scan,spellings,p->spellings,p->nspellings);
    TC_WORD_SPAN(spans,ce_scan,state,r->saved,sizeof r->saved/sizeof r->saved[0]);
    TC_WORD_SPAN(spans,ce_scan,output,(uint64_t *)(void *)r->pending,r->capacity*4);
    TC_WORD_SPAN(spans,ce_scan,failed,r->failed,r->memo_bytes);
    const TcIsaProgram *reference=NULL;
#if TISA_DEV_REFERENCE
    reference=r->reference;
#endif
    return tc_word_invoke(&ce_scan_contract,ce_scan,&spans,f,r->work,limit,reference) &&
           f->ret_val<=CE_LEX_OPEN_COMMENT;
}

CeLexResult ce_lex_resume(CeLexRun *r, size_t exposed, bool closed, uint64_t work,
                          CeTokens *out, CeError *error) {
    if (!r->plan || !out || (r->status!=CE_LEX_PAUSED && r->status!=CE_LEX_OPEN) ||
        exposed<r->exposed || exposed>r->source.len ||
        (r->saved[8] && (!closed || exposed!=r->exposed)))
        return fault(r,error,"invalid scanner continuation");
    r->exposed=exposed;
    r->saved[8]=closed;
    uint64_t limit=work>UINT64_MAX-r->work ? UINT64_MAX : r->work+work;
    /* Each new byte requires at least one paid step, including in the
     * vectorized loop. A tiny first grant may expose a very large input. */
    size_t reachable=limit<exposed ? (size_t)limit : exposed;
    if (work && !reserve_marks(r,reachable))
        return fault(r,error,"cannot allocate lexical rollback table");
    if (work && !r->capacity && reachable && !reserve(r,reachable/4+1))
        return fault(r,error,"cannot allocate token records");
    do {
        TcIsaRuntimeFrame f;
        if (!invoke(r,limit,&f) || r->saved[7]>r->capacity || r->saved[0]>exposed)
            return fault(r,error,"invalid lexical machine call");
        r->work=f.fuel_used;
        r->status=(CeLexResult)f.ret_val;
        if (r->status==CE_LEX_OUTPUT && !reserve(r,r->capacity+1))
            return fault(r,error,"cannot extend token records");
    } while (r->status==CE_LEX_OUTPUT);
    size_t at=r->saved[0];
    if (r->status==CE_LEX_BAD_BYTE) {
        if (at>=exposed) return fault(r,error,"missing refused byte");
        ce_error(error,at,"no lexical rule accepts byte 0x%02x",r->source.data[at]);
    } else if (r->status==CE_LEX_OPEN_COMMENT) {
        ce_error(error,at,"unterminated source comment");
    } else if (r->status==CE_LEX_COMPLETE) {
        if (!closed || at!=exposed) return fault(r,error,"premature end of input");
        for (size_t j=0;j<r->saved[7];++j) {
            CeToken *t=r->pending+j;
            if (t->offset>=exposed || !t->text.len || t->text.len>exposed-t->offset)
                return fault(r,error,"invalid lexical span");
            t->text.data=r->source.data+t->offset;
        }
        *out=(CeTokens){r->pending,r->saved[7]};
        r->pending=NULL;
    }
    return r->status;
}

void ce_lex_end(CeLexRun *r) {
    free(r->pending);
    free(r->failed);
    *r=(CeLexRun){0};
}

bool ce_lex_full(const CeLexPlan *plan, CeText source, CeTokens *out, CeError *error) {
    CeLexRun run={0};
    *out=(CeTokens){0};
    if (!ce_lex_begin(&run,plan,source,error)) return false;
    CeLexResult result=ce_lex_resume(&run,source.len,true,UINT64_MAX,out,error);
    if (result==CE_LEX_PAUSED || result==CE_LEX_OPEN)
        ce_error(error,run.saved[0],"unfinished lexical scan");
    if (getenv("CESTA_LEX_REPORT"))
        fprintf(stderr,"cesta lexer=t-isa bytes=%zu work=%" PRIu64 " tokens=%zu tables=%s status=%d\n",
                source.len,run.work,out->len,plan->frozen ? "frozen" : "derived",(int)result);
    ce_lex_end(&run);
    return result==CE_LEX_COMPLETE;
}
