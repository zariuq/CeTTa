#include "lexical.h"
#include "entry.h"
#include "choices.h"

#include <stdlib.h>

_Static_assert(sizeof(GsltCandidate)==24 && offsetof(GsltCandidate,end)==8 &&
               offsetof(GsltCandidate,successor)==16,"candidate record layout");

void gslt_choices_end(GsltChoices *r) {
    free(r->path);
    free(r->seen);
    free(r->pending);
    *r=(GsltChoices){0};
}

bool gslt_choices_begin(GsltChoices *run, const GsltByteMachine *m,
                        CeText source, size_t start, CeError *error) {
    if (!m || !m->edges || !m->offsets || !m->start || m->start>=m->rows ||
        start>source.len || (source.len && !source.data) || source.len-start>SIZE_MAX/4)
        return ce_error(error,start,"invalid lexical cursor");
    GsltChoices r={.machine=m,.source=source,.saved={start,start,m->start}};
    if (source.len>start) r.path=malloc((source.len-start)*sizeof(*r.path));
    if (m->kinds) {
        r.seen=calloc(m->kinds,1);
        r.pending=malloc(m->kinds*sizeof(*r.pending));
    }
    if ((source.len>start && !r.path) || (m->kinds && (!r.seen || !r.pending))) {
        gslt_choices_end(&r);
        return ce_error(error,start,"cannot allocate lexical cursor");
    }
    *run=r;
    return true;
}

bool gslt_choices_resume(GsltChoices *r, uint64_t work, const GsltCandidate **items,
                         size_t *len, CeError *error) {
    const GsltByteMachine *m=r->machine;
    if (!m || r->complete || !items || !len)
        return ce_error(error,r->saved[0],"invalid alternative continuation");
    TcWordSpans spans={0};
    TC_WORD_SPAN(spans,ce_choices,input,r->source.data,r->source.len);
    TC_WORD_SPAN(spans,ce_choices,edges,m->edges,(size_t)m->rows*m->classes);
    TC_WORD_SPAN(spans,ce_choices,columns,m->columns,256);
    TC_WORD_SPAN(spans,ce_choices,offsets,m->offsets,(size_t)m->rows+1);
    TC_WORD_SPAN(spans,ce_choices,tags,m->tags,m->tag_count);
    TC_WORD_SPAN(spans,ce_choices,path,r->path,r->source.len-r->saved[0]);
    TC_WORD_SPAN(spans,ce_choices,seen,r->seen,m->kinds);
    TC_WORD_SPAN(spans,ce_choices,output,(uint64_t *)(void *)r->pending,(size_t)m->kinds*3);
    TC_WORD_SPAN(spans,ce_choices,state,r->saved,sizeof r->saved/sizeof r->saved[0]);
    uint64_t limit=work>UINT64_MAX-r->work ? UINT64_MAX : r->work+work;
    TcIsaRuntimeFrame f;
    if (!tc_word_invoke(&ce_choices_contract,ce_choices,&spans,&f,r->work,limit,NULL) ||
        f.ret_val>1 || r->saved[5]>m->kinds)
        return ce_error(error,r->saved[0],"invalid alternative machine call");
    r->work=f.fuel_used;
    r->complete=f.ret_val==0;
    *len=r->complete ? r->saved[5] : 0;
    *items=r->complete ? r->pending : NULL;
    return true;
}
