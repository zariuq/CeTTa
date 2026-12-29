/* MeTTa supplies immutable texts. This adapter does no path lookup and
 * the independent OSLF archive has no dependency on the host. */
#define _POSIX_C_SOURCE 200809L
#include "cetta_module.h"
#include "oslf.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char *text(const Atom *a) {
    return a && a->kind==ATOM_GROUNDED && a->ground.gkind==GV_STRING &&
           !memchr(a->ground.sval,0,a->ground.slen)?a->ground.sval:NULL;
}

static bool natural(const Atom *a, size_t *value) {
    if (!a || a->kind!=ATOM_GROUNDED || a->ground.gkind!=GV_INT || a->ground.ival<0 ||
        (uint64_t)a->ground.ival>SIZE_MAX) return false;
    *value=(size_t)a->ground.ival;
    return true;
}

static bool options(Atom *list, CettaOslfReading *reading, size_t *work) {
    if (!list || list->kind!=ATOM_EXPR) return false;
    for (CettaExprLen i=0;i<list->expr.len;++i) {
        Atom *pair=list->expr.elems[i];
        if (pair->kind!=ATOM_EXPR || pair->expr.len!=2 || pair->expr.elems[0]->kind!=ATOM_SYMBOL)
            return false;
        const char *key=atom_name_cstr(pair->expr.elems[0]);
        Atom *value=pair->expr.elems[1];
        if (!strcmp(key,"work")) {
            if (*work || !natural(value,work) || !*work) return false;
            continue;
        }
        const char **slot=!strcmp(key,"allocate")?&reading->allocate:
                          !strcmp(key,"reflect")?&reading->reflect:
                          !strcmp(key,"via")?&reading->via:NULL;
        if (!slot || *slot || !(*slot=text(value)) || !**slot) return false;
    }
    if (!*work) *work=100000;
    return true;
}

static CettaOslf *installation(Atom *src, const char *theory, CettaOslfReading reading, FILE *err) {
    if (text(src)) {
        CettaOslfSource one={"Entry.module",text(src),src->ground.slen};
        return cetta_oslf_open_sources(&one,1,theory,reading,err);
    }
    if (!src || src->kind!=ATOM_EXPR || !src->expr.len) return NULL;
    size_t n=src->expr.len;
    CettaOslfSource *sources=calloc(n,sizeof(*sources));
    if (!sources) { fputs("cannot allocate source table",err); return NULL; }
    for (size_t i=0;i<n;++i) {
        Atom *row=src->expr.elems[i];
        if (row->kind!=ATOM_EXPR || row->expr.len!=2 ||
            !text(row->expr.elems[0]) || !text(row->expr.elems[1])) {
            free(sources);
            return NULL;
        }
        sources[i]=(CettaOslfSource){text(row->expr.elems[0]),text(row->expr.elems[1]),
                                    row->expr.elems[1]->ground.slen};
    }
    CettaOslf *handle=cetta_oslf_open_sources(sources,n,theory,reading,err);
    free(sources);
    return handle;
}

/* Only the caller touches the host arena. Workers borrow strings and
 * return verdicts, including separate answers for repeated questions. */
static Atom *decide_many(Arena *a, CettaOslf *t, Atom *rows, uint32_t workers, size_t work, FILE *err) {
    if (!rows->expr.len) return atom_expr(a,NULL,0);
    if (rows->expr.len>SIZE_MAX/sizeof(CettaOslfQuestion)) {
        fputs("too many questions",err);
        return NULL;
    }
    size_t n=(size_t)rows->expr.len;
    CettaOslfQuestion *questions=calloc(n,sizeof(*questions));
    CettaOslfVerdict *verdicts=calloc(n,sizeof(*verdicts));
    Atom **items=calloc(n,sizeof(*items));
    Atom *answer=NULL;
    if (!questions || !verdicts || !items) {
        fputs("cannot allocate question table",err);
        goto finish;
    }
    for (size_t i=0;i<n;++i) {
        Atom *row=rows->expr.elems[i];
        CettaOslfQuestion *q=questions+i;
        if (row->kind!=ATOM_EXPR || row->expr.len!=3 || !(q->formula=text(row->expr.elems[0])) ||
            !(q->term=text(row->expr.elems[1])) || !natural(row->expr.elems[2],&q->rounds)) {
            fprintf(err,"expected a formula, term and round count at question %zu",i+1);
            goto finish;
        }
    }
    if (cetta_oslf_decide_many(t,questions,n,verdicts,work,NULL,workers,NULL,err)) {
        for (size_t i=0;i<n;++i) items[i]=atom_symbol(a,cetta_oslf_verdict(verdicts[i]));
        answer=atom_expr(a,items,n);
    }
finish:
    free(items);
    free(verdicts);
    free(questions);
    return answer;
}

static Atom *request(Arena *a, const char *op, Atom **args, uint32_t argc) {
    bool decide=!strcmp(op,"decide"), evidence=!strcmp(op,"evidence"), query=decide||evidence;
    bool many=!strcmp(op,"decide_many"), emit=!many && !decide;
    const char *name=many?"oslf:decide-many":query?(decide?"oslf:decide":"oslf:evidence"):
        !strcmp(op,"image")?"oslf:image":!strcmp(op,"predicates")?"oslf:predicates":"oslf:program";
    CettaOslfReading reading={0};
    size_t rounds=0, work=0, workers=0;
    if (argc!=(many?5u:query?6u:3u) || !text(args[1]) || !options(args[argc-1],&reading,&work) ||
        (many && (args[2]->kind!=ATOM_EXPR || !natural(args[3],&workers) || !workers || workers>UINT32_MAX)) ||
        (query && (!text(args[2]) || !text(args[3]) || !natural(args[4],&rounds))))
        return atom_error(a,atom_symbol(a,name),atom_string(a,"invalid request or reading options"));
    char *data=NULL, *errors=NULL;
    size_t bytes=0, len=0;
    FILE *out=emit?open_memstream(&data,&bytes):NULL;
    FILE *err=open_memstream(&errors,&len);
    bool ok=err && (!emit || out);
    CettaOslf *t=ok?installation(args[0],text(args[1]),reading,err):NULL;
    CettaOslfVerdict result=CETTA_OSLF_ERROR;
    Atom *answer=NULL;
    if (!t) ok=false;
    else if (many) {
        answer=decide_many(a,t,args[2],(uint32_t)workers,work,err);
        ok=answer!=NULL;
    } else if (query) {
        result=cetta_oslf_decide(t,text(args[2]),text(args[3]),&rounds,1,work,NULL,out,err);
        ok=result!=CETTA_OSLF_ERROR;
    } else if (!strcmp(op,"image")) ok=cetta_oslf_image(t,out);
    else if (!strcmp(op,"predicates")) ok=cetta_oslf_predicates(t,out);
    else ok=cetta_oslf_program(t,NULL,work,out,err);
    cetta_oslf_close(t);
    if (out && fclose(out)) ok=false;
    if (err && fclose(err)) ok=false;
    if (!ok) {
        while (len && errors[len-1]=='\n') --len;
        answer=atom_error(a,atom_symbol(a,name),len?atom_string_n(a,errors,len):
                          atom_string(a,"expected module text or a list of named texts"));
    } else if (decide) answer=atom_symbol(a,cetta_oslf_verdict(result));
    else if (emit) answer=atom_string_n(a,data,bytes);
    free(data);
    free(errors);
    return answer;
}

bool cetta_oslf_module_call(struct CettaLibraryContext *ctx, Space *space, Arena *a,
                            Atom *head, Atom **args, uint32_t argc, CettaCallOutcome *out) {
    (void)ctx;
    (void)space;
    const char prefix[]="__cetta_lib_oslf_";
    if (!head || head->kind!=ATOM_SYMBOL) return false;
    const char *word=atom_name_cstr(head);
    if (strncmp(word,prefix,sizeof(prefix)-1)) return false;
    const char *op=word+sizeof(prefix)-1;
    if (strcmp(op,"decide") && strcmp(op,"decide_many") && strcmp(op,"evidence") &&
        strcmp(op,"image") && strcmp(op,"program") && strcmp(op,"predicates"))
        return false;
    *out=cetta_call_completed_value(request(a,op,args,argc));
    return true;
}
