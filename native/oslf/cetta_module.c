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

static bool options(Arena *a, Atom *list, CettaOslfReading *reading, size_t *work) {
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
        if (!strcmp(key,"definitions")) {
            if (reading->definition_text || !(reading->definition_text=text(value))) return false;
            continue;
        }
        if (!strcmp(key,"library")) {
            if (reading->library.count || value->kind!=ATOM_EXPR || !value->expr.len ||
                value->expr.len>SIZE_MAX/sizeof(const char *)) return false;
            const char **dirs=arena_alloc(a,value->expr.len*sizeof(*dirs));
            if (!dirs) return false;
            for (size_t j=0;j<value->expr.len;++j) {
                dirs[j]=text(value->expr.elems[j]);
                if (!dirs[j] || !dirs[j][0] || dirs[j][0]=='/') return false;
            }
            reading->library=(CettaGsltLibrary){dirs,value->expr.len};
            continue;
        }
        const char **slot=!strcmp(key,"allocate")?&reading->allocate:
                          !strcmp(key,"reflect")?&reading->reflect:
                          !strcmp(key,"strategy")?&reading->strategy:
                          !strcmp(key,"notation")?&reading->notation:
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

/* A batch shares the ambient context. Keep it on each answer so an
 * individual result cannot lose the premises when selected from a list. */
static Atom *assumptions(Arena *a, const CettaOslf *t) {
    const CettaGsltLaw *laws=NULL;
    size_t n=cetta_oslf_assumptions(t,&laws);
    if (!n) return NULL;
    Atom **items=arena_alloc(a,n*sizeof(*items));
    if (!items) return NULL;
    for (size_t i=0;i<n;++i) {
        Atom *pair[]={atom_string(a,laws[i].theory),atom_string(a,laws[i].law)};
        if (!pair[0] || !pair[1] || !(items[i]=atom_expr(a,pair,2))) return NULL;
    }
    return atom_expr(a,items,n);
}

static Atom *decision(Arena *a, Atom *basis, CettaOslfVerdict v) {
    Atom *answer=atom_symbol(a,cetta_oslf_verdict(v));
    if (!basis) return answer;
    Atom *fields[]={atom_symbol(a,"oslf:assuming"),basis,answer};
    return atom_expr(a,fields,3);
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
        Atom *basis=assumptions(a,t);
        if (!basis && cetta_oslf_assumptions(t,NULL)) {
            fputs("cannot allocate equational context",err);
            goto finish;
        }
        for (size_t i=0;i<n;++i) items[i]=decision(a,basis,verdicts[i]);
        answer=atom_expr(a,items,n);
    }
finish:
    free(items);
    free(verdicts);
    free(questions);
    return answer;
}

static Atom *round_record(Arena *a, const CettaOslf *t, CettaOslfVerdict v,
                          const char *proof, size_t bytes, CettaOslfReuse reuse) {
    Atom *basis=assumptions(a,t);
    if (!basis && cetta_oslf_assumptions(t,NULL)) return NULL;
    Atom *used[]={atom_symbol(a,"oslf:reuse"),atom_int(a,(int64_t)reuse.reused),
                  atom_int(a,(int64_t)reuse.computed),atom_int(a,(int64_t)reuse.dropped)};
    Atom *changed[]={atom_symbol(a,"oslf:changes"),atom_bool(a,reuse.forward_changed),
                     atom_bool(a,reuse.inverse_changed),atom_bool(a,reuse.definitions_changed)};
    Atom *steps[]={atom_symbol(a,"oslf:steps"),atom_int(a,(int64_t)reuse.attempted_steps),
                   atom_int(a,(int64_t)reuse.rechecked_steps),atom_bool(a,reuse.witness_declined)};
    Atom *row[]={atom_symbol(a,"oslf:round"),decision(a,basis,v),atom_string_n(a,proof,bytes),
                atom_expr(a,used,4),atom_expr(a,changed,4),atom_expr(a,steps,4)};
    return atom_expr(a,row,6);
}

/* A value-level sequence owns one search. Every stage supplies the
 * complete interpretation, including any body text. Nothing remains
 * installed when the call returns or a later stage is malformed. */
static Atom *refine(Arena *a, const char *goal, const char *subject, Atom *stages, FILE *err) {
    size_t n=(size_t)stages->expr.len;
    Atom **rows=calloc(n,sizeof(*rows));
    CettaOslfSearch *search=cetta_oslf_search(goal,subject);
    Atom *answer=NULL;
    if (!rows || !search) {
        fputs("cannot allocate refinement",err);
        goto finish;
    }
    for (size_t i=0;i<n;++i) {
        Atom *stage=stages->expr.elems[i];
        CettaOslfReading reading={0};
        size_t rounds=0, work=0;
        if (stage->kind!=ATOM_EXPR || stage->expr.len!=4 || !text(stage->expr.elems[1]) ||
            !natural(stage->expr.elems[2],&rounds) || !options(a,stage->expr.elems[3],&reading,&work)) {
            fprintf(err,"expected source, theory, rounds and options at stage %zu",i+1);
            goto finish;
        }
        CettaOslf *t=installation(stage->expr.elems[0],text(stage->expr.elems[1]),reading,err);
        if (!t) {
            fprintf(err,"cannot install the presentation at stage %zu",i+1);
            goto finish;
        }
        char *data=NULL;
        size_t bytes=0;
        CettaOslfReuse reuse={0};
        FILE *out=open_memstream(&data,&bytes);
        if (out) {
            CettaOslfVerdict v=cetta_oslf_advance(search,t,rounds,work,NULL,&reuse,out,err);
            if (!fclose(out) && v!=CETTA_OSLF_ERROR)
                rows[i]=round_record(a,t,v,data,bytes,reuse);
        }
        free(data);
        cetta_oslf_close(t);
        if (!rows[i]) {
            fprintf(err,"cannot finish stage %zu",i+1);
            goto finish;
        }
    }
    answer=atom_expr(a,rows,n);
finish:
    free(rows);
    cetta_oslf_search_close(search);
    return answer;
}

static Atom *request(Arena *a, const char *op, Atom **args, uint32_t argc) {
    bool decide=!strcmp(op,"decide"), evidence=!strcmp(op,"evidence"), query=decide||evidence;
    bool many=!strcmp(op,"decide_many"), replay=!strcmp(op,"replay");
    bool staged=!strcmp(op,"refine"), emit=!many && !decide && !replay && !staged;
    const char *name=staged?"oslf:refine":many?"oslf:decide-many":replay?"oslf:replay":query?(decide?"oslf:decide":"oslf:evidence"):
        !strcmp(op,"image")?"oslf:image":!strcmp(op,"predicates")?"oslf:predicates":"oslf:program";
    CettaOslfReading reading={0};
    size_t rounds=0, work=0, workers=0;
    if (staged) {
        if (argc!=3 || !text(args[0]) || !text(args[1]) || args[2]->kind!=ATOM_EXPR || !args[2]->expr.len)
            return atom_error(a,atom_symbol(a,name),atom_string(a,"expected goal, subject and one or more stages"));
    } else if (argc!=(many?5u:query || replay?6u:3u) || !text(args[1]) || !options(a,args[argc-1],&reading,&work) ||
        (reading.definition_text && (!strcmp(op,"image") || !strcmp(op,"predicates"))) ||
        (many && (args[2]->kind!=ATOM_EXPR || !natural(args[3],&workers) || !workers || workers>UINT32_MAX)) ||
        ((query || replay) && (!text(args[2]) || !text(args[3]))) ||
        (query && !natural(args[4],&rounds)) || (replay && !text(args[4])))
        return atom_error(a,atom_symbol(a,name),atom_string(a,"invalid request or reading options"));
    char *data=NULL, *errors=NULL;
    size_t bytes=0, len=0;
    FILE *out=emit?open_memstream(&data,&bytes):NULL;
    FILE *err=open_memstream(&errors,&len);
    bool ok=err && (!emit || out);
    CettaOslf *t=ok && !staged?installation(args[0],text(args[1]),reading,err):NULL;
    CettaOslfVerdict result=CETTA_OSLF_ERROR;
    Atom *answer=NULL;
    if (ok && staged) {
        answer=refine(a,text(args[0]),text(args[1]),args[2],err);
        ok=answer!=NULL;
    } else if (!t) ok=false;
    else if (many) {
        answer=decide_many(a,t,args[2],(uint32_t)workers,work,err);
        ok=answer!=NULL;
    } else if (replay) {
        result=cetta_oslf_replay(t,text(args[2]),text(args[3]),text(args[4]),args[4]->ground.slen,work,NULL,err);
        ok=result!=CETTA_OSLF_ERROR;
    } else if (query) {
        result=cetta_oslf_decide(t,text(args[2]),text(args[3]),&rounds,1,work,NULL,out,err);
        ok=result!=CETTA_OSLF_ERROR;
    } else if (!strcmp(op,"image")) ok=cetta_oslf_image(t,out);
    else if (!strcmp(op,"predicates")) ok=cetta_oslf_predicates(t,out);
    else ok=cetta_oslf_program(t,NULL,work,out,err);
    if (ok && (decide || replay)) {
        Atom *basis=assumptions(a,t);
        if (!basis && cetta_oslf_assumptions(t,NULL)) {
            fputs("cannot allocate equational context",err);
            ok=false;
        } else answer=decision(a,basis,result);
    }
    cetta_oslf_close(t);
    if (out && fclose(out)) ok=false;
    if (err && fclose(err)) ok=false;
    if (!ok) {
        while (len && errors[len-1]=='\n') --len;
        answer=atom_error(a,atom_symbol(a,name),len?atom_string_n(a,errors,len):
                          atom_string(a,"expected module text or a list of named texts"));
    } else if (emit) answer=atom_string_n(a,data,bytes);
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
    if (strcmp(op,"decide") && strcmp(op,"decide_many") && strcmp(op,"evidence") && strcmp(op,"refine") &&
        strcmp(op,"replay") && strcmp(op,"image") && strcmp(op,"program") && strcmp(op,"predicates"))
        return false;
    *out=cetta_call_completed_value(request(a,op,args,argc));
    return true;
}
