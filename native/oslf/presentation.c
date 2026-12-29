/* OSLF interprets the same presentations as other GSLT clients. */
#define _POSIX_C_SOURCE 200809L
#include "internal.h"
#include "evidence.h"
#include "language.h"
#include <stdlib.h>

#define child(t,i) ((t)->children[(i)])

static GsltReader reader_for(Oslf *o) {
    return (GsltReader){.arena=&o->arena,.grammar=&o->grammar,.error=&o->error};
}

/* The generated predicate language is itself a .module. Use the same
 * declaration reader for its argument sorts and binder telescopes. */
bool oslf_read_predicate_module(Oslf *o, Theory *predicates) {
    char *data=NULL;
    size_t bytes=0;
    FILE *buffer=open_memstream(&data,&bytes);
    if (!buffer) return ce_error(&o->error,0,"cannot open predicate module");
    oslf_print_vocabulary(o,buffer);
    bool ok=!fclose(buffer);
    CeText text=ok ? ce_text(&o->arena,(unsigned char *)data,bytes) : (CeText){0};
    free(data);
    if (!ok) return ce_error(&o->error,0,"cannot write predicate module");
    GsltReader reader=reader_for(o);
    CettaGsltSource source={"Predicates.module",(const char *)text.data,text.len};
    return cetta_gslt_read(&reader,predicates,(GsltInput){.sources=&source,.count=1,.signature_only=true});
}

CettaGslt *oslf_read_language(const char *file, CettaGsltReading reading, FILE *err) {
    const char *sep=strrchr(file,'#');
    if (!sep) return cetta_gslt_open(file,NULL,reading,err);
    char *path=strndup(file,(size_t)(sep-file));
    if (!path) { fputs("oslf: cannot allocate module path\n",err); return NULL; }
    CettaGslt *result=cetta_gslt_open(path,sep+1,reading,err);
    free(path);
    return result;
}

bool oslf_attach(Oslf *o, const CettaGslt *language) {
    o->grammar=language->grammar;
    o->guest=language->theory;
    o->allocate=language->reading.allocate;
    o->reflect=language->reading.reflect;
    GsltReader reader=reader_for(o);
    CettaGsltSource logic={"Logic.module",(const char *)logic_module,sizeof(logic_module)-1};
    return cetta_gslt_read(&reader,&o->logic,(GsltInput){.sources=&logic,.count=1}) && oslf_tables(o);
}

void oslf_json(FILE *out, const char *text) {
    fputc('"',out);
    for (const unsigned char *p=(const unsigned char *)text; *p; ++p) {
        if (*p=='"' || *p=='\\') fputc('\\',out);
        if (*p<32) fprintf(out,"\\u%04x",*p);
        else fputc(*p,out);
    }
    fputc('"',out);
}

static void allocation_image(Oslf *o, FILE *out) {
    Theory *t=&o->guest;
    Allocation *a=&t->allocation;
    fputs(",\"allocation\":{\"relation\":",out); oslf_json(out,o->allocate);
    fputs(",\"supply\":",out); oslf_json(out,a->reserve->sort);
    fputs(",\"atom\":",out); oslf_json(out,a->reserve->args[1-a->prior_slot].sort);
    fputs(",\"configuration\":",out); oslf_json(out,a->run->name);
    fputs(",\"reserve\":",out); oslf_json(out,a->reserve->name);
    fprintf(out,",\"supply_slot\":%zu,\"prior_slot\":%zu,\"sites\":[",a->world_slot,a->prior_slot);
    bool first=true, root=false, among=false, multiple=false;
    Constructor *one=NULL;
    for (size_t i=0;i<t->nrules;++i) {
        Rule *r=t->rules+i;
        if (!r->issues) continue;
        if (!first) fputc(',',out);
        first=false;
        root|=!r->takes_rest;
        among|=r->takes_rest && r->keeps_rest;
        fputs("{\"rule\":",out); oslf_json(out,r->name);
        if (r->takes_rest) fprintf(out,",\"retains_remainders\":%s",r->keeps_rest?"true":"false");
        fputs(",\"opens\":[",out);
        for (size_t j=0;j<r->nopens;++j) {
            if (j) fputc(',',out);
            if (one && one!=r->opens[j]) multiple=true;
            one=r->opens[j];
            oslf_json(out,one->name);
        }
        fputs("]}",out);
    }
    fputs("]",out);
    if (one && !multiple) { fputs(",\"binder\":",out); oslf_json(out,one->name); }
    fprintf(out,",\"root\":%s,\"parallel\":%s,\"choice\":\"private-ordinal\"}",
            root?"true":"false",among?"true":"false");
}

static void judgment_image(Oslf *o, Theory *t, FILE *out) {
    if (!t->njudgments) return;
    fputs(",\"judgments\":[",out);
    for (size_t i=0;i<t->njudgments;++i) {
        const Judgment *j=t->judgments+i;
        if (i) fputc(',',out);
        fputs("{\"name\":",out); oslf_json(out,j->name);
        if (j->formation) { fputs(",\"formation\":",out); oslf_json(out,j->formation); }
        if (j->observation) { fputs(",\"observation\":",out); oslf_json(out,j->observation); }
        fprintf(out,",\"inputs\":%zu,\"local_hypotheses\":%s,\"ports\":[",j->inputs,j->assumed?"true":"false");
        for (size_t k=0;k<j->arity;++k) {
            if (k) fputc(',',out);
            oslf_json(out,slot_type(&o->arena,j->ports[k],0,NULL));
        }
        fputs("]}",out);
    }
    fputs("],\"inferences\":[",out);
    for (size_t i=0;i<t->ninferences;++i) {
        const Inference *r=t->inferences+i;
        if (i) fputc(',',out);
        fputs("{\"name\":",out); oslf_json(out,r->name);
        fputs(",\"conclusion\":",out); oslf_json(out,r->conclusion->name);
        fprintf(out,",\"premises\":%zu}",r->premises);
    }
    fputs("]",out);
}

/* A position and the original redex uniquely specify both the one-hole
 * context and its pattern. Paths never identify two equal occurrences. */
static void holes(Oslf *o, CeTree *p, const char *sort, const char *path, bool *first, FILE *out) {
    GsltReader reader=reader_for(o);
    GsltOperands ops;
    if (!cetta_gslt_operands(&reader,&o->guest,p,sort,&ops)) return;
    Constructor *c=ops.head;
    CeTree *args=ops.arguments;
    if (!ops.collection && c->kind) {
        holes(o,child(child(args,0),0),c->sort,path,first,out);
        return;
    }
    for (size_t i=0;i<args->len;++i) {
        const char *sub=ce_format(&o->arena,"%s%s%zu",path,*path?",":"",i);
        if (!*first) fputc(',',out);
        *first=false;
        fprintf(out,"{\"path\":[%s],\"sort\":",sub);
        Slot slot=c->args[ops.collection?0:i];
        const char *parameter=c->wrapped?c->wrapped->sort:slot.sort;
        oslf_json(out,ops.collection?c->sort:parameter);
        if (ops.collection) {
            fputs(",\"element\":",out);
            oslf_json(out,c->element);
        }
        if (slot.levels) {
            fputs(",\"binder\":",out);
            oslf_json(out,slot.domains[0]);
        }
        if (slot.binder) { fputs(",\"binder_name\":",out); oslf_json(out,slot.binder); }
        fputc('}',out);
        holes(o,child(child(args,i),0),parameter,sub,first,out);
    }
}

void oslf_print_reading(Oslf *o, FILE *out) {
    Theory *t=&o->guest;
    if (o->via) { fputs(",\"relation_step\":",out); oslf_json(out,o->via); }
    if (o->tables) fputs(",\"tables\":true",out);
    if (o->allocate) allocation_image(o,out);
    if (o->reflect) {
        fputs(",\"reflection\":{\"rule\":",out); oslf_json(out,o->reflect);
        fputs(",\"quote\":",out); oslf_json(out,t->quotation->name);
        fputs(",\"drop\":",out); oslf_json(out,t->drop->name);
        fputs(",\"received\":",out); oslf_json(out,t->received);
        fputs(",\"quote_scope\":\"closed\"}",out);
    }
}

void oslf_print_image(Oslf *o, FILE *out) {
    Theory *t=&o->guest;
    fputs("{\"format\":\"oslf-native-types/1\",\"theory\":",out);
    oslf_json(out,t->name);
    oslf_print_reading(o,out);
    judgment_image(o,t,out);
    if (t->nexports) {
        fputs(",\"exports\":[",out);
        for (size_t i=0;i<t->nexports;++i) {
            if (i) fputc(',',out);
            oslf_json(out,t->exports[i]);
        }
        fputc(']',out);
    }
    if (t->instances) {
        fputs(",\"arguments\":[",out);
        for (Instance *i=t->instances;i;i=i->next) {
            if (i!=t->instances) fputc(',',out);
            fputs("{\"theory\":",out); oslf_json(out,i->theory);
            fputs(",\"parameter\":",out); oslf_json(out,i->parameter);
            fputs(",\"required\":",out); oslf_json(out,i->required);
            if (i->argument) { fputs(",\"argument\":",out); oslf_json(out,i->argument); }
            fputs(",\"admitted_by\":",out); oslf_json(out,i->inherited?"origin":"inclusion");
            fputc('}',out);
        }
        fputc(']',out);
    }
    if (t->string_sort) { fputs(",\"string_sort\":",out); oslf_json(out,t->string_sort); }
    if (t->integer_sort) { fputs(",\"integer_sort\":",out); oslf_json(out,t->integer_sort); }
    fputs(",\"relations\":[",out);
    for (External *r=t->relations;r;r=r->next) {
        if (r!=t->relations) fputc(',',out);
        fputs("{\"name\":",out); oslf_json(out,r->name);
        fputs(",\"sorts\":[",out);
        for (size_t j=0;j<r->arity;++j) {
            if (j) fputc(',',out);
            oslf_json(out,r->sorts[j]);
        }
        fputs("]",out);
        if (r->via) { fputs(",\"via\":",out); oslf_json(out,r->via->name); }
        if (r->negative) { fputs(",\"complement_of\":",out); oslf_json(out,r->negative->name); }
        if (r->supplied && !r->negative) {
            fputs(",\"rows\":[",out);
            for (Tuple *row=r->first;row;row=row->next) {
                if (row!=r->first) fputc(',',out);
                oslf_json(out,row->values+!!row->values[0]);
            }
            fputc(']',out);
        }
        fputc('}',out);
    }
    fputc(']',out);
    if (t->collections) {
        fputs(",\"spatial\":[",out);
        bool first=true;
        for (size_t j=0;j<t->nterms;++j) {
            Constructor *c=&t->terms[j], *op=c->wrapped?c->wrapped:c;
            if (!op->kind) continue;
            if (!first) fputc(',',out);
            first=false;
            fputs("{\"operator\":",out); oslf_json(out,c->name);
            fputs(",\"element\":",out); oslf_json(out,op->element);
            fputs(",\"carrier\":",out); oslf_json(out,op->sort);
            fprintf(out,",\"collection\":\"%s\",\"multiplicity\":%s,\"ordered\":%s,\"flatten\":%s",
                    collection_word(op->kind),op->kind==SET?"false":"true",
                    op->kind==VECTOR?"true":"false",op->unit?"true":"false");
            if (op->unit) { fputs(",\"unit\":",out); oslf_json(out,op->unit); }
            fputc('}',out);
        }
        fputc(']',out);
    }
    if (t->laws) {
        fputs(",\"structural\":{",out);
        fprintf(out,"\"step_shape_admitted\":%s",t->structural_steps?"true":"false");
        if (t->structural_steps && has_laws(t,EXTRUDE) && !t->bag->each)
            fputs(",\"parallel_closure\":\"retained-remainder\"",out);
        if (t->restriction) {
            fputs(",\"restriction\":",out); oslf_json(out,t->restriction->name);
            fprintf(out,",\"extrusion\":%s,\"exchange\":%s,\"vacuity\":%s",
                    has_laws(t,EXTRUDE)?"true":"false",has_laws(t,EXCHANGE)?"true":"false",
                    has_laws(t,RESTRICT_ZERO|EXTRUDE)?"true":"false");
        }
        if (t->replicate) {
            fputs(",\"replicate\":",out); oslf_json(out,t->replicate->name);
            if (t->structural_steps && has_laws(t,REPEAT_LAWS))
                fprintf(out,",\"guarded_copy_bound\":%zu",t->demand);
        }
        if (t->bodies.call) {
            fputs(",\"definition_relation\":",out);
            oslf_json(out,t->bodies.relation);
        }
        fputc('}',out);
    }
    if (t->carriers) {
        fputs(",\"structural_sorts\":[",out);
        for (const Constructor *c=t->carriers;c;c=c->next_carrier) {
            if (c!=t->carriers) fputc(',',out);
            fputs("{\"carrier\":",out); oslf_json(out,c->sort);
            fputs(",\"alias\":",out); oslf_json(out,c->alias);
            fputs(",\"element\":",out); oslf_json(out,c->element);
            fputs(",\"collection\":",out); oslf_json(out,collection_word(c->kind));
            fputc('}',out);
        }
        fputc(']',out);
    }
    fputs(",\"sorts\":[",out);
    for (size_t i=0;i<t->nsorts;++i) {
        if (i) fputc(',',out);
        oslf_json(out,t->sorts[i]);
    }
    fputs("],\"constructors\":[",out);
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=&t->terms[i];
        if (i) fputc(',',out);
        fputs("\n  {\"head\":",out); oslf_json(out,c->name);
        fputs(",\"result\":",out); oslf_json(out,c->sort);
        if (!same(c->name,c->representative)) {
            fputs(",\"representative\":",out);
            oslf_json(out,c->representative);
        }
        if (c->covered) fputs(",\"unconditional_coverage\":true",out);
        if (c->unit) { fputs(",\"unit\":",out); oslf_json(out,c->unit); }
        if (c->cancel) { fputs(",\"retracts\":",out); oslf_json(out,c->cancel); }
        if (c->transparent) fputs(",\"identity\":true",out);
        fputs(",\"arguments\":[",out);
        for (size_t j=0;j<c->arity;++j) {
            if (j) fputc(',',out);
            fputs("{\"name\":",out); oslf_json(out,c->args[j].name);
            fputs(",\"sort\":",out); oslf_json(out,c->wrapped?c->wrapped->sort:c->args[j].sort);
            if (c->args[j].levels) {
                fputs(",\"binds\":",out); oslf_json(out,c->args[j].domains[0]);
                if (c->args[j].levels>1) {
                    fputs(",\"domains\":[",out);
                    for (size_t d=0;d<c->args[j].levels;++d) {
                        if (d) fputc(',',out);
                        oslf_json(out,c->args[j].domains[d]);
                    }
                    fputc(']',out);
                }
            }
            if (c->args[j].binder) { fputs(",\"binder_name\":",out); oslf_json(out,c->args[j].binder); }
            if (c->args[j].levels>1 && c->args[j].names) {
                fputs(",\"binder_names\":[",out);
                for (size_t d=0;d<c->args[j].levels;++d) {
                    if (d) fputc(',',out);
                    if (c->args[j].names[d]) oslf_json(out,c->args[j].names[d]);
                    else fputs("null",out);
                }
                fputc(']',out);
            }
            if (c->element) fprintf(out,",\"collection\":\"%s\"",collection_word(c->kind));
            fprintf(out,",\"reactive\":%s}",(c->reactive[j]||c->each)?"true":"false");
        }
        fputs("]}",out);
    }
    fputs("],\"rules\":[",out);
    for (size_t i=0;i<t->nrules;++i) {
        Rule *r=&t->rules[i];
        if (i) fputc(',',out);
        fputs("\n  {\"name\":",out); oslf_json(out,r->name);
        fputs(",\"kind\":",out); oslf_json(out,r->context?"congruence":r->equation?"equation":"transition");
        if (r->from) { fputs(",\"source\":",out); oslf_json(out,r->from); }
        if (r->nforms) {
            fputs(",\"targets\":[",out);
            for (size_t j=0;j<r->nforms;++j) {
                const RuleSorts *form=r->forms+j;
                if (j) fputc(',',out);
                fputs("{\"sort\":",out); oslf_json(out,form->to);
                if (!r->from) { fputs(",\"source\":",out); oslf_json(out,form->from); }
                fputs(",\"label\":",out); oslf_json(out,form->label);
                fputc('}',out);
            }
            fputc(']',out);
        } else { fputs(",\"target\":",out); oslf_json(out,r->to); }
        if (!r->equation) fprintf(out,",\"step_premise\":%s",r->step_premise?"true":"false");
        if (r->law) { fputs(",\"structural_law\":",out); oslf_json(out,r->law); }
        char *data=NULL;
        size_t bytes=0;
        FILE *row=open_memstream(&data,&bytes);
        if (row) {
            ce_tree_encode(&o->grammar,r->declaration,row);
            if (!fclose(row)) { fputs(",\"declaration\":",out); oslf_json(out,data); }
            free(data);
        }
        if (!r->projected) { fputs(",\"transform\":",out); oslf_json(out,r->text); }
        if (r->inverse) { fputs(",\"inverse\":",out); oslf_json(out,r->inverse); }
        fputs(",\"holes\":[",out);
        bool first=true;
        if (!r->context && !r->equation) holes(o,r->source,r->from,"",&first,out);
        fputs("]}",out);
    }
    fputs("],\"formers\":[\"reach\",\"built\",\"everyBuilt\"",out);
    for (size_t i=0;i<o->logic.nterms;++i) {
        fputc(',',out); oslf_json(out,o->logic.terms[i].name);
    }
    fprintf(out,"],\"coverage\":{\"exact_inverse\":%s,\"equations\":%zu,"
                "\"adequacy_claimed\":false},\"transform\":", t->inverse_complete?"true":"false",t->nequations);
    oslf_json(out,t->program);
    fputs(",\"inverse_transform\":",out);
    oslf_json(out,t->reverse);
    oslf_transform_facts(t->program,out);
    fputs("}\n",out);
}
