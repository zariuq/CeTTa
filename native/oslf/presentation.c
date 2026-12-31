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
    if (!sep) return cetta_gslt_open_checked((GsltInput){.path=file},reading,oslf_check_arguments,err);
    char *path=strndup(file,(size_t)(sep-file));
    if (!path) { fputs("oslf: cannot allocate module path\n",err); return NULL; }
    CettaGslt *result=cetta_gslt_open_checked((GsltInput){.path=path,.theory=sep+1},reading,oslf_check_arguments,err);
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

static void declaration_image(Oslf *o, CeTree *source, FILE *out) {
    char *data=NULL;
    size_t bytes=0;
    FILE *row=open_memstream(&data,&bytes);
    if (!row) return;
    ce_tree_encode(&o->grammar,source,row);
    if (!fclose(row)) { fputs(",\"declaration\":",out); oslf_json(out,data); }
    free(data);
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
        if (j->telescope) { fputs(",\"telescope\":",out); oslf_json(out,j->telescope->text); }
        if (j->telescope && j->telescope->hidden)
            fprintf(out,",\"sort_parameters\":%zu",j->telescope->hidden);
        bool carried=false;
        if (t->handed && !j->telescope) for (size_t k=0;k<j->arity;++k) if (j->ports[k].name) {
            fputs(carried?",":",\"handed\":[",out);
            fprintf(out,"{\"position\":%zu,\"name\":",k);
            oslf_json(out,j->ports[k].name);
            fputc('}',out);
            carried=true;
        }
        if (carried) fputc(']',out);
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
        if (r->origin) {
            if (r->from_equation && r->conclusion->formation) {
                fputs(",\"formation\":",out); oslf_json(out,r->conclusion->formation);
            }
            declaration_image(o,r->origin,out);
            fputs(",\"transform\":",out); oslf_json(out,r->text);
        }
        fprintf(out,",\"premises\":%zu}",r->premises);
    }
    fputs("]",out);
}

/* A position and the original redex uniquely specify both the one-hole
 * context and its pattern. Paths never identify two equal occurrences. */
static void holes(Oslf *o, const Rule *rule, CeTree *p, const char *sort, const char *path, bool *first, FILE *out) {
    GsltReader reader=reader_for(o);
    GsltOperands ops;
    if (!cetta_gslt_operands(&reader,&o->guest,rule->block,p,sort,&ops) || !ops.arguments) return;
    Constructor *c=ops.head;
    size_t hidden=c->telescope?c->telescope->hidden:0;
    const char *const *prefix=gslt_sort_arguments(rule,p);
    const char **actual=NULL;
    if (prefix) {
        actual=ce_alloc(&o->arena,c->arity*sizeof(*actual));
        memcpy(actual,prefix,hidden*sizeof(*actual));
    }
    CeTree *args=ops.arguments;
    for (size_t i=0;i<args->len;++i) {
        const char *sub=ce_format(&o->arena,"%s%s%zu",path,*path?",":"",i+hidden);
        if (!*first) fputc(',',out);
        *first=false;
        fprintf(out,"{\"path\":[%s],\"sort\":",sub);
        Slot slot=c->args[ops.collection?0:i+hidden];
        if (actual) slot=gslt_instance_slot(&o->arena,&o->guest,slot,actual,NULL);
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
        holes(o,rule,child(child(args,i),0),parameter,sub,first,out);
    }
}

void oslf_print_reading(Oslf *o, FILE *out) {
    Theory *t=&o->guest;
    if (t->notation) { fputs(",\"notation\":",out); oslf_json(out,t->notation); }
    if (t->operations_only) {
        fputs(",\"interface\":{\"required_families\":[",out);
        for (RequiredFamily *p=t->required;p;p=p->next) {
            if (p!=t->required) fputc(',',out);
            fputs("{\"name\":",out); oslf_json(out,p->name);
            fputs(",\"domains\":[",out);
            for (size_t i=0;i<p->arity;++i) {
                if (i) fputc(',',out);
                oslf_json(out,p->domains[i]);
            }
            fputs("]}",out);
        }
        fputs("]}",out);
    }
    if (t->control) {
        LocalControl *control=t->control;
        fprintf(out,",\"strategies\":{\"declared\":%zu,\"selected\":",t->strategies);
        oslf_json(out,control->name);
        fputs(control->words?",\"execution\":\"instructions\"":",\"execution\":\"contexts\"",out);
        fputs(",\"state\":",out); oslf_json(out,control->state);
        fputs(",\"ports\":[",out);
        for (size_t i=0;i<control->count;++i) {
            ControlPort *p=control->ports+i;
            if (i) fputc(',',out);
            fputs("{\"sort\":",out); oslf_json(out,p->sort);
            fputs(",\"run\":",out); oslf_json(out,p->run);
            fputs(",\"result\":",out); oslf_json(out,p->result);
            fputs(",\"value\":",out); oslf_json(out,p->ready);
            fputc('}',out);
        }
        fputc(']',out);
        if (control->tables) {
            fputs(",\"root_conditions\":[",out);
            for (ControlTable *p=control->tables;p;p=p->next) {
                External *r=relation_named(t,p->relation);
                if (p!=control->tables) fputc(',',out);
                fputs("{\"relation\":",out); oslf_json(out,p->relation);
                fputs(",\"judgment\":",out); oslf_json(out,p->test);
                fprintf(out,",\"closed\":%s,\"rows\":%zu}",r->closed || r->negative?"true":"false",r->count);
            }
            fputc(']',out);
        }
        fputc('}',out);
    } else if (t->strategies)
        fprintf(out,",\"strategies\":{\"declared\":%zu,\"selected\":null}",t->strategies);
    if (t->all_objects) {
        fputs(",\"indexed_predicates\":{\"domain\":\"family\",\"all_objects\":",out);
        oslf_json(out,t->all_objects);
        fputc('}',out);
    }
    if (t->universe) {
        fputs(",\"sort_universe\":",out); oslf_json(out,t->universe);
        fputs(",\"sort_codes\":[",out);
        for (size_t i=0;i<t->nkinds;++i) {
            const SortEntry *k=t->kinds+i;
            if (i) fputc(',',out);
            fputs("{\"name\":",out); oslf_json(out,k->source);
            fputs(",\"code\":",out); oslf_json(out,k->code);
            fprintf(out,",\"arity\":%zu}",k->arity);
        }
        fputc(']',out);
    }
    if (t->explicit_equations) fputs(",\"conversion\":\"representatives\"",out);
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

void oslf_print_assumptions(const Oslf *o, FILE *out) {
    if (!o->guest.nassumptions) return;
    fputs(",\"assuming\":[",out);
    for (size_t i=0;i<o->guest.nassumptions;++i) {
        const CettaGsltLaw *a=o->guest.assumptions+i;
        if (i) fputc(',',out);
        fputs("{\"theory\":",out); oslf_json(out,a->theory);
        fputs(",\"law\":",out); oslf_json(out,a->law);
        fputc('}',out);
    }
    fputc(']',out);
}

void oslf_print_image(Oslf *o, FILE *out) {
    Theory *t=&o->guest;
    fputs("{\"format\":\"oslf-native-types/1\",\"theory\":",out);
    oslf_json(out,t->name);
    oslf_print_reading(o,out);
    oslf_print_assumptions(o,out);
    oslf_print_laws(o,out);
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
            fputs(",\"admitted_by\":",out);
            oslf_json(out,i->obligations?"checked-laws":i->inherited?"origin":"inclusion");
            if (i->obligations) {
                fputs(",\"checks\":[",out);
                for (Obligation *p=i->obligations;p;p=p->next) {
                    if (p!=i->obligations) fputc(',',out);
                    fputs("{\"law\":",out); oslf_json(out,p->law->name);
                    fputs(",\"query\":",out); oslf_json(out,p->goal);
                    fprintf(out,",\"argument\":%s,\"extension\":%s}",p->evidence,p->extended);
                }
                fputc(']',out);
            }
            fputc('}',out);
        }
        fputc(']',out);
    }
    if (literal_sort(t,"String",NULL)) { fputs(",\"string_sort\":",out); oslf_json(out,t->string_sort); }
    if (literal_sort(t,"Integer",NULL)) { fputs(",\"integer_sort\":",out); oslf_json(out,t->integer_sort); }
    if (literal_sort(t,"Bool",NULL)) { fputs(",\"boolean_sort\":",out); oslf_json(out,t->boolean_sort); }
    if (literal_sort(t,"Double",NULL)) { fputs(",\"decimal_sort\":",out); oslf_json(out,t->decimal_sort); }
    if (t->string_sort || t->integer_sort || t->boolean_sort || t->decimal_sort) {
        fputs(",\"literal_sorts\":[",out);
        bool first=true;
        for (size_t i=0;i<t->nsorts;++i) if (t->scalar[i]) {
            if (!first) fputc(',',out);
            first=false;
            fputs("{\"sort\":",out); oslf_json(out,t->sorts[i]);
            fputs(",\"kind\":",out); oslf_json(out,t->scalar[i]);
            fputc('}',out);
        }
        fputc(']',out);
    }
    if (t->tokens) {
        fputs(",\"tokens\":[",out);
        bool first=true;
        for (size_t i=0;i<t->nsorts;++i) {
            const GsltToken *p=token_at(t,t->sorts[i]);
            if (!p) continue;
            if (!first) fputc(',',out);
            first=false;
            fputs("{\"sort\":",out); oslf_json(out,p->sort);
            fprintf(out,",\"states\":%zu}",p->count);
        }
        fputc(']',out);
    }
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
            fprintf(out,",\"closed\":%s",r->closed?"true":"false");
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
                    op->kind==VECTOR?"true":"false",op->flatten?"true":"false");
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
        if (c->telescope) { fputs(",\"telescope\":",out); oslf_json(out,c->telescope->text); }
        if (c->telescope && c->telescope->hidden)
            fprintf(out,",\"sort_parameters\":%zu",c->telescope->hidden);
        if (c->policy) { fputs(",\"evaluation_policy\":",out); oslf_json(out,c->policy); }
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
                if (c->args[j].variadic) fputs(",\"variadic\":true",out);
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
            if (r->to) { fputs(",\"target\":",out); oslf_json(out,r->to); }
            fputs(",\"targets\":[",out);
            for (size_t j=0;j<r->nforms;++j) {
                const RuleSorts *form=r->forms+j;
                if (j) fputc(',',out);
                fputs("{\"sort\":",out); oslf_json(out,form->to);
                if (!r->from || !same(r->from,form->from)) { fputs(",\"source\":",out); oslf_json(out,form->from); }
                fputs(",\"label\":",out); oslf_json(out,form->label);
                fputc('}',out);
            }
            fputc(']',out);
        } else { fputs(",\"target\":",out); oslf_json(out,r->to); }
        if (!r->equation) fprintf(out,",\"step_premise\":%s",r->step_premise?"true":"false");
        if (r->law) { fputs(",\"structural_law\":",out); oslf_json(out,r->law); }
        declaration_image(o,r->declaration,out);
        if (!r->projected) { fputs(",\"transform\":",out); oslf_json(out,r->text); }
        if (r->inverse) { fputs(",\"inverse\":",out); oslf_json(out,r->inverse); }
        fputs(",\"holes\":[",out);
        bool first=true;
        if (!r->context && !r->equation) holes(o,r,r->source,r->from,"",&first,out);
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
    if (t->explicit_equations) fputs(",\"inverse_sources\":\"representatives\"",out);
    oslf_transform_facts(t->program,out);
    fputs("}\n",out);
}
