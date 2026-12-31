/* Lower local evaluation to a conservative extension by ordinary
 * judgments and transitions. RunS(t) exposes one contraction, at the
 * root or in the first pending field. ResultS(t) records a return.
 * Guest requests in the premises still refer to the original sorts.
 * No interpreter or evaluation order is installed in the observer. */
typedef struct FocusSite {
    size_t field, count;
    bool *requires;
    CeTree *at;
    struct FocusSite *next;
} FocusSite;

typedef struct {
    Constructor *head;
    bool value, directed;
    bool *required;
    size_t *order, count;
    FocusSite *sites;
    const char **targets;
    size_t ntargets;
} EvaluationHead;

static const char *control_name(GsltReader *o, CeTree *node) {
    return name_of(o,child(node,0));
}

static bool control_target(GsltReader *o, CeTree *path, const char *name) {
    CeTree *parts=child(path,0);
    for (size_t i=0;i<parts->len;++i) {
        const char *part=control_name(o,child(parts,i));
        if (!part || strncmp(name,part,strlen(part))) return false;
        name+=strlen(part);
        if (i+1<parts->len) {
            if (*name!='.') return false;
            ++name;
        }
    }
    return !*name;
}

static CeTree *control_block(GsltReader *o, Theory *t, CeTree *root, const char *name) {
    CeTree *choice=NULL;
    bool questions=false;
    for (size_t i=0;i<t->strategies;++i) {
        CeTree *s=i?child(child(root,4),i-1):child(root,3);
        if (!same(control_name(o,child(s,1)),name) ||
            !control_target(o,child(s,3),t->name)) continue;
        if (tag(o,s,"NumberWords") || (tag(o,s,"ValuedWords") && ce_is(child(s,4)->spelling,"Given"))) {
            questions=true;
            continue;
        }
        if (choice) {
            ce_error(o->error,s->offset,"ambiguous Strategy %s for %s",name,t->name);
            return NULL;
        }
        choice=s;
    }
    if (!choice) ce_error(o->error,root->offset,questions?
        "Strategy %s for %s controls proof search, not evaluation":
        "no evaluation Strategy %s for %s in this module",name,t->name);
    return choice;
}

static EvaluationHead *control_head(GsltReader *o, Theory *t, EvaluationHead *heads, CeTree *token) {
    const char *name=control_name(o,token);
    Constructor *c=name?constructor(t,name):NULL;
    if (!c || c->structural) {
        ce_error(o->error,token->offset,"unknown Strategy constructor %s",name?name:"");
        return NULL;
    }
    return heads+(c-t->terms);
}

static bool control_field(GsltReader *o, Constructor *c, CeTree *at, size_t i) {
    Slot field=c->args[i];
    return (!field.levels && !field.collection && !c->element && !c->wrapped) ||
        ce_error(o->error,at->offset,"Strategy visits a binder or collection field of %s",c->name);
}

static bool control_values(GsltReader *o, Theory *t, EvaluationHead *heads, CeTree *values) {
    for (size_t i=0;i<values->len;++i) {
        CeTree *v=child(values,i);
        EvaluationHead *h=control_head(o,t,heads,child(v,0));
        if (!h) return false;
        Constructor *c=h->head;
        CeTree *fields=tag(o,v,"HeadValue")?child(v,1):NULL;
        if (h->value || c->arity!=(fields?fields->len:0))
            return ce_error(o->error,v->offset,"repeated value or wrong value arity for %s",c->name);
        h->value=true;
        h->required=ce_alloc(o->arena,c->arity*sizeof(bool));
        for (size_t j=0;j<c->arity;++j) if (tag(o,child(fields,j),"LocalRequired")) {
            if (!control_field(o,c,child(fields,j),j)) return false;
            h->required[j]=true;
        }
    }
    return true;
}

static bool visit_field(GsltReader *o, EvaluationHead *h, CeTree *at, size_t i) {
    if (!control_field(o,h->head,at,i)) return false;
    for (size_t k=0;k<h->count;++k) if (h->order[k]==i)
        return ce_error(o->error,at->offset,"Strategy repeats field %s in %s",
                        h->head->args[i].name,h->head->name);
    h->order[h->count++]=i;
    return true;
}

static bool visit_sequence(GsltReader *o, EvaluationHead *h, CeTree *row) {
    Constructor *c=h->head;
    CeTree *items=child(row,2);
    if (h->directed) return ce_error(o->error,row->offset,"two evaluation orders for %s",c->name);
    h->directed=true;
    for (size_t j=0;j<items->len;++j) {
        CeTree *field=child(items,j);
        const char *key=control_name(o,child(field,0));
        size_t k=0;
        while (k<c->arity && !same(key,c->args[k].name)) ++k;
        if (k==c->arity)
            return ce_error(o->error,field->offset,"unknown evaluation field %s of %s",key?key:"",c->name);
        if (!visit_field(o,h,field,k)) return false;
    }
    return true;
}

static bool visit_context(GsltReader *o, EvaluationHead *h, CeTree *row) {
    Constructor *c=h->head;
    CeTree *items=child(row,1);
    if (items->len!=c->arity) return ce_error(o->error,row->offset,"wrong context arity for %s",c->name);
    FocusSite *site=ce_alloc(o->arena,sizeof(*site));
    *site=(FocusSite){.at=row,.field=SIZE_MAX,.requires=ce_alloc(o->arena,c->arity*sizeof(bool)),.next=h->sites};
    for (size_t i=0;i<items->len;++i) {
        CeTree *mark=child(items,i);
        if (tag(o,mark,"AnyField")) continue;
        if (!control_field(o,c,mark,i)) return false;
        if (tag(o,mark,"LocalGuard")) {
            site->requires[i]=true;
            ++site->count;
        } else if (site->field==SIZE_MAX) site->field=i;
        else return ce_error(o->error,mark->offset,"two holes in a context for %s",c->name);
    }
    if (site->field==SIZE_MAX) return ce_error(o->error,row->offset,"no context hole for %s",c->name);
    for (FocusSite *p=h->sites;p;p=p->next) if (!p->requires[site->field] && !site->requires[p->field])
        return ce_error(o->error,row->offset,"overlapping Focus choices for %s",c->name);
    h->sites=site;
    h->directed=true;
    return true;
}

/* The guards of one sequential context are exactly the earlier
 * positions. Check both exclusiveness and coverage. Declaration order
 * is irrelevant for Focus, but significant for Eval. */
static bool order_contexts(GsltReader *o, EvaluationHead *h) {
    while (h->sites) {
        FocusSite **at=&h->sites;
        while (*at) {
            FocusSite *p=*at;
            size_t i=0;
            if (p->count==h->count) {
                while (i<h->count && p->requires[h->order[i]]) ++i;
                if (i==h->count) break;
            }
            at=&p->next;
        }
        if (!*at) return ce_error(o->error,h->sites->at->offset,"uncovered Focus choice for %s",h->head->name);
        FocusSite *p=*at;
        *at=p->next;
        if (!visit_field(o,h,p->at,p->field)) return false;
    }
    return true;
}

static bool local_order(GsltReader *o, Theory *t, CeTree *s, EvaluationHead *heads) {
    if (!control_values(o,t,heads,child(s,5))) return false;
    CeTree *rows=child(s,7);
    for (size_t i=0;i<rows->len;++i) {
        CeTree *row=child(rows,i);
        bool seq=tag(o,row,"LocalSeq");
        EvaluationHead *h=control_head(o,t,heads,child(row,seq?1:0));
        if (!h || !(seq?visit_sequence(o,h,row):visit_context(o,h,row))) return false;
    }
    for (size_t i=0;i<t->nterms;++i) {
        EvaluationHead *h=heads+i;
        if (!order_contexts(o,h)) return false;
        if (!h->value) continue;
        size_t required=0;
        for (size_t k=0;k<h->head->arity;++k) required+=h->required[k];
        /* Missing orders inherit the required fields in signature
         * order. A written order, even an empty one, is checked as is. */
        if (!h->directed)
            for (size_t k=0;k<h->head->arity;++k) if (h->required[k]) h->order[h->count++]=k;
        if ((h->directed && !required) || required!=h->count)
            return ce_error(o->error,s->offset,"evaluation must visit exactly the value fields of %s",h->head->name);
        for (size_t k=0;k<h->count;++k) if (!h->required[h->order[k]])
            return ce_error(o->error,s->offset,"evaluation visits an unneeded field of %s",h->head->name);
    }
    return true;
}

/* The private vocabulary is disjoint from the guest. Keep the usual
 * short spelling when available and publish every actual port name. */
static bool controller_uses(const char *name, const char *prefix) {
    if (!name) return false;
    if (*prefix) return !strncmp(name,prefix,strlen(prefix));
    static const char *const stems[]={"Run","Result","Control","Ready","Visit","Return","Act","Accept"};
    for (size_t i=0;i<sizeof(stems)/sizeof(*stems);++i)
        if (!strncmp(name,stems[i],strlen(stems[i]))) return true;
    return false;
}

static bool control_collision(const Theory *t, const char *prefix) {
    for (size_t i=0;i<t->nsorts;++i) if (controller_uses(t->sorts[i],prefix)) return true;
    for (size_t i=0;i<t->nterms;++i) if (controller_uses(t->terms[i].name,prefix)) return true;
    for (size_t i=0;i<t->nrules;++i) if (controller_uses(t->rules[i].name,prefix)) return true;
    for (size_t i=0;i<t->njudgments;++i) if (controller_uses(t->judgments[i].name,prefix)) return true;
    for (size_t i=0;i<t->ninferences;++i) if (controller_uses(t->inferences[i].name,prefix)) return true;
    for (External *r=t->relations;r;r=r->next) if (controller_uses(r->name,prefix)) return true;
    return false;
}

static LocalControl *control_vocabulary(GsltReader *o, Theory *base) {
    CeArena *a=o->arena;
    LocalControl *control=ce_alloc(a,sizeof(*control));
    const char *prefix="";
    for (size_t i=1;control_collision(base,prefix);++i) prefix=ce_format(a,"Eval%zu_",i);
    *control=(LocalControl){.name=o->strategy,.state=ce_format(a,"%sControlState",prefix),
                           .prefix=prefix,.count=base->nsorts,
                           .ports=ce_alloc(a,base->nsorts*sizeof(ControlPort))};
    for (size_t i=0;i<base->nsorts;++i) {
        const char *s=base->sorts[i];
        control->ports[i]=(ControlPort){s,ce_format(a,"%sRun%s",prefix,s),
            ce_format(a,"%sResult%s",prefix,s),ce_format(a,"%sReady%s",prefix,s)};
    }
    return control;
}

static const ControlPort *control_port(const LocalControl *ctl, const char *sort) {
    for (size_t i=0;i<ctl->count;++i) if (same(ctl->ports[i].sort,sort)) return ctl->ports+i;
    return NULL;
}

/* Only a visible root can contract. If a value head also has a raw
 * step, returning the value has priority. Root alternatives are
 * indexed by their target sorts, never by one preferred rule name. */
static bool control_actions(GsltReader *o, Theory *t, EvaluationHead *heads, CeTree *s) {
    for (size_t i=0;i<t->nrules;++i) {
        Rule *r=t->rules+i;
        if (r->equation) continue;
        Constructor *c=r->context?r->owner:r->input?r->input->head:NULL;
        if (!c || c->structural || !r->from || !r->to || r->nforms || !known_sort(t,r->to) ||
            !same(c->sort,r->from))
            return ce_error(o->error,s->offset,"a local Strategy needs a constructor and fixed endpoints for %s",r->name);
        c=constructor(t,c->representative);
        if (!c) return false;
        EvaluationHead *h=heads+(c-t->terms);
        if (h->value && tag(o,s,"LocalStrategy")) continue;
        size_t k=0;
        while (k<h->ntargets && !same(h->targets[k],r->to)) ++k;
        if (k==h->ntargets) {
            const char **targets=ce_alloc(o->arena,(k+1)*sizeof(*targets));
            if (k) memcpy(targets,h->targets,k*sizeof(*targets));
            h->targets=targets;
            h->targets[h->ntargets++]=r->to;
        }
    }
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=t->terms+i;
        if (same(c->name,c->representative)) continue;
        Constructor *rep=constructor(t,c->representative);
        if (!rep || c->arity || rep->arity || heads[i].value!=heads[rep-t->terms].value)
            return ce_error(o->error,s->offset,"Strategy value test differs on equal constructors %s and %s",
                            c->name,c->representative);
        heads[i].targets=heads[rep-t->terms].targets;
        heads[i].ntargets=heads[rep-t->terms].ntargets;
    }
    return true;
}

static const char *control_domain(CeArena *a, const Theory *t, const char *sort) {
    const Constructor *c=sort_carrier(t,sort);
    if (!c) return sort;
    return ce_format(a,"%s(%s)",collection_type(c->kind),control_domain(a,t,c->element));
}

static bool control_parameters(GsltReader *o, Theory *t, CeTree *at, Constructor *c,
                               const char **bindings, const char ***fields) {
    CeArena *a=o->arena;
    *bindings="";
    *fields=ce_alloc(a,c->arity*sizeof(**fields));
    for (size_t i=0;i<c->arity;++i) {
        Slot p=c->args[i];
        if (p.variadic) return ce_error(o->error,at->offset,"Strategy needs an arity for the block of %s",c->name);
        const char *type=control_domain(a,t,p.sort);
        if (c->kind) type=ce_format(a,"%s(%s)",collection_type(c->kind),type);
        if (c->wrapped) type=control_domain(a,t,c->wrapped->sort);
        const char *x=ce_format(a,"field%zu",i);
        if (p.levels) {
            const char *scope="", *arguments="";
            for (size_t j=0;j<p.levels;++j) {
                scope=ce_format(a,"%s^b%zu.",scope,j);
                arguments=ce_format(a,"%s%sb%zu",arguments,j?",":"",j);
            }
            for (size_t j=p.levels;j--;)
                type=ce_format(a,"%s -> %s",control_domain(a,t,p.domains[j]),type);
            x=ce_format(a,"%s?%s[%s]",scope,x,arguments);
        }
        *bindings=ce_format(a,"%s%sfield%zu:%s",*bindings,i?", ":"",i,type);
        (*fields)[i]=x;
    }
    return true;
}

static const char *control_pattern(CeArena *a, Constructor *c, const char **fields, size_t update) {
    const char *s=ce_format(a,"%s(",gslt_quoted_label(a,c->name));
    for (size_t i=0;i<c->arity;++i)
        s=ce_format(a,"%s%s%s",s,i?",":"",i==update?"nextValue":fields[i]);
    return ce_format(a,"%s)",s);
}

static bool control_rows(GsltReader *o, Theory *base, LocalControl *ctl, EvaluationHead *h,
                         CeTree *at, size_t number, FILE *inferences, FILE *steps) {
    Constructor *c=h->head;
    if (!same(c->name,c->representative)) return true;
    if (!h->value && !h->count && !h->ntargets) return true;
    CeArena *a=o->arena;
    const ControlPort *port=control_port(ctl,c->sort);
    const char *params, **fields;
    if (!port || !control_parameters(o,base,at,c,&params,&fields)) return false;
    const char *term=control_pattern(a,c,fields,SIZE_MAX), *checks="";
    for (size_t j=0;j<h->count;++j) {
        size_t pos=h->order[j];
        const ControlPort *arg=control_port(ctl,c->args[pos].sort);
        if (!arg) return ce_error(o->error,at->offset,"field needs a term sort at %s",c->name);
        /* A field returns to its parent only as a step of the same
         * sort. Its explicit final return never counts as a step here. */
        fprintf(steps," %sVisit%zu_%zu . %s, nextValue:%s | %s%s"
            "\"%s\"(%s) ~> \"%s\"(nextValue) |- \"%s\"(%s) ~> \"%s\"(%s);\n",
            ctl->prefix,number,pos,params,arg->sort,checks,j?", ":"",
            arg->run,fields[pos],arg->run,port->run,term,port->run,control_pattern(a,c,fields,pos));
        checks=ce_format(a,"%s%s%s(%s)",checks,j?", ":"",arg->ready,fields[pos]);
    }
    if (h->value)
        fprintf(inferences," %sAccept%zu . %s%s%s |- %s(%s);\n",ctl->prefix,number,
                params,*checks?" | ":"",checks,port->ready,term);
    for (size_t i=0;i<h->ntargets;++i) {
        const ControlPort *next=control_port(ctl,h->targets[i]);
        if (!next) return false;
        fprintf(steps," %sAct%zu_%zu . %s%snextValue:%s | %s%s%s ~> nextValue"
                " |- \"%s\"(%s) ~> \"%s\"(nextValue);\n",
                ctl->prefix,number,i,params,*params?", ":"",next->sort,checks,*checks?", ":"",
                term,port->run,term,next->run);
    }
    return true;
}

static ModuleValue *control_join(GsltReader *o, ModuleValue *body, CeTree *at,
                                 char *decls, size_t bytes);

static ModuleValue *control_extension(GsltReader *o, ModuleValue *body, CeTree *at,
                                      Theory *base, LocalControl *ctl, EvaluationHead *heads) {
    char *decls=NULL, *rules=NULL;
    size_t bytes=0, size=0;
    FILE *text=open_memstream(&decls,&bytes), *steps=open_memstream(&rules,&size);
    if (!text || !steps) {
        if (text) fclose(text);
        if (steps) fclose(steps);
        free(decls);
        free(rules);
        return NULL;
    }
    fprintf(text,"Module Controller { Theory Machine() { Types { %s; } Terms {\n",ctl->state);
    for (size_t i=0;i<ctl->count;++i) {
        const ControlPort *p=ctl->ports+i;
        fprintf(text," \"%s\" . object:%s |- : %s; \"%s\" . object:%s |- : %s;\n",
                p->run,p->sort,ctl->state,p->result,p->sort,ctl->state);
    }
    fputs("} Judgments {\n",text);
    for (size_t i=0;i<ctl->count;++i) {
        const ControlPort *p=ctl->ports+i;
        fprintf(text," %s(%s);\n",p->ready,p->sort);
        fprintf(steps," %sReturn%zu . value:%s | %s(value) |- \"%s\"(value) ~> \"%s\"(value);\n",
                ctl->prefix,i,p->sort,p->ready,p->run,p->result);
    }
    fputs("} Inferences {\n",text);
    bool ok=true;
    for (size_t i=0;ok && i<base->nterms;++i) ok=control_rows(o,base,ctl,heads+i,at,i,text,steps);
    if (ferror(steps)) ok=false;
    if (fclose(steps)) ok=false;
    if (ok) fprintf(text,"} Rewrites {\n%s} } theory Machine() }",rules);
    if (ferror(text)) ok=false;
    if (fclose(text)) ok=false;
    free(rules);
    if (!ok) { free(decls); return NULL; }
    return control_join(o,body,at,decls,bytes);
}

/* Parse only the new declarations and join them at their lexical
 * site. The original source trees, including every binder, premise,
 * label and import origin, stay in the shared presentation. */
static ModuleValue *control_join(GsltReader *o, ModuleValue *body, CeTree *at,
                                 char *decls, size_t bytes) {
    CeTree *tree=NULL;
    bool ok=parse(o,ce_text(o->arena,(unsigned char *)decls,bytes),&tree);
    free(decls);
    if (!ok) return NULL;
    CeTree *owner=child(child(tree,2),0);
    ModuleScope scope={.owner=owner,.instance=o->next_instance++};
    ModuleValue *part=block_value(o,child(owner,owner->len-1),scope);
    ModuleValue *all=part?join_values(o,at,body,part):NULL;
    if (!all) return NULL;
    for (size_t i=body->count;i<all->count;++i) {
        all->origins[i]->prefix=all->origins;
        all->origins[i]->before=i;
    }
    return all;
}

#include "strategy_words.inc"

/* A control sort must never become an extra instantiation of a guest
 * declaration, even when the guest has just one sort. */
static bool control_retains(GsltReader *o, Theory *base, Theory *t) {
    for (size_t i=0;i<base->nrules;++i) {
        Rule *r=base->rules+i;
        if (i>=t->nrules || !same(r->name,t->rules[i].name) ||
            (r->text!=t->rules[i].text && !same(r->text,t->rules[i].text)))
            return ce_error(o->error,r->declaration->offset,"Strategy changes the reading of %s",r->name);
    }
    for (size_t i=0;i<base->ninferences;++i) {
        Inference *r=base->inferences+i;
        size_t k=0;
        while (k<t->ninferences && !same(t->inferences[k].name,r->name)) ++k;
        if (k==t->ninferences || !same(t->inferences[k].text,r->text))
            return ce_error(o->error,r->origin?r->origin->offset:0,"Strategy changes the reading of %s",r->name);
    }
    return true;
}

static ModuleValue *controlled_theory(GsltReader *o, Theory *t, ModuleValue *body, CeTree *root, Theory *base) {
    CeTree *s=control_block(o,t,root,o->strategy);
    if (!s) return NULL;
    GsltReader read=*o;
    read.strategy=NULL;
    if (!read_body(&read,base,body,false)) return NULL;
    if (!base->nsorts || base->operations_only || base->indexed) {
        ce_error(o->error,s->offset,"a local Strategy needs instantiated term sorts");
        return NULL;
    }
    /* A projected equality of constants leaves no choice of fields.
     * The controller must also agree on values and instructions. */
    size_t aliases=0;
    for (size_t i=0;i<base->nrules;++i) aliases+=base->rules[i].constant_alias;
    if (aliases!=base->nassumptions) {
        ce_error(o->error,s->offset,"a Strategy over equations needs invariant value and field tests");
        return NULL;
    }
    t->control=control_vocabulary(o,base);
    t->control->original_blocks=body->count;
    if (!tag(o,s,"LocalStrategy")) return control_words(o,t,root,body,base,s);
    EvaluationHead *heads=ce_alloc(o->arena,base->nterms*sizeof(*heads));
    for (size_t i=0;i<base->nterms;++i) {
        heads[i].head=base->terms+i;
        heads[i].order=ce_alloc(o->arena,base->terms[i].arity*sizeof(size_t));
    }
    if (!local_order(o,base,s,heads) || !control_actions(o,base,heads,s)) return NULL;
    return control_extension(o,body,s,base,t->control,heads);
}
