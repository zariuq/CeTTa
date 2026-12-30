/* A whole variable at the end of a premise does not prescribe a sort.
 * Its typed occurrences elsewhere may fix it. Otherwise list all sort
 * choices once per variable, sharing that choice at every endpoint. */
static const char *endpoint_sort(Term term) {
    return term.variable?term.variable->sort:term.sort;
}

static void write_sort(FILE *out, Theory *t, const char *sort) {
    const FunctionSort *function=function_sort(t,sort);
    if (function) { fputs(function->wire,out); return; }
    if (t->indexed && (*sort=='(' || *sort=='$' || *sort=='^')) { fputs(sort,out); return; }
    const Constructor *c=sort_carrier(t,sort);
    if (c) fputs(c->sort,out);
    else gslt_write_string(out,sort,strlen(sort));
}

static void write_endpoints(FILE *out, Theory *t, const char *from, const char *to) {
    bool pair=!same(from,to);
    if (pair) fputs("(sorts ",out);
    write_sort(out,t,from);
    if (pair) {
        fputc(' ',out);
        write_sort(out,t,to);
        fputc(')',out);
    }
}

static const char *alternative(Theory *t, const char *first, size_t index) {
    if (!index) return first;
    for (size_t i=0;i<t->nsorts;++i)
        if (!same(first,t->sorts[i]) && !--index) return t->sorts[i];
    return NULL;
}

static bool undecided(Var *v) {
    return v && v->pending_sort;
}

/* A step, path or relation can independently constrain either end.
 * A freshness test does not introduce a new sort for an endpoint. */
static bool related(Frame *f, Var *v) {
    for (size_t i=0;f->conditions && i<f->conditions->len;++i) {
        CeTree *p=child(f->conditions,i);
        while (tag(f->o,p,"PrForAll")) {
            if (ce_is(child(p,0)->spelling,v->name)) return true;
            if (ce_is(child(p,1)->spelling,v->name)) { p=NULL; break; }
            p=child(p,2);
        }
        if (p && !tag(f->o,p,"PrFresh") && uses_name(f->o,p,v->name)) return true;
    }
    return false;
}

/* Positions at fields and judgments have already fixed their variables.
 * A remaining lone variable follows the other endpoint. This prevents
 * adding an unrelated sort from changing a rule with one such end. */
static bool resolve_ends(Frame *f, Term *left, Term *right, bool *linked) {
    Var *x=left->variable, *y=right->variable;
    bool a=undecided(x), b=undecided(y);
    GsltReader *o=f->o;
    Rule *r=f->row;
    if (r->equation && a && b && x!=y)
        return ce_error(o->error,r->declaration->offset,
                        "an equation between distinct variables needs a sort in %s",r->name);
    *linked=x==y || r->equation || (a && !related(f,x)) || (b && !related(f,y));
    if (*linked && a!=b) {
        Var *v=a?x:y;
        v->sort=a?endpoint_sort(*right):endpoint_sort(*left);
        if (!known_sort(f->theory,v->sort))
            return ce_error(o->error,r->declaration->offset,"a free endpoint needs a base sort in %s",r->name);
        v->pending_sort=false;
    }
    left->sort=r->from=endpoint_sort(*left);
    right->sort=r->to=endpoint_sort(*right);
    if (r->equation && !same(left->sort,right->sort) && !undecided(x))
        return ce_error(o->error,r->declaration->offset,"an equation requires one sort in %s",r->name);
    if (r->equation && undecided(x))
        for (size_t i=0;i<f->theory->njudgments;++i)
            if (f->theory->judgments[i].formation) return false;
    return true;
}

/* The label describes endpoint pairs. Internal premise choices that
 * project to the same pair are still distinct Transform witnesses. */
static bool name_forms(Frame *f, Rule *r, Var *x, Var *y, bool linked) {
    bool a=undecided(x), b=undecided(y);
    Theory *t=f->theory;
    if (f->o->declared || t->nsorts==1 || (!a && !b)) return true;
    size_t rows=a?t->nsorts:1, cols=b && !linked?t->nsorts:1;
    if (!cols || rows>SIZE_MAX/cols/sizeof(*r->forms)) return false;
    r->nforms=rows*cols;
    r->forms=ce_alloc(f->o->arena,r->nforms*sizeof(*r->forms));
    for (size_t i=0;i<rows;++i) for (size_t j=0;j<cols;++j) {
        RuleSorts *form=r->forms+i*cols+j;
        form->from=a?t->sorts[i]:r->from;
        form->to=b?t->sorts[linked?i:j]:r->to;
    }
    if (a) r->from=NULL;
    if (b) r->to=NULL;
    return true;
}

static bool write_readings(Frame *f, Rule *r, Term left, Term right, bool linked,
                           Guard *guards, size_t count, const char *suffix) {
    GsltReader *o=f->o;
    Theory *t=f->theory;
    CeArena *arena=o->arena;
    TermPair *roots;
    size_t pairs;
    if (!structural_instances(f,r,left,right,&roots,&pairs)) return false;
    /* At a literal root the named alternatives share one structural
     * reading. Emit that reading once, in its original formation order.
     * Other choices, including premise occurrences, remain independent. */
    CarrierChoice *head=f->readings?f->readings->root_choice:NULL;
    if (pairs>1 && head) {
        bool named_first=same(roots[0].left.sort,left.sort) && same(roots[0].right.sort,right.sort);
        if (named_first && head->index+1<head->count) pairs=1;
        else if (!named_first && head->index) { roots+=pairs-1; pairs=1; }
    }
    size_t variants=1, capacity=2*(count+1);
    Var **variables=ce_alloc(arena,capacity*sizeof(*variables));
    const char **first=ce_alloc(arena,capacity*sizeof(*first));
    /* A producer may need to run before a consumer written earlier.
     * Enumerate the free names by the original schema, independently
     * of the evaluation order of the premises. */
    Guard **written=ce_alloc(arena,count*sizeof(*written));
    size_t at=0;
    for (size_t i=0;f->conditions && i<f->conditions->len;++i)
        for (size_t j=0;j<count;++j)
            if (guards[j].source==child(f->conditions,i)) written[at++]=guards+j;
    if (at!=count) return false;
    size_t nvars=0;
    bool dynamic_domain=false;
    for (size_t i=0;i<capacity;++i) {
        Guard *g=i>=2?written[(i-2)/2]:NULL;
        Var *v=g?(i%2?g->right:g->left).variable:i?right.variable:left.variable;
        if (!undecided(v) || (linked && v==right.variable && v!=left.variable)) continue;
        size_t k=0;
        while (k<nvars && variables[k]!=v) ++k;
        if (k<nvars) continue;
        if (!t->nsorts || variants>SIZE_MAX/t->nsorts)
            return ce_error(o->error,r->declaration->offset,"too many sort instances of %s",r->name);
        variants*=t->nsorts;
        variables[nvars]=v;
        /* Respect the declaration order, trying a known opposite
         * endpoint first when the other end alone remains open. */
        const char *preferred=t->sorts[0];
        if (v==right.variable && !undecided(left.variable)) preferred=left.sort;
        if (v==left.variable && !undecided(right.variable)) preferred=right.sort;
        first[nvars++]=known_sort(t,preferred)?preferred:t->sorts[0];
        dynamic_domain|=v->offered;
    }
    if (!name_forms(f,r,left.variable,right.variable,linked)) return false;
    if (linked && undecided(right.variable)) dynamic_domain|=right.variable->offered;
    TermChoices *positions=ce_alloc(arena,2*count*sizeof(*positions));
    size_t selections=1;
    for (size_t i=0;i<2*count;++i) {
        Guard *g=guards+i/2;
        if (!g->verb || same(g->verb,"fresh")) continue;
        positions[i]=step_choices(f,i%2?g->right:g->left);
        size_t choices=positions[i].count;
        if (!choices) continue;
        if (selections>SIZE_MAX/choices)
            return ce_error(o->error,g->source->offset,"too many collection instances of %s",r->name);
        selections*=choices;
    }
    if (pairs>SIZE_MAX/variants || selections>SIZE_MAX/(pairs*variants))
        return ce_error(o->error,r->declaration->offset,"too many formations of %s",r->name);
    char *data=NULL;
    size_t bytes=0;
    FILE *out=open_memstream(&data,&bytes);
    if (!out) return ce_error(o->error,r->declaration->offset,"cannot open rule output");
    bool group=f->readings && f->readings->first;
    if (group) f->readings->emitted=true;
    else fprintf(out,"(%s %s",r->equation?"equation":"rewrite",quote(arena,r->name));
    for (size_t i=0;i<pairs*variants*selections && !ferror(out);++i) {
        TermPair pair=roots[i/selections/variants];
        size_t choice=(i/selections)%variants, selection=i%selections;
        for (size_t j=nvars;j--;) {
            variables[j]->sort=alternative(t,first[j],choice%t->nsorts);
            choice/=t->nsorts;
        }
        if (linked && undecided(right.variable)) right.variable->sort=left.variable->sort;
        for (size_t j=2*count;j--;) if (positions[j].count) {
            Term *port=j%2?&guards[j/2].right:&guards[j/2].left;
            *port=positions[j].values[selection%positions[j].count];
            selection/=positions[j].count;
        }
        if (dynamic_domain) suffix=residual_domains(f);
        fputs(" (at ",out);
        write_endpoints(out,t,endpoint_sort(pair.left),endpoint_sort(pair.right));
        fprintf(out," %s %s %s",pair.left.text,r->equation?"=":"~>",pair.right.text);
        if (count || *suffix) {
            fputs(" (when",out);
            for (size_t j=0;j<count;++j) {
                Guard *g=&guards[j];
                for (Offer *p=g->offers;p;p=p->next) {
                    Var *v=p->variable;
                    fprintf(out," (inhabited %s $%s)",variable_domain(f,v),v->token?v->token:v->name);
                }
                fprintf(out," %s",g->open);
                if (same(g->verb,"fresh")) {
                    fputs("(fresh ",out);
                    write_sort(out,t,endpoint_sort(g->left));
                    fprintf(out," %s %s)",g->text,g->left.text);
                } else if (g->verb) {
                    fprintf(out,"(%s ",g->verb);
                    write_endpoints(out,t,endpoint_sort(g->left),endpoint_sort(g->right));
                    fprintf(out," %s %s)",g->left.text,g->right.text);
                } else fputs(g->text,out);
                fputs(g->close,out);
            }
            fprintf(out,"%s)",suffix);
        }
        fputc(')',out);
    }
    if (!group) fputs(")\n",out);
    bool ok=!ferror(out);
    if (fclose(out)) ok=false;
    if (ok) r->text=(const char *)ce_text(arena,(unsigned char *)data,bytes).data;
    free(data);
    return ok || ce_error(o->error,r->declaration->offset,"cannot emit rule %s",r->name);
}

/* Each typed modality has an unambiguous source and result. Keep the
 * short target-only spelling when the source has a fixed sort. */
static bool used_label(Theory *t, const char *name) {
    for (size_t i=0;i<t->nrules;++i) {
        Rule *r=t->rules+i;
        if (same(name,r->name) || rule_form(r,name)) return true;
    }
    return false;
}

static void sorted_labels(GsltReader *o, Theory *t) {
    for (size_t i=0;i<t->nrules;++i) {
        Rule *r=t->rules+i;
        for (size_t j=0;j<r->nforms;++j) {
            RuleSorts *form=r->forms+j;
            if (form->label) continue;
            const char *key=r->from?ce_format(o->arena,"%s:%s",r->name,named_sort(t,form->to)):
                ce_format(o->arena,"%s:%s:%s",r->name,named_sort(t,form->from),named_sort(t,form->to));
            while (used_label(t,key)) key=ce_format(o->arena,"@%s",key);
            form->label=key;
        }
    }
}
