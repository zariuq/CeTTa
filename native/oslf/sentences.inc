/* A closed sentence is rooted outside all object sorts. In particular
 * its root cannot be discovered as a witness to an empty domain. */
static Node *sentence_root(Graph *g) {
    Node *root=ce_alloc(&g->arena,sizeof(*root));
    *root=(Node){.text="()",.sort=""};
    return root;
}

/* The generated signature has already checked the complete spine.
 * Lower to the same lexical quantifiers and comparisons as --ask. */
static Formula *lower_sentence(Graph *g, Node *term, Formula *parent) {
    if (!term->head || !same(term->sort,"Sentence")) return NULL;
    const char *label=term->head->name, *sep=strchr(label,':');
    if (!sep) return NULL;
    const char *op=(char *)ce_text(&g->arena,(const unsigned char *)label,sep-label).data;
    const char *key=sep+1;
    if (same(op,"both") || same(op,"either") || same(op,"negate")) {
        Formula *f=former(g,same(op,"both")?"and":same(op,"either")?"or":"not",parent,term->n);
        for (size_t i=0;i<term->n;++i)
            if (!(f->args[i]=lower_sentence(g,term->parts[i],f))) return NULL;
        return f;
    }
    if (same(op,"rel")) {
        External *r=relation_named(&g->o->guest,key);
        Judgment *j=r?NULL:judgment(&g->o->guest,key);
        if ((!r && !j) || (r?r->arity:j->arity)!=term->n) return NULL;
        Formula *f=former(g,op,parent,0);
        f->name=key;
        f->judgment=j;
        f->targets=ce_alloc(&g->arena,term->n*sizeof(*f->targets));
        const char **values=j && j->telescope?ce_alloc(&g->arena,term->n*sizeof(*values)):NULL;
        for (size_t i=0;i<term->n;++i) {
            Slot slot=r?(Slot){.sort=r->sorts[i]}:j->ports[i];
            if (values) slot=gslt_instance_slot(&g->arena,&g->o->guest,slot,values,NULL);
            if (!(f->targets[i]=claim_value(g,term->parts[i],slot,NULL,f))) return NULL;
            if (values) values[i]=index_argument(g,f->targets[i]);
        }
        return f;
    }
    const char *sort=carrier_sort(g,ce_format(&g->arena,"Pred%s",key));
    if (!sort) return NULL;
    if (same(op,"forall") || same(op,"exists") || same(op,"countOf")) {
        bool count=same(op,"countOf");
        if (term->n<(count?2u:1u) || !term->parts[term->n-1]->lambda) return NULL;
        Formula *f=former(g,op,parent,1);
        f->name=typed_domain(g,f,sort,term->parts+count,term->n-count-1);
        if (!f->name) return NULL;
        f->count=1;
        if (count && !natural(term->parts[0]->text,&f->count)) return NULL;
        f->quantifier=ce_alloc(&g->arena,sizeof(*f->quantifier));
        *f->quantifier=(Quantifier){.sort=f->name,.outer=g->parameters};
        g->parameters=f->quantifier;
        f->args[0]=lower_sentence(g,term->parts[term->n-1]->parts[0],f);
        g->parameters=f->scope;
        return f->args[0]?f:NULL;
    }
    if (same(op,"at") || same(op,"equal")) {
        if (term->n!=2) return NULL;
        bool at=same(op,"at");
        Formula *f=former(g,op,parent,at?1:0);
        f->targets=ce_alloc(&g->arena,2*sizeof(*f->targets));
        for (size_t i=0;i<(at?1u:2u);++i) {
            if (!(f->targets[i]=claim_value(g,term->parts[i],(Slot){.sort=sort},NULL,f))) return NULL;
            sort=f->targets[i]->sort;
        }
        if (at && !(f->args[0]=lower_predicate(g,term->parts[1],NULL,f))) return NULL;
        return f;
    }
    bool implication=same(op,"implies");
    if (!implication && !same(op,"inhabited")) return NULL;
    if (term->n<(implication?2u:1u)) return NULL;
    Formula *f=former(g,implication?"everyOf":"someOf",parent,1);
    f->name=typed_domain(g,f,sort,term->parts,term->n-(implication?2:1));
    if (!f->name) return NULL;
    if (implication) {
        Formula *join=f->args[0]=former(g,"or",f,2);
        Formula *neg=join->args[0]=former(g,"not",join,1);
        neg->args[0]=lower_predicate(g,term->parts[term->n-2],NULL,neg);
        join->args[1]=lower_predicate(g,term->parts[term->n-1],NULL,join);
        return neg->args[0] && join->args[1]?f:NULL;
    }
    f->args[0]=lower_predicate(g,term->parts[term->n-1],NULL,f);
    return f->args[0]?f:NULL;
}
