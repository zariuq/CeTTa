/* Compact heads share one ordered list of premises and endpoints. Each
 * name is a distinct rule, with its own telescope and firing witnesses. */
static bool clause_row(GsltReader *o, CeTree *row) {
    return tag(o,row,"RwPlain") || tag(o,row,"RwLet") || tag(o,row,"RwIf") ||
           tag(o,row,"EqNamed") || tag(o,row,"EqNamedIf") ||
           tag(o,row,"INamed") || tag(o,row,"INamedIf");
}

static size_t clause_count(GsltReader *o, CeTree *rows) {
    size_t total=0;
    for (size_t i=0;i<rows->len;++i) {
        CeTree *row=child(rows,i);
        total+=clause_row(o,row)?child(row,0)->len:1;
    }
    return total;
}

/* Unnamed equations are numbered within their declaring theory, even
 * when that theory is instantiated or joined under another name. */
static size_t earlier_equations(GsltReader *o, CeTree *tree, size_t offset) {
    if (tag(o,tree,"EqPlain") || tag(o,tree,"EqIf")) return tree->offset<offset;
    size_t n=0;
    for (size_t i=0;i<tree->len;++i) n+=earlier_equations(o,child(tree,i),offset);
    return n;
}

static const char *equation_name(GsltReader *o, BlockOrigin *origin, CeTree *row) {
    CeTree *owner=origin->owner;
    const char *name=owner?name_of(o,child(owner,0)):"entry";
    if (!name) return NULL;
    return ce_format(o->arena,"%s:equation:%zu",name,
                     earlier_equations(o,owner?owner:origin->syntax,row->offset));
}

static const char *clause_head(GsltReader *o, CeTree *head, CeTree **params) {
    if (tag(o,head,"CDeclares") || tag(o,head,"CQuotedDeclares")) *params=child(head,1);
    else if (tag(o,head,"CBoth")) *params=child(head,2);
    else if (!tag(o,head,"CName") && !tag(o,head,"CQuoted") && !tag(o,head,"CSorts")) {
        ce_error(o->error,head->offset,"clause needs a reading for %s",label(o,head));
        return NULL;
    }
    return name_of(o,child(head,0));
}

/* The local binding 'let a ~> b in ...' contributes one step premise.
 * Its endpoints are the source subtrees, including their scopes. */
static CeTree *step_premise(GsltReader *o, CeTree *row) {
    for (size_t i=0;i<o->grammar->nproductions;++i) {
        CeProduction *p=o->grammar->productions+i;
        if (!ce_is(p->label,"PrStep")) continue;
        CeTree *step=ce_alloc(o->arena,sizeof(*step));
        *step=(CeTree){.symbol=p->lhs,.production=(int)i,.children=&child(row,1),
                       .len=2,.offset=child(row,1)->offset};
        return step;
    }
    ce_error(o->error,row->offset,"missing step premise in the module grammar");
    return NULL;
}

/* A let-bound theory keeps its instance on both arms. Independent
 * applications can introduce two occurrences of the same clause name.
 * Match the author's qualification scheme in the single ambiguous case. */
typedef struct {
    const char *name;
    size_t instance;
    bool equation;
} ClauseName;

static int name_order(const void *p, const void *q) {
    const ClauseName *left=*(const ClauseName *const *)p;
    const ClauseName *right=*(const ClauseName *const *)q;
    return strcmp(left->name,right->name);
}

static ClauseName *clause_names(GsltReader *o, ModuleValue *body) {
    const char *kinds[]={"BEquations","BRewrites","BInferences"};
    size_t total=0;
    for (size_t i=0;i<body->count;++i) {
        CeTree *b=body->blocks[i];
        for (size_t j=0;j<3;++j) if (tag(o,b,kinds[j])) total+=clause_count(o,child(b,0));
    }
    ClauseName *names=ce_alloc(o->arena,(total+1)*sizeof(*names));
    ClauseName **order=ce_alloc(o->arena,total*sizeof(*order));
    size_t used=0,prefix=1;
    for (size_t k=0;k<3;++k) for (size_t i=0;i<body->count;++i) {
        CeTree *block=body->blocks[i];
        if (!tag(o,block,kinds[k])) continue;
        CeTree *rows=child(block,0);
        BlockOrigin *origin=body->origins[i];
        for (size_t j=0;j<rows->len;++j) {
            CeTree *row=child(rows,j);
            if (k==2 && (tag(o,row,"IBinary") || tag(o,row,"IAscribed") || tag(o,row,"INotation") ||
                         tag(o,row,"IBare") || tag(o,row,"IBareIf"))) continue;
            CeTree *heads=clause_row(o,row)?child(row,0):NULL;
            for (size_t c=0;c<(heads?heads->len:1);++c) {
                bool unnamed=tag(o,row,"EqPlain") || tag(o,row,"EqIf");
                const char *word=unnamed?equation_name(o,origin,row):
                    name_of(o,child(heads?child(heads,c):row,0));
                if (!word) return NULL;
                size_t leading=strspn(word,"@");
                if (leading>=prefix) prefix=leading+1;
                names[used]=(ClauseName){word,origin->instance,k==0};
                order[used]=names+used;
                ++used;
            }
        }
    }
    if (used<2) return names;
    qsort(order,used,sizeof(*order),name_order);
    char *start=ce_alloc(o->arena,prefix+1);
    memset(start,'@',prefix);
    for (size_t i=0;i<used;) {
        size_t end=i+1;
        while (end<used && same(order[i]->name,order[end]->name)) ++end;
        if (end-i>1) for (size_t j=i;j<end;++j) {
            ClauseName *item=order[j];
            item->name=ce_format(o->arena,"%s%s@%zu%s",start,item->name,item->instance,
                                 item->equation?"":":rewrite");
        }
        i=end;
    }
    return names;
}
