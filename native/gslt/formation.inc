/* A collection may be a field of an operation without being the
 * operation's result. Its structural carrier is shared by all those
 * fields and any wrapped notation at the same element sort. */
static Constructor *structural_collection(GsltReader *o, Theory *t, Collection kind,
                                          const char *element, bool field) {
    for (Constructor *c=t->carriers;c;c=c->next_carrier)
        if (c->kind==kind && same(c->element,element)) {
            c->in_field|=field;
            return c;
        }
    CeArena *a=o->arena;
    const char *type=structural_sort(a,t,kind,element);
    Constructor *c=ce_alloc(a,sizeof(*c));
    Slot *slot=ce_alloc(a,sizeof(*slot));
    *slot=(Slot){.name="member",.sort=element};
    *c=(Constructor){.name=type,.sort=type,.element=element,.arity=1,.args=slot,
                     .kind=kind,.structural=true,.representative=type,.in_field=field,
                     .next_carrier=t->carriers};
    t->carriers=c;
    ++t->ncarriers;
    t->collections=true;
    return c;
}

static bool carrier_name_used(const Theory *t, const char *name) {
    if (known_sort(t,name)) return true;
    for (size_t i=0;i<t->nterms;++i) if (same(name,t->terms[i].name)) return true;
    for (Constructor *c=t->carriers;c;c=c->next_carrier)
        if (same(name,c->alias)) return true;
    return false;
}

static void name_carriers(GsltReader *o, Theory *t) {
    /* A carrier is installed after its element type, at the head of
     * the list. Name the inner types first, including any renaming
     * needed to distinguish them from authored sorts. */
    Constructor **order=ce_alloc(o->arena,t->ncarriers*sizeof(*order));
    size_t n=0;
    for (Constructor *c=t->carriers;c;c=c->next_carrier) if (!c->alias) order[n++]=c;
    while (n) {
        Constructor *c=order[--n];
        const char *word=c->kind==BAG?"Bag":c->kind==SET?"Set":"Vec";
        const char *name=ce_format(o->arena,"%sOf%s",word,named_sort(t,c->element));
        while (carrier_name_used(t,name)) name=ce_format(o->arena,"Wrapped%s",name);
        c->alias=name;
    }
}

/* A value position can also be the domain of a binder. Read each
 * collection layer at its own element sort and share its carrier
 * with fields, premises and other occurrences in the same theory. */
static const char *value_sort(GsltReader *o, Theory *t, CeTree *type, Constructor **collection) {
    if (!type) return NULL;
    if (tag(o,type,"TyBase")) {
        const char *name=base_sort(o,t,child(type,0));
        return known_sort(t,name)?name:NULL;
    }
    if (!tag(o,type,"TyColl")) return NULL;
    Collection kind=collection_kind(name_of(o,child(type,0)),false);
    if (!kind) return NULL;
    const char *element=value_sort(o,t,child(type,1),NULL);
    if (!element) return NULL;
    Constructor *c=structural_collection(o,t,kind,element,true);
    if (collection) *collection=c;
    return c->sort;
}

static Judgment *conversion(Theory *t, const char *sort) {
    for (size_t i=0;i<t->njudgments;++i)
        if (same(t->judgments[i].formation,sort)) return t->judgments+i;
    return NULL;
}

static bool uses_conversion(Theory *t, const char *sort) {
    const Constructor *c;
    while ((c=sort_carrier(t,sort))) sort=c->element;
    return conversion(t,sort)!=NULL;
}

static bool needs_formation(Theory *t, Slot slot) {
    if (uses_conversion(t,slot.sort)) return true;
    for (size_t i=0;i<slot.levels;++i) if (uses_conversion(t,slot.domains[i])) return true;
    return false;
}

/* A formation declaration specifies the diagonal of an indexed
 * conversion judgment. It grants no unconditional equality of terms. */
static bool formation_block(GsltReader *o, Theory *t, CeTree *rows) {
    for (size_t i=0;i<rows->len;++i) {
        CeTree *row=child(rows,i);
        const char *sort=name_of(o,child(row,0)), *name=name_of(o,child(row,1));
        Judgment *j=judgment(t,name);
        if (!known_sort(t,sort) || !j || j->arity<3 || j->ports[0].levels || j->ports[1].levels ||
            !same(j->ports[0].sort,sort) || !same(j->ports[1].sort,sort))
            return ce_error(o->error,row->offset,"formation needs two endpoints at its sort and at least one index");
        if (conversion(t,sort))
            return ce_error(o->error,row->offset,"duplicate formation for %s",sort);
        j->formation=sort;
    }
    return true;
}

static const char *telescope(CeArena *a, const Theory *t, Constructor *c) {
    const char *body=ce_format(a,"(result %s)",quote(a,c->sort));
    for (size_t i=c->arity;i--;) {
        Slot slot=c->args[i];
        const char *type=c->wrapped?c->wrapped->sort:slot_type(a,slot,0,t);
        const char *name=slot.name;
        if (strchr(name,':')) {
            name=ce_format(a,"x%zu",i);
            for (size_t j=0;j<c->arity;) {
                if (same(name,c->args[j].name)) { name=ce_format(a,"_%s",name); j=0; }
                else ++j;
            }
        }
        body=ce_format(a,"(Pi %s (%s. %s))",type,name,body);
    }
    return body;
}
