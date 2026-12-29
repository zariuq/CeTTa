/* A collection literal can denote an operation at its result sort, or
 * the structural collection of its elements. An explicit application
 * fixes the operation. Only the outer literal changes its role. */
static bool fixed_element(Frame *f, CollectionPattern p) {
    GsltReader *o=f->o;
    if (p.rest) {
        Var *rest=lookup(f,name_of(o,p.rest));
        if (rest && rest->declared) return true;
    }
    for (size_t i=0;p.members && i<p.members->len;++i) {
        CeTree *term=child(child(p.members,i),0);
        if (call_pattern(o,term)) return true;
        if (tag(o,term,"PVar")) {
            const char *name=name_of(o,child(term,0));
            Var *v=lookup(f,name);
            if (v?v->declared:constructor(f->theory,name)!=NULL) return true;
        }
    }
    return false;
}

/* A named operation and its structural parameter have distinct sorts.
 * The declaration chooses the same role at both literal endpoints.
 * More general choices need the complete formation search. */
static bool structural_instance(Frame *f, Rule *r, Term left, Term right, const char **extra) {
    GsltReader *o=f->o;
    if (!o->declared || (!left.members && !right.members)) return true;
    if (!same(left.sort,right.sort) || left.variable || right.variable) return false;
    if (!left.members || !right.members) return true;
    Constructor *c=left.view?left.view->head:NULL;
    if (!c || !right.view || right.view->head!=c || r->conditional) return false;
    if (f->theory->nsorts>1 &&
        !fixed_element(f,collection_pattern(o,r->source)) &&
        !fixed_element(f,collection_pattern(o,child(r->declaration,r->declaration->len-1)))) return false;
    const char *type=structural_sort(o->arena,f->theory,c->kind,c->element);
    *extra=ce_format(o->arena," (at %s (%s%s) %s (%s%s))",type,type,left.members,
                     r->equation?"=":"~>",type,right.members);
    return true;
}

/* A vector selects a fixed position after independent prefix variables.
 * A multiset or set selects one arbitrary member. The remainder is the
 * same capture on both sides and no other constraint may test it. */
static bool collection_frame(Frame *f, Rule *r, CeTree *right, CeTree *step) {
    GsltReader *o=f->o;
    Theory *t=f->theory;
    CollectionPattern a=collection_pattern(o,r->source), b=collection_pattern(o,right);
    if (!a.kind || a.kind!=b.kind || !a.rest || !b.rest || !a.members || !b.members ||
        !ce_tree_equal(o->grammar,a.rest,b.rest) || !a.members->len || a.members->len!=b.members->len ||
        (a.kind!=VECTOR && a.members->len!=1)) return false;
    Constructor *c=collection_at(t,a.kind,r->from);
    if (!c || (!o->declared && (a.kind!=BAG || !same(c->element,c->sort)))) return false;
    size_t index=a.members->len-1;
    const char **names=ce_alloc(o->arena,(index+3)*sizeof(*names));
    names[0]=name_of(o,a.rest);
    for (size_t i=0;i<=index;++i) {
        CeTree *x=child(child(a.members,i),0), *y=child(child(b.members,i),0);
        if (!tag(o,x,"PVar") || !tag(o,y,"PVar")) return false;
        names[i+1]=name_of(o,child(x,0));
        if (!lookup(f,names[i+1])) return false;
        if (i<index) {
            if (!ce_tree_equal(o->grammar,x,y)) return false;
        } else {
            if (!ce_tree_equal(o->grammar,x,child(step,0)) || !ce_tree_equal(o->grammar,y,child(step,1)))
                return false;
            names[i+2]=name_of(o,child(y,0));
            Var *v=lookup(f,names[i+2]);
            if (v?(!same(v->sort,c->element) || v->formal):constructor(t,names[i+2])!=NULL) return false;
        }
    }
    for (size_t i=0;i<index+3;++i) for (size_t j=0;j<i;++j)
        if (same(names[i],names[j])) return false;
    const char *place=a.kind==VECTOR?ce_format(o->arena,"%zu",index):"each";
    r->text=ce_format(o->arena,"(context %s %s)\n",quote(o->arena,c->name),place);
    if (o->declared) {
        bool fixed=fixed_element(f,a) || fixed_element(f,b);
        for (size_t i=0;i<(fixed?1:t->nsorts);++i) {
            const char *type=structural_sort(o->arena,t,a.kind,fixed?c->element:t->sorts[i]);
            r->text=ce_format(o->arena,"%s(context %s %s)\n",r->text,type,place);
            ++o->additional_frames;
        }
    }
    c->each=a.kind!=VECTOR;
    r->context=true;
    r->owner=c;
    r->slot=index;
    r->to=r->from;
    return true;
}
