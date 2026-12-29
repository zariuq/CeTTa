/* A binary operation may acquire a collection presentation only from
 * laws of its original, independently elaborated signature. Check ports
 * by identity. Renaming variables has no effect, whereas repeating one
 * or adding a premise cannot establish an unconditional law. */
struct Fold {
    Collection kind;
    bool associates, commutes, idempotent, left_unit, right_unit;
    const char *unit;
    CeTree **discharged;
    size_t count;
};

static bool binary_term(RuleView *v, Constructor *op) {
    return v && v->head==op && v->arity==2 && v->parts[0] && v->parts[1];
}

static bool same_port(RuleView *x, RuleView *y) {
    return x && y && x->port && x->port==y->port;
}

static bool binary_law(Fold *fold, Rule *r, Constructor *op, RuleView *x, RuleView *y) {
    if (!binary_term(x,op) || !y) return true;
    RuleView *a=x->parts[0], *b=x->parts[1];
    if (r->ndomains==1 && y->port) {
        if (same_port(a,y) && same_port(b,y)) fold->idempotent=true;
        bool left=same_port(b,y);
        RuleView *unit=left?a:b;
        if ((left || same_port(a,y)) && unit->head && !unit->arity && !unit->head->arity) {
            if (fold->unit && !same(fold->unit,unit->head->name)) return false;
            fold->unit=unit->head->name;
            if (left) fold->left_unit=true;
            else fold->right_unit=true;
        }
    }
    if (!binary_term(y,op)) return true;
    RuleView *c=y->parts[0], *d=y->parts[1];
    if (r->ndomains==2 && a->port!=b->port && same_port(a,d) && same_port(b,c)) {
        if (fold->kind!=VECTOR && (!fold->count || fold->discharged[fold->count-1]!=r->declaration))
            fold->discharged[fold->count++]=r->declaration;
        fold->commutes=true;
    }
    if (r->ndomains==3 && binary_term(a,op) && binary_term(d,op) &&
        same_port(a->parts[0],c) && same_port(a->parts[1],d->parts[0]) &&
        same_port(b,d->parts[1]) && c->port!=b->port && d->parts[0]->port!=c->port &&
        d->parts[0]->port!=b->port) {
        fold->associates=true;
        fold->discharged[fold->count++]=r->declaration;
    }
    return true;
}

static CeTree *list_of(GsltReader *o, CeTree *at, size_t count) {
    CeTree *list=ce_alloc(o->arena,sizeof(*list));
    *list=(CeTree){.production=-2,.len=count,.offset=at->offset,
                   .children=ce_alloc(o->arena,count*sizeof(*list->children))};
    return list;
}

static CeTree *pack_operands(GsltReader *o, CeTree *at, CeTree *args, Replacement *map) {
    const char *tag=map->fold->kind==VECTOR?"PVec":map->fold->kind==BAG?"PBag":"PSet";
    CeTree *value=clause_form(o,at,"PCall",2), *collection=clause_form(o,at,tag,1);
    CeTree *members=list_of(o,at,2), *arg=clause_form(o,at,"CArg",1);
    if (!value || !collection || !arg) return NULL;
    for (size_t i=0;i<2;++i) {
        CeTree *p=child(child(args,i),0);
        CeTree *member=clause_form(o,p,"EElem",1);
        if (!member) return NULL;
        child(member,0)=p;
        child(members,i)=member;
    }
    child(collection,0)=members;
    child(arg,0)=collection;
    child(value,0)=clause_token(o,at,quote(o->arena,map->target->name));
    child(value,1)=list_of(o,at,1);
    child(child(value,1),0)=arg;
    return value;
}

static CeTree *unital_declaration(GsltReader *o, CeTree *original, const char *unit) {
    bool quoted=tag(o,original,"TDeclCore");
    if (!quoted && !tag(o,original,"TDecl")) return NULL;
    CeTree *decl=clause_form(o,original,quoted?"TDeclCoreModUnit":"TDeclModUnit",6);
    if (!decl) return NULL;
    for (size_t i=0;i<4;++i) child(decl,i)=child(original,i);
    child(decl,4)=list_of(o,original,2);
    for (size_t i=0;i<2;++i) {
        CeTree *word=clause_form(o,original,"MWord",1);
        if (!word) return NULL;
        child(word,0)=clause_token(o,original,i?"unit":"flatten");
        child(child(decl,4),i)=word;
    }
    child(decl,5)=clause_token(o,original,quote(o->arena,unit));
    return decl;
}

static bool prepare_fold(GsltReader *o, ModuleValue *prefix, Replacement *map) {
    Constructor *source=map->source, *target=map->target;
    if (source->arity!=2 || source->element || source->telescope ||
        !same(source->sort,target->sort) || !same(source->sort,target->args[0].sort)) return false;
    for (size_t i=0;i<2;++i)
        if (!same(source->args[i].sort,source->sort) || source->args[i].levels) return false;
    GsltReader check={.arena=o->arena,.grammar=o->grammar,.error=o->error,.declared=true};
    Theory signature={.name="source"};
    if (!read_body(&check,&signature,prefix,false)) return false;
    Constructor *op=constructor(&signature,source->name);
    if (!op) return false;
    Fold *fold=ce_alloc(o->arena,sizeof(*fold));
    fold->kind=target->wrapped?target->wrapped->kind:target->kind;
    fold->discharged=ce_alloc(o->arena,signature.nrules*sizeof(*fold->discharged));
    for (size_t i=0;i<signature.nrules;++i) {
        Rule *r=signature.rules+i;
        if (!r->equation || r->conditional || !r->value_ports) continue;
        if (!binary_law(fold,r,op,r->input,r->output) || !binary_law(fold,r,op,r->output,r->input))
            return ce_error(o->error,r->declaration->offset,"incompatible units for %s",source->name);
    }
    if (!fold->associates || !fold->unit || (!fold->commutes && !(fold->left_unit && fold->right_unit)) ||
        (fold->kind!=VECTOR && !fold->commutes) || (fold->kind==SET && !fold->idempotent))
        return ce_error(o->error,map->to->offset,"the equations of %s do not justify this collection",source->name);
    map->fold=fold;
    if (target->wrapped || target->unit || target->flatten ||
        (fold->kind==VECTOR && !(fold->left_unit && fold->right_unit))) {
        /* Only the bare carrier can absorb the equations. */
        if (target->unit && !same(target->unit,fold->unit)) return false;
        fold->count=0;
        return true;
    }
    map->to=unital_declaration(o,map->to,fold->unit);
    return map->to!=NULL;
}

static CeTree *retained_equations(GsltReader *o, Fold *fold, CeTree *block) {
    if (!fold || !fold->count || !tag(o,block,"BEquations")) return block;
    CeTree *source=child(block,0), *rows=list_of(o,source,source->len);
    rows->len=0;
    for (size_t i=0;i<source->len;++i) {
        CeTree *p=child(source,i);
        if (!present(fold->discharged,fold->count,p)) child(rows,rows->len++)=p;
    }
    return rows->len==source->len?block:changed_child(o,block,block,0,rows);
}
