/* A layer turns a rewrite of S into a rewrite of a pair of S and a
 * resource. Its ordinary declarations are elaborated by the same scope,
 * sort and premise checks as handwritten ones. A step condition consumes
 * the resource returned by the previous step. Other tests leave it alone. */
typedef struct LayerRow {
    CeTree *row, *head, *bindings, *conditions, *left, *right;
    const char *name;
    struct LayerRow *charge;
} LayerRow;

typedef struct {
    GsltReader *o;
    Theory base;
    CeTree *at, *result, *resource, *term;
    const char *name, *sort, *held, *together;
    Constructor *bag;
    LayerRow *lift, *rows;
    size_t count;
} Layer;

static CeTree *layer_node(GsltReader *o, CeTree *at, const char *label, CeTree *body) {
    CeTree *p=clause_form(o,at,label,1);
    if (p) child(p,0)=body;
    return p;
}

static CeTree *layer_var(GsltReader *o, CeTree *at, const char *name) {
    return layer_node(o,at,"PVar",clause_token(o,at,name));
}

static CeTree *layer_pair(Layer *l, CeTree *p, CeTree *resource) {
    GsltReader *o=l->o;
    CeTree *pair=clause_form(o,p,"PCall",2);
    if (!pair || !resource) return NULL;
    CeTree *args=list_of(o,p,2);
    child(pair,0)=clause_token(o,p,gslt_quoted_label(o->arena,l->name));
    child(pair,1)=args;
    child(args,0)=layer_node(o,p,"CArg",p);
    child(args,1)=layer_node(o,p,"CArg",resource);
    return pair;
}

static bool layer_head(Layer *l) {
    GsltReader *o=l->o;
    CeTree *b=l->at, *label=child(b,1), *body=child(b,2);
    if (!ce_is(child(b,0)->spelling,"Layer") || !tag(o,body,"RBody")) return false;
    bool quoted=tag(o,label,"PCore");
    CeTree *name=quoted?child(label,0):child(child(label,0),0);
    l->name=name_of(o,name);
    if (!l->name || constructor(&l->base,l->name)) return false;
    l->result=child(body,0);
    if (!tag(o,l->result,"TyBase")) return false;
    l->together=name_of(o,child(l->result,0));
    CeTree *items=child(body,1);
    size_t n=0;
    for (size_t i=0;i<items->len;++i) {
        CeTree *p=child(items,i);
        if (tag(o,p,"RITerminal") || tag(o,p,"RISep")) continue;
        if (!tag(o,p,"RIName") && !tag(o,p,"RICategory")) return false;
        CeTree *type=child(p,p->len-1);
        if (n==0) {
            if (!tag(o,type,"TyBase")) return false;
            l->sort=name_of(o,child(type,0));
            if (!known_sort(&l->base,sort_code_name(&l->base,l->sort))) return false;
        } else if (n==1 && tag(o,p,"RIName")) {
            l->resource=type;
            l->held=name_of(o,child(p,0));
        } else return false;
        ++n;
    }
    if (n!=2 || !l->sort || !l->held || !l->together) return false;
    l->term=clause_form(o,b,quoted?"TRuleCore":"TRule",2);
    if (!l->term) return false;
    child(l->term,0)=name;
    child(l->term,1)=body;
    return true;
}

static bool layer_clause(GsltReader *o, CeTree *row, LayerRow *r) {
    r->row=row;
    if (clause_row(o,row)) {
        CeTree *heads=child(row,0);
        if (heads->len!=1) return false;
        r->head=child(heads,0);
        r->name=clause_head(o,r->head,&r->bindings);
        if (tag(o,row,"RwIf") || tag(o,row,"EqNamedIf")) r->conditions=child(row,1);
        if (tag(o,row,"RwLet")) {
            CeTree *p=step_premise(o,row);
            if (!p) return false;
            r->conditions=list_of(o,row,1);
            child(r->conditions,0)=p;
        }
    } else {
        if (tag(o,row,"EqPlain") || tag(o,row,"EqIf")) {
            r->name="";
            if (tag(o,row,"EqIf")) r->conditions=child(row,0);
        } else {
            if (!tag(o,row,"RwCore") && !tag(o,row,"RwNamedCore") &&
                !tag(o,row,"RwCoreIf") && !tag(o,row,"RwNamedCoreIf") &&
                !tag(o,row,"EqCore") && !tag(o,row,"EqNamedCore") &&
                !tag(o,row,"EqCoreIf") && !tag(o,row,"EqNamedCoreIf")) return false;
            r->name=name_of(o,child(row,0));
            r->bindings=child(row,1);
            if (row->len==5) r->conditions=child(row,2);
        }
    }
    r->left=child(row,row->len-2);
    r->right=child(row,row->len-1);
    return r->name!=NULL;
}

static CeTree *layer_binding(CeTree *bindings, const char *name) {
    for (size_t i=0;bindings && i<bindings->len;++i) {
        CeTree *b=child(bindings,i);
        if (ce_is(child(b,0)->spelling,name)) return child(b,1);
    }
    return NULL;
}

static bool layer_reserved(Layer *l, const char *name) {
    size_t n=strlen(l->held);
    return name && !strncmp(name,l->held,n) && name[n+strspn(name+n,"'")]==0;
}

static bool layer_conflict(Layer *l, CeTree *p) {
    GsltReader *o=l->o;
    if (tag(o,p,"PVar") || tag(o,p,"CBinding") || tag(o,p,"CDeclared") ||
        tag(o,p,"PrFresh") || tag(o,p,"PApplyFormal") || tag(o,p,"PBinder"))
        if (layer_reserved(l,name_of(o,child(p,0)))) return true;
    if (tag(o,p,"PrForAll") &&
        (layer_reserved(l,name_of(o,child(p,0))) || layer_reserved(l,name_of(o,child(p,1))))) return true;
    if (tag(o,p,"PMulti")) for (size_t i=0;i<child(p,0)->len;++i)
        if (layer_reserved(l,name_of(o,child(child(p,0),i)))) return true;
    CollectionPattern cp=collection_pattern(o,p);
    if (cp.rest && layer_reserved(l,name_of(o,cp.rest))) return true;
    for (size_t i=0;i<p->len;++i) if (layer_conflict(l,child(p,i))) return true;
    return false;
}

static bool layer_uses(Layer *l, LayerRow *r, const char *key, bool before) {
    return uses_name(l->o,r->left,key) ||
        (!before && (layer_binding(r->bindings,key) || uses_name(l->o,r->right,key) ||
                     (r->conditions && uses_name(l->o,r->conditions,key))));
}

static bool resource_side(Layer *l, LayerRow *r, CeTree *p, bool before, size_t *rest) {
    GsltReader *o=l->o;
    if (tag(o,p,"PVar")) {
        const char *name=name_of(o,child(p,0));
        if (same(name,l->held)) { ++*rest; return true; }
        Constructor *c=constructor(&l->base,name);
        return (c && !c->arity) || layer_uses(l,r,name,before);
    }
    if (!call_pattern(o,p) && !tag(o,p,"PInstance")) return false;
    if (!constructor(&l->base,name_of(o,child(p,0)))) return false;
    CeTree *args=child(p,p->len-1);
    for (size_t i=0;p->len>1 && i<args->len;++i)
        if (!resource_side(l,r,child(child(args,i),0),before,rest)) return false;
    return true;
}

/* The cost and its tests are fixed at entry. A result of a premise can
 * appear in the final resource but cannot finance that premise itself. */
static bool layer_charge(Layer *l, CeTree *row) {
    GsltReader *o=l->o;
    LayerRow *cost=ce_alloc(o->arena,sizeof(*cost));
    if (!layer_clause(o,row,cost)) return false;
    LayerRow *r=NULL;
    for (size_t i=0;i<l->count;++i) if (same(l->rows[i].name,cost->name)) {
        if (r) return false;
        r=&l->rows[i];
    }
    if (!r || r->charge) return false;
    if (cost->head && (tag(o,cost->head,"CSorts") || tag(o,cost->head,"CBoth")) &&
        (!r->head || !(tag(o,r->head,"CSorts") || tag(o,r->head,"CBoth")) ||
         !ce_tree_equal(o->grammar,child(cost->head,1),child(r->head,1)))) return false;
    for (size_t i=0;cost->bindings && i<cost->bindings->len;++i) {
        CeTree *b=child(cost->bindings,i);
        const char *name=name_of(o,child(b,0));
        CeTree *type=same(name,l->held)?l->resource:layer_binding(r->bindings,name);
        if (type ? !ce_tree_equal(o->grammar,type,child(b,1)) : !layer_uses(l,r,name,false)) return false;
    }
    size_t take=0, leave=0;
    if (!resource_side(l,r,cost->left,true,&take) || !resource_side(l,r,cost->right,false,&leave) ||
        take!=1 || leave!=1) return false;
    for (size_t i=0;cost->conditions && i<cost->conditions->len;++i) {
        CeTree *p=read_signs(o,&l->base,child(cost->conditions,i));
        if (!p) return false;
        size_t used=0;
        if (tag(o,p,"PrQuery") || tag(o,p,"PrNamedQuery") || tag(o,p,"PrAbsent")) {
            CeTree *args=child(p,p->len-1);
            for (size_t j=0;j<args->len;++j)
                if (!resource_side(l,r,child(child(args,j),0),true,&used)) return false;
        } else if (tag(o,p,"PrFresh")) {
            const char *name=name_of(o,child(p,0));
            if ((!same(name,l->held) && !layer_uses(l,r,name,true)) ||
                !resource_side(l,r,child(p,1),true,&used)) return false;
        } else return false;
    }
    r->charge=cost;
    return true;
}

static bool layer_step(GsltReader *o, CeTree *p) {
    return tag(o,p,"PrStep") || tag(o,p,"PrScopedStep");
}

static bool requests_step(Layer *l, CeTree *p) {
    GsltReader *o=l->o;
    if (layer_step(o,p) || tag(o,p,"PrPath") || tag(o,p,"PrScopedPath") || tag(o,p,"PrScopedPathBetween"))
        return true;
    if (tag(o,p,"JPStep") || tag(o,p,"JPStepBetween") || tag(o,p,"JPPath") || tag(o,p,"JPPathBetween")) {
        for (size_t i=0;i<p->len-2;++i) {
            CeTree *type=child(p,i);
            if (!tag(o,type,"TyBase")) return true;
            const char *sort=name_of(o,child(type,0));
            if (same(sort,l->sort) || !known_sort(&l->base,sort)) return true;
        }
    }
    for (size_t i=0;i<p->len;++i) if (requests_step(l,child(p,i))) return true;
    return false;
}

static Constructor *layer_operator(Layer *l, CeTree *p) {
    GsltReader *o=l->o;
    if (!tag(o,p,"PVar") && !call_pattern(o,p) && !tag(o,p,"PInstance")) return NULL;
    Constructor *head=constructor(&l->base,name_of(o,child(p,0)));
    return !head || (tag(o,p,"PVar") && head->arity)?NULL:head;
}

static bool layer_source(Layer *l, LayerRow *r) {
    GsltReader *o=l->o;
    if (layer_conflict(l,r->row)) return false;
    CeTree *p=r->left;
    if (tag(o,p,"PVar") && !layer_operator(l,p)) {
        CeTree *type=layer_binding(r->bindings,name_of(o,child(p,0)));
        if (!type || !tag(o,type,"TyBase") || !same(name_of(o,child(type,0)),l->sort)) return false;
    }
    for (size_t i=0;r->conditions && i<r->conditions->len;++i) {
        CeTree *pr=child(r->conditions,i);
        if (tag(o,pr,"PrScopedStep")) {
            CeTree *type=child(pr,1);
            if (!tag(o,type,"TyBase") || !same(name_of(o,child(type,0)),l->sort)) return false;
        } else if (!layer_step(o,pr) && requests_step(l,pr)) return false;
    }
    return true;
}

/* An equation stays below the layer. The result category of the pair
 * must remain disjoint. A constraint that can inspect a whole parallel
 * context prevents contraction of the unchanged remainder. */
static bool layer_equation(Layer *l, CeTree *row) {
    LayerRow r={0};
    GsltReader *o=l->o;
    if (requests_step(l,row) || !layer_clause(o,row,&r)) return false;
    bool located=false;
    for (size_t i=0;i<2;++i) {
        CeTree *p=i?r.right:r.left;
        Constructor *c=layer_operator(l,p);
        const char *sort=c?c->sort:NULL;
        CollectionPattern literal=collection_pattern(o,p);
        if (literal.kind) {
            Constructor *op=collection_at(&l->base,literal.kind,NULL);
            if (op) sort=op->sort;
        } else if (!c && tag(o,p,"PVar")) {
            CeTree *type=layer_binding(r.bindings,name_of(o,child(p,0)));
            if (type && tag(o,type,"TyBase")) sort=name_of(o,child(type,0));
        }
        if (same(sort,l->together)) return false;
        if (sort) located=true;
        if (l->bag && (!sort || same(sort,l->sort)) && (!c || c==l->bag || same(c->name,l->bag->unit)))
            l->bag=NULL;
    }
    return located;
}

static CollectionPattern layer_members(Layer *l, CeTree *p) {
    if (layer_operator(l,p)==l->bag && p->len==2 && child(p,1)->len==1)
        p=child(child(child(p,1),0),0);
    return collection_pattern(l->o,p);
}

/* Only an unpriced congruence with separate source, target and rest
 * variables licenses the implicit frame. A test of s ~> s is a premise
 * in its own right, even when both endpoint patterns are identical. */
static bool layer_congruence(Layer *l, LayerRow *r) {
    GsltReader *o=l->o;
    if (!r->conditions || r->conditions->len!=1) return false;
    CeTree *step=child(r->conditions,0);
    if (!tag(o,step,"PrStep") || !tag(o,child(step,0),"PVar") || !tag(o,child(step,1),"PVar"))
        return false;
    CollectionPattern a=layer_members(l,r->left), b=layer_members(l,r->right);
    if (a.kind!=BAG || b.kind!=BAG || !a.rest || !b.rest || !a.members || !b.members ||
        a.members->len!=1 || b.members->len!=1 || !ce_equal(a.rest->spelling,b.rest->spelling)) return false;
    CeText x=child(child(step,0),0)->spelling, y=child(child(step,1),0)->spelling;
    return !ce_equal(x,y) && !ce_equal(x,a.rest->spelling) && !ce_equal(y,a.rest->spelling) &&
        ce_tree_equal(o->grammar,child(step,0),child(child(a.members,0),0)) &&
        ce_tree_equal(o->grammar,child(step,1),child(child(b.members,0),0));
}

static bool layer_single(Layer *l, CeTree *p) {
    Constructor *head=layer_operator(l,p);
    return head && head!=l->bag && !same(head->name,l->bag->unit);
}

static bool pass_context(Layer *l, LayerRow *r) {
    CollectionPattern a=layer_members(l,r->left), b=layer_members(l,r->right);
    if (a.kind==BAG) {
        if (!a.members || !a.members->len) return false;
        for (size_t i=0;i<a.members->len;++i)
            if (!layer_single(l,child(child(a.members,i),0))) return false;
    } else if (!layer_single(l,r->left)) return false;
    if (!a.rest && !b.rest) return true;
    if (!a.rest || !b.rest || !ce_equal(a.rest->spelling,b.rest->spelling)) return false;
    const char *rest=name_of(l->o,a.rest);
    return rest && !(uses_name(l->o,a.members,rest) || (b.members && uses_name(l->o,b.members,rest)) ||
        (r->conditions && uses_name(l->o,r->conditions,rest)) ||
        (r->charge && uses_name(l->o,r->charge->row,rest)));
}

static void layer_frame(Layer *l) {
    if (!l->bag || !l->bag->unit || !l->bag->flatten || !same(l->bag->sort,l->bag->element)) return;
    LayerRow *lift=NULL;
    for (size_t i=0;i<l->count;++i) {
        LayerRow *r=l->rows+i;
        if (!lift && layer_congruence(l,r)) lift=r;
        else if (!pass_context(l,r)) return;
    }
    if (lift && !lift->charge) l->lift=lift;
}

static CeTree *carry_rest(Layer *l, CeTree *p, const char *rest) {
    GsltReader *o=l->o;
    CollectionPattern cp=layer_members(l,p);
    if (cp.rest) return p;
    CeTree *members=cp.members;
    if (cp.kind!=BAG) {
        members=list_of(o,p,1);
        child(members,0)=layer_node(o,p,"EElem",p);
    }
    CeTree *bag=clause_form(o,p,members?"PBagRest":"PRestOnly",members?2:1);
    if (!bag) return NULL;
    if (members) child(bag,0)=members;
    child(bag,bag->len-1)=clause_token(o,p,rest);
    return bag;
}

static CeTree *return_resource(Layer *l, CeTree *p, const char *out) {
    GsltReader *o=l->o;
    if (tag(o,p,"PVar") && ce_is(child(p,0)->spelling,l->held)) return layer_var(o,p,out);
    CeTree *r=p;
    for (size_t i=0;i<p->len;++i) {
        CeTree *next=child(p,i);
        if (next->len) r=changed_child(o,p,r,i,return_resource(l,next,out));
    }
    return r;
}

static CeTree *layer_premise(Layer *l, CeTree *step, const char *in, const char *out) {
    GsltReader *o=l->o;
    CeTree *a=layer_pair(l,child(step,step->len-2),layer_var(o,step,in));
    CeTree *b=layer_pair(l,child(step,step->len-1),layer_var(o,step,out));
    CeTree *pr=changed_child(o,step,step,step->len-2,a);
    pr=changed_child(o,step,pr,step->len-1,b);
    if (tag(o,step,"PrScopedStep")) pr=changed_child(o,step,pr,1,l->result);
    return pr;
}

static CeTree *layer_parameters(Layer *l, LayerRow *r, const char **names, size_t count) {
    GsltReader *o=l->o;
    CeTree *paid=r->charge?r->charge->bindings:NULL;
    size_t base=r->bindings?r->bindings->len:0;
    CeTree *xs=list_of(o,r->row,base+count+(paid?paid->len:0));
    xs->len=base;
    if (base) memcpy(xs->children,r->bindings->children,base*sizeof(*xs->children));
    for (size_t i=0;paid && i<paid->len;++i) {
        CeTree *p=child(paid,i);
        const char *key=name_of(o,child(p,0));
        if (!same(l->held,key) && !layer_binding(r->bindings,key)) child(xs,xs->len++)=p;
    }
    for (size_t i=0;i<count;++i) {
        CeTree *p=clause_form(o,l->at,r->head?"CDeclared":"CBinding",2);
        if (!p) return NULL;
        child(p,0)=clause_token(o,l->at,names[i]);
        child(p,1)=l->resource;
        child(xs,xs->len++)=p;
    }
    return xs;
}

static CeTree *charge_step(Layer *l, LayerRow *r) {
    GsltReader *o=l->o;
    CeTree *row=r->row, *terms=r->conditions;
    CeTree *asked=r->charge?r->charge->conditions:NULL;
    size_t tests=asked?asked->len:0, n=terms?terms->len:0, k=0;
    CeTree *guards=list_of(o,row,n+tests);
    if (tests) memcpy(guards->children,asked->children,tests*sizeof(*guards->children));
    const char **names=ce_alloc(o->arena,(n+1)*sizeof(*names));
    names[0]=l->held;
    for (size_t i=0;i<n;++i) {
        CeTree *p=child(terms,i);
        if (layer_step(o,p)) {
            names[k+1]=ce_format(o->arena,"%s'",names[k]);
            p=layer_premise(l,p,names[k],names[k+1]);
            if (!p) return NULL;
            ++k;
        }
        child(guards,tests+i)=p;
    }
    CeTree *bindings=layer_parameters(l,r,names,k+1);
    if (!bindings) return NULL;
    CeTree *left=r->left, *right=r->right;
    if (l->lift) {
        const char *rest=layer_reserved(l,"rest")?"others":"rest";
        while (layer_uses(l,r,rest,false) || constructor(&l->base,rest)) rest=ce_format(o->arena,"%s'",rest);
        left=carry_rest(l,left,rest);
        right=carry_rest(l,right,rest);
        if (!left || !right) return NULL;
    }
    left=layer_pair(l,left,r->charge?r->charge->left:layer_var(o,row,l->held));
    right=layer_pair(l,right,r->charge?return_resource(l,r->charge->right,names[k]):layer_var(o,row,names[k]));
    if (!left || !right) return NULL;
    bool conditional=guards->len!=0;
    CeTree *out;
    if (r->head) {
        bool scheme=tag(o,r->head,"CSorts") || tag(o,r->head,"CBoth");
        bool quoted=tag(o,r->head,"CQuoted") || tag(o,r->head,"CQuotedDeclares");
        CeTree *head=clause_form(o,row,scheme?"CBoth":quoted?"CQuotedDeclares":"CDeclares",scheme?3:2);
        out=clause_form(o,row,conditional?"RwIf":"RwPlain",3+conditional);
        if (!head || !out) return NULL;
        child(head,0)=child(r->head,0);
        if (scheme) child(head,1)=child(r->head,1);
        child(head,head->len-1)=bindings;
        child(out,0)=list_of(o,row,1);
        child(child(out,0),0)=head;
    } else {
        out=clause_form(o,row,conditional?"RwCoreIf":"RwCore",4+conditional);
        if (!out) return NULL;
        child(out,0)=clause_token(o,row,gslt_quoted_label(o->arena,r->name));
        child(out,1)=bindings;
    }
    if (conditional) child(out,out->len-3)=guards;
    child(out,out->len-2)=left;
    child(out,out->len-1)=right;
    return out;
}

static bool apply_layer(GsltReader *o, ModuleValue *value, size_t index) {
    ModuleValue prefix=*value;
    prefix.count=index;
    Layer layer={.o=o,.at=value->blocks[index]};
    Layer *l=&layer;
    if (!read_signature(o,&l->base,&prefix) || !layer_head(l))
        return ce_error(o->error,l->at->offset,"a layer needs an existing sort and a named resource");
    if (!judgment_signatures(o,&l->base,&prefix)) return false;
    size_t bags=0;
    for (size_t i=0;i<l->base.nterms;++i) {
        Constructor *c=l->base.terms+i;
        if (!gslt_sort_head(c) && (same(c->sort,l->together) || c->sort[0]=='$' ||
            (c->telescope && c->telescope->result && c->telescope->result->form==INDEX_PORT)))
            return ce_error(o->error,l->at->offset,"a constructor can already produce %s",l->together);
        if (same(c->sort,l->sort) && (c->kind==BAG || (c->wrapped && c->wrapped->kind==BAG))) {
            ++bags;
            if (c->kind==BAG) l->bag=c;
        }
    }
    if (bags!=1) l->bag=NULL;
    for (size_t i=0;i<l->base.njudgments;++i) {
        Judgment *j=l->base.judgments+i;
        if (!j->observation || same(j->observation,"=")) continue;
        for (size_t k=prefix_count(j->telescope);k<j->arity;++k)
            if (j->ports[k].sort[0]=='$' || same(j->ports[k].sort,l->sort) ||
                (j->ports[k].type && j->ports[k].type->form==INDEX_PORT))
                return ce_error(o->error,l->at->offset,"a judgment observes the steps being layered");
    }
    size_t cap=0;
    for (size_t i=0;i<index;++i) {
        CeTree *b=value->blocks[i];
        if (tag(o,b,"BRewrites")) cap+=child(b,0)->len;
    }
    l->rows=ce_alloc(o->arena,cap*sizeof(*l->rows));
    for (size_t i=0;i<index;++i) {
        CeTree *b=value->blocks[i], *xs=child(b,0);
        if (tag(o,b,"BInferences") && requests_step(l,b))
            return ce_error(o->error,b->offset,"an inference observes the steps being layered");
        if (tag(o,b,"BEquations")) for (size_t j=0;j<xs->len;++j)
            if (!layer_equation(l,child(xs,j)))
                return ce_error(o->error,child(xs,j)->offset,"an equation depends on the layer");
        if (tag(o,b,"BRewrites")) for (size_t j=0;j<xs->len;++j) {
            LayerRow *r=l->rows+l->count++;
            if (!layer_clause(o,child(xs,j),r) || !layer_source(l,r))
                return ce_error(o->error,child(xs,j)->offset,"rewrite does not admit a layer at %s",l->sort);
        }
    }
    CeTree *costs=child(l->at,3);
    for (size_t i=0;i<costs->len;++i)
        if (!layer_charge(l,child(costs,i)))
            return ce_error(o->error,child(costs,i)->offset,"invalid layer rule or resource use");
    layer_frame(l);
    size_t next=0;
    for (size_t i=0;i<index;++i) {
        CeTree *b=value->blocks[i];
        if (!tag(o,b,"BRewrites")) continue;
        CeTree *old=child(b,0), *rows=list_of(o,b,old->len);
        rows->len=0;
        for (size_t j=0;j<old->len;++j) {
            LayerRow *r=l->rows+next++;
            if (r==l->lift) continue;
            CeTree *paid=charge_step(l,r);
            if (!paid) return ce_error(o->error,r->row->offset,"cannot pair layer endpoints");
            child(rows,rows->len++)=paid;
        }
        value->blocks[i]=changed_child(o,b,b,0,rows);
    }
    CeTree *terms=list_of(o,l->at,1);
    child(terms,0)=l->term;
    value->blocks[index]=layer_node(o,l->at,"BTerms",terms);
    /* The original rewrites have been consumed. An argument mentioning
     * those rules must be checked against the new presentation. */
    value->ninstances=0;
    return value->blocks[index]!=NULL;
}
