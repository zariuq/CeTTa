/* A module may attach named, parameterized laws using the Family grammar.
 * Resolve definitions against their declaration environment. Only syntax is
 * built here. The resulting query is checked by the ordinary guest reader. */
typedef struct LawBinding {
    CeText name;
    CeAtom *value;
    struct LawBinding *prior;
} LawBinding;

typedef struct {
    Oslf *language;
    CeArena *arena;
    size_t variables;
} LawSyntax;

static bool family_tag(LawSyntax *s, CeTree *t, const char *tag) {
    return t && ce_tree_label(&s->language->grammar,t,tag);
}

static CeText family_token(LawSyntax *s, CeTree *t) {
    CeText text=t->spelling;
    if (text.len && text.data[0]=='"') {
        size_t pos=0;
        CeText value;
        if (!ce_quoted_value(s->arena,text,&pos,&value,&s->language->error) || pos!=text.len)
            return (CeText){0};
        return value;
    }
    if (text.len>=4 && !memcmp(text.data,"«",2) && !memcmp(text.data+text.len-2,"»",2))
        return ce_text(s->arena,text.data+2,text.len-4);
    return ce_text(s->arena,text.data,text.len);
}

static const char *family_head(LawSyntax *s, CeTree *t) {
    if (!family_tag(s,t,"FNode")) return NULL;
    CeText head=family_token(s,t->children[0]->children[0]);
    return (const char *)head.data;
}

static CeTree *family_definition(LawSyntax *s, CeTree *term, FamilyName **env) {
    while (family_tag(s,term,"FRef")) {
        FamilyName *b=*env;
        while (b && !ce_is(term->children[0]->spelling,b->name)) b=b->prior;
        if (!b || !b->value) return NULL;
        term=b->value;
        *env=b->prior;
    }
    return term;
}

static CeAtom *law_symbol(CeArena *a, const char *op) {
    return ce_atom_new(a,CE_ATOM_SYMBOL,ce_cstr(a,op),0);
}

static CeAtom *law_call(CeArena *a, const char *op, size_t n) {
    CeAtom *value=ce_atom_new(a,CE_ATOM_LIST,(CeText){0},n+1);
    value->items[0]=law_symbol(a,op);
    return value;
}

static CeAtom *law_value(LawSyntax *s, CeTree *term, FamilyName *env, LawBinding *locals, size_t depth) {
    if (!term || depth>512) return NULL;
    CeArena *a=s->arena;
    if (family_tag(s,term,"FRef")) {
        for (LawBinding *b=locals;b;b=b->prior)
            if (ce_equal(term->children[0]->spelling,b->name)) return b->value;
        term=family_definition(s,term,&env);
        return term ? law_value(s,term,env,NULL,depth+1) : NULL;
    }
    bool text=family_tag(s,term,"FText");
    if (text || family_tag(s,term,"FNat")) {
        CeText token=family_token(s,term->children[0]);
        return token.data ? ce_atom_new(a,text?CE_ATOM_TEXT:CE_ATOM_SYMBOL,token,0) : NULL;
    }
    if (family_tag(s,term,"FTuple")) {
        CeTree *fields=term->children[0];
        CeAtom *tuple=ce_atom_new(a,CE_ATOM_LIST,(CeText){0},fields->len);
        for (size_t i=0;i<fields->len;++i)
            if (!(tuple->items[i]=law_value(s,fields->children[i],env,locals,depth+1))) return NULL;
        return tuple;
    }
    const char *head=family_head(s,term);
    bool guest=family_tag(s,term,"FTerm");
    if (!head && !guest) return NULL;
    CeTree *args=term->children[1];
    size_t n=args->len;
    bool quantified=(n==2 && (same(head,"forall") || same(head,"exists"))) ||
                    (n==3 && (same(head,"countOf") || same(head,"atLeast")));
    bool recursive=n==1 && (same(head,"mu") || same(head,"nu"));
    bool binder=(quantified || recursive) && family_tag(s,args->children[n-1],"FAbs");
    CeAtom *value=ce_atom_new(a,CE_ATOM_LIST,(CeText){0},1+n+binder);
    if (guest) value->items[0]=ce_atom_new(a,CE_ATOM_TEXT,family_token(s,term->children[0]),0);
    else value->items[0]=law_symbol(a,head);
    size_t at=1;
    for (size_t j=0;j<n;++j) {
        CeTree *arg=args->children[j];
        CeAtom *part;
        if (family_tag(s,arg,"FAbs")) {
            bool binding=binder && j+1==n;
            CeText key=arg->children[0]->spelling;
            CeAtom *name=law_symbol(a,ce_format(a,"_local%zu",s->variables++));
            CeAtom *reference=name;
            if (binding && quantified) {
                reference=law_call(a,"var",1);
                reference->items[1]=name;
            }
            LawBinding here={key,reference,locals};
            CeAtom *body=law_value(s,arg->children[1],env,&here,depth+1);
            if (!body) return NULL;
            if (binding) {
                if (recursive) value->items[at++]=name;
                else {
                    value->items[at]=value->items[at-1];
                    value->items[at-1]=name;
                    ++at;
                }
                part=body;
            } else {
                part=law_call(a,"lam",2);
                part->items[1]=name;
                part->items[2]=body;
            }
        } else part=law_value(s,arg,env,locals,depth+1);
        if (!part) return NULL;
        value->items[at++]=part;
    }
    return value;
}

/* A law is local to the selected presentation. A similarly named query
 * at a different stage cannot grant a fact here. */
static CeTree *law_source(LawSyntax *s, FamilyInquiry *query, FamilyName **env) {
    FamilyName *scope=query->env;
    CeTree *stage=family_definition(s,query->stage,&scope);
    if (!same(family_head(s,stage),"stage") || stage->children[1]->len!=1) return NULL;
    CeTree *name=family_definition(s,stage->children[1]->children[0],&scope);
    if (!family_tag(s,name,"FText") ||
        !ce_is(family_token(s,name->children[0]),s->language->guest.name)) return NULL;
    *env=query->env;
    CeTree *law=family_definition(s,query->body,env);
    if (!same(family_head(s,law),"law") || law->children[1]->len!=1) return NULL;
    return law->children[1]->children[0];
}

static CeAtom *authored_law(Graph *g, CeAtom *request) {
    if (request->len<3) return NULL;
    LawSyntax s={g->o,&g->arena,0};
    for (FamilyInquiry *q=g->o->guest.inquiries;q;q=q->next) {
        if (!same(q->family,atom_text(request->items[1])) || !same(q->name,atom_text(request->items[2]))) continue;
        FamilyName *env;
        CeTree *body=law_source(&s,q,&env);
        LawBinding *scope=NULL;
        size_t i=3;
        while (family_tag(&s,body,"FAbs")) {
            size_t k;
            if (i>=request->len || !natural(atom_text(request->items[i]),&k)) return NULL;
            LawBinding *b=ce_alloc(&g->arena,sizeof(*b));
            *b=(LawBinding){body->children[0]->spelling,request->items[i++],scope};
            scope=b;
            body=body->children[1];
        }
        return i==request->len ? law_value(&s,body,env,scope,0) : NULL;
    }
    return NULL;
}

void oslf_print_laws(Oslf *o, FILE *out) {
    LawSyntax s={o,&o->arena,0};
    bool first=true;
    for (FamilyInquiry *q=o->guest.inquiries;q;q=q->next) {
        FamilyName *env;
        CeTree *body=law_source(&s,q,&env);
        if (!body) continue;
        fputs(first?",\"laws\":[{":" ,{",out);
        first=false;
        fputs("\"family\":",out); oslf_json(out,q->family);
        fputs(",\"name\":",out); oslf_json(out,q->name);
        fputs(",\"parameters\":[",out);
        for (size_t i=0;family_tag(&s,body,"FAbs");++i) {
            if (i) fputc(',',out);
            oslf_json(out,(const char *)family_token(&s,body->children[0]).data);
            body=body->children[1];
        }
        fputs("]}",out);
    }
    if (!first) fputc(']',out);
}
