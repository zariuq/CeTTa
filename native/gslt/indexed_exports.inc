/* Earlier fields of a telescope and the local fields of a section
 * shadow global index constructors. The members of an inductive family
 * inherit its parameters but introduce their own indices. */
typedef struct { bool hidden; } IndexShadow;

/* An export can give a global exactly the spelling of a local name.
 * The exported occurrence retains its global identity in the new tree.
 * It will be quoted as a constructor in the emitted telescope. */
typedef struct GlobalReference {
    CeTree *token;
    struct GlobalReference *next;
} GlobalReference;

static bool exported_name(GsltReader *o, CeTree *token) {
    for (GlobalReference *p=o->globals;p;p=p->next) if (p->token==token) return true;
    return false;
}

static CeTree *export_global(GsltReader *o, CeTree *token, CeText spelling) {
    GlobalReference *p=ce_alloc(o->arena,sizeof(*p));
    p->token=ce_alloc(o->arena,sizeof(*p->token));
    *p->token=*token;
    p->token->spelling=spelling;
    p->next=o->globals;
    o->globals=p;
    return p->token;
}

static void index_shadows(GsltReader *o, CeTree *row, CeText from, IndexShadow *s) {
    if (tag(o,row,"OPSimple")) row=child(row,0);
    if (!tag(o,row,"IBinder") && !tag(o,row,"OPLocals")) return;
    s->hidden|=ce_equal(child(row,0)->spelling,from);
}

static CeTree *edit_index_refs(GsltReader *o, CeTree *row, CeText from, CeText to, IndexShadow scope) {
    if (!row->len) return row;
    if (tag(o,row,"ITName") && ce_equal(child(row,0)->spelling,from)) {
        if (scope.hidden && !exported_name(o,child(row,0))) return row;
        return changed_child(o,row,row,0,export_global(o,child(row,0),to));
    }
    bool family=tag(o,row,"IFamily");
    bool telescope=family || tag(o,row,"IConstructor") || tag(o,row,"ORow") ||
                   tag(o,row,"OPLocals") || tag(o,row,"JTelescope") || tag(o,row,"JTelescopeOutputs") ||
                   tag(o,row,"ITelescopeConclusion") || tag(o,row,"ITelescopeConditional");
    IndexShadow parameters=scope;
    CeTree *out=row;
    for (size_t i=0;i<row->len;++i) {
        if (family && i==4) scope=parameters;
        CeTree *p=child(row,i);
        CeTree *part=edit_index_refs(o,p,from,to,scope);
        if (!part || !(out=changed_child(o,row,out,i,part))) return NULL;
        index_shadows(o,p,from,&scope);
        if (telescope && (i==1 || (family && i==2))) {
            for (size_t k=0;k<p->len;++k) index_shadows(o,child(p,k),from,&scope);
            if (i==1) parameters=scope;
        }
    }
    return out;
}

static CeTree *indexed_member(GsltReader *o, CeTree *block, Constructor *c) {
    if (!tag(o,block,"BInductives") || c->sort_code ||
        (c->telescope && (c->telescope->family || c->telescope->result->form!=INDEX_HEAD ||
                          c->telescope->result->count))) return NULL;
    CeTree *families=child(block,0);
    for (size_t i=0;i<families->len;++i) {
        CeTree *row=child(families,i);
        if (child(row,1)->len || child(row,2)->len) continue;
        CeTree *members=child(row,4);
        for (size_t k=0;k<members->len;++k) {
            CeTree *member=child(members,k);
            if (same(name_of(o,child(member,0)),c->name)) return member;
        }
    }
    return NULL;
}
