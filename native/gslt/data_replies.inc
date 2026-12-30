/* Some reader declarations have a single operation returning a closed
 * data tree. The admitted triples of sort, operation and root label
 * come from the source reader. Each label has one ordinary constructor
 * with a vector of children, preserving order, arity and repetitions. */
static bool data_protocol(GsltReader *o, const char *sort, const char *request, const char *reply) {
    CeAtom *decl=NULL;
    CeText source={(unsigned char *)profile_signatures,sizeof(profile_signatures)-1};
    if (!ce_atom_read(o->arena,source,&decl,o->error)) return false;
    if (decl->len!=3 || !ce_is(decl->items[0]->text,"=") || decl->items[1]->len!=1 ||
        !ce_is(decl->items[1]->items[0]->text,"profile:data-signatures") || !decl->items[2]->len)
        return ce_error(o->error,0,"expected the reader profile signatures");
    const CeAtom *rows=decl->items[2];
    bool found=false;
    for (size_t i=0;i<rows->len;++i) {
        const CeAtom *row=rows->items[i];
        if (row->len!=3 || row->items[0]->kind!=CE_ATOM_TEXT ||
            row->items[1]->kind!=CE_ATOM_TEXT || row->items[2]->kind!=CE_ATOM_TEXT)
            return ce_error(o->error,row->offset,"expected a sort, request and reply");
        if (ce_is(row->items[0]->text,sort) && ce_is(row->items[1]->text,request) &&
            reply && ce_is(row->items[2]->text,reply)) found=true;
    }
    return found;
}

typedef struct DataLabel {
    const char *name;
    CeTree *source;
    struct DataLabel *next;
} DataLabel;

static CeTree *data_reply(GsltReader *o, CeTree *p, const char *request, DataLabel **labels) {
    if (!call_pattern(o,p)) {
        ce_error(o->error,p->offset,"a profile reply must be a closed data tree");
        return NULL;
    }
    const char *name=name_of(o,child(p,0));
    if (!name) return NULL;
    if (same(name,request)) {
        ce_error(o->error,p->offset,"a profile reply contains its request");
        return NULL;
    }
    DataLabel **tail=labels;
    while (*tail && !same((*tail)->name,name)) tail=&(*tail)->next;
    if (!*tail) {
        *tail=ce_alloc(o->arena,sizeof(**tail));
        **tail=(DataLabel){name,p,NULL};
    }
    CeTree *args=p->len==2?child(p,1):NULL;
    size_t n=args?args->len:0;
    CeTree *call=clause_form(o,p,"PCall",2), *arg=clause_form(o,p,"CArg",1);
    CeTree *vec=clause_form(o,p,n?"PVec":"PVecEmpty",n?1:0);
    if (!call || !arg || !vec) return NULL;
    child(call,0)=clause_token(o,p,quote(o->arena,name));
    child(call,1)=list_of(o,p,1);
    child(child(call,1),0)=arg;
    child(arg,0)=vec;
    if (n) child(vec,0)=list_of(o,p,n);
    for (size_t i=0;i<n;++i) {
        CeTree *at=child(child(args,i),0);
        CeTree *member=clause_form(o,at,"EElem",1);
        if (!member || !(child(member,0)=data_reply(o,at,request,labels))) return NULL;
        child(child(vec,0),i)=member;
    }
    return call;
}

static CeTree *data_constructor(GsltReader *o, DataLabel *key, CeTree *sort) {
    CeTree *p=key->source;
    CeTree *row=clause_form(o,p,"TDeclCoreMod",5), *field=clause_form(o,p,"TPSimple",2);
    CeTree *type=clause_form(o,p,"TyColl",2), *element=clause_form(o,p,"TyBase",1);
    CeTree *bare=clause_form(o,p,"MWord",1);
    if (!row || !field || !type || !element || !bare) return NULL;
    child(element,0)=sort;
    child(type,0)=clause_token(o,p,collection_type(VECTOR));
    child(type,1)=element;
    child(field,0)=clause_token(o,p,"children");
    child(field,1)=type;
    child(bare,0)=clause_token(o,p,"bare");
    child(row,0)=clause_token(o,p,quote(o->arena,key->name));
    child(row,1)=list_of(o,p,1);
    child(child(row,1),0)=field;
    child(row,2)=list_of(o,p,0);
    child(row,3)=sort;
    child(row,4)=list_of(o,p,1);
    child(child(row,4),0)=bare;
    return row;
}

static bool expand_data_reply(GsltReader *o, ModuleValue *body) {
    if (body->count!=3) return true;
    CeTree *sorts=body->blocks[0], *terms=body->blocks[1], *rules=body->blocks[2];
    if (!tag(o,sorts,"BTypes") || !tag(o,terms,"BTerms") || !tag(o,rules,"BRewrites") ||
        child(sorts,0)->len!=1 || child(terms,0)->len!=1 || child(rules,0)->len!=1) return true;
    CeTree *sort=child(child(sorts,0),0), *get=child(child(terms,0),0), *send=child(child(rules,0),0);
    if (!tag(o,sort,"SRow") || (!tag(o,get,"TDecl") && !tag(o,get,"TDeclCore")) ||
        child(get,1)->len) return true;
    if (tag(o,send,"RwPlain")) {
        CeTree *names=child(send,0);
        if (names->len!=1 || (!tag(o,child(names,0),"CName") && !tag(o,child(names,0),"CQuoted"))) return true;
    } else if ((!tag(o,send,"RwCore") && !tag(o,send,"RwNamedCore")) || child(send,1)->len) return true;
    CeTree *given=child(send,send->len-2), *value=child(send,send->len-1);
    if (!call_pattern(o,given) || (given->len==2 && child(given,1)->len) || !call_pattern(o,value)) return true;
    const char *kind=name_of(o,child(sort,0)), *request=name_of(o,child(get,0));
    if (!kind || !request) return false;
    if (!same(kind,name_of(o,child(get,3))) || !same(request,name_of(o,child(given,0))) ||
        !data_protocol(o,kind,request,name_of(o,child(value,0)))) return !o->error->message[0];
    DataLabel *labels=NULL;
    CeTree *reply=data_reply(o,value,request,&labels);
    if (!reply) return false;
    size_t n=1;
    for (DataLabel *p=labels;p;p=p->next) ++n;
    CeTree *decls=list_of(o,terms,n);
    child(decls,0)=get;
    n=1;
    for (DataLabel *p=labels;p;p=p->next)
        if (!(child(decls,n++)=data_constructor(o,p,child(sort,0)))) return false;
    CeTree *rows=list_of(o,rules,1);
    child(rows,0)=changed_child(o,send,send,send->len-1,reply);
    body->blocks[1]=changed_child(o,terms,terms,0,decls);
    body->blocks[2]=changed_child(o,rules,rules,0,rows);
    return true;
}
