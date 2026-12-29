/* A bracketed judgment port may be passed through a whole inference.
 * The input is shared by all its requests. A producing premise can
 * determine the output only if the conclusion returns it and no later
 * request would have to choose between the old and new values. */
typedef struct Transfer {
    Slot slot;
    const char *before, *after;
    bool omitted, written, returned;
    struct Transfer *next;
} Transfer;

static Transfer *transfer_for(Frame *f, Transfer **parts, Slot slot) {
    for (Transfer *s=*parts;s;s=s->next) if (same_slot(s->slot,slot)) return s;
    Transfer *s=ce_alloc(f->o->arena,sizeof(*s));
    *s=(Transfer){.slot=slot,.next=*parts};
    *parts=s;
    return s;
}

static CeTree *inserted_variable(GsltReader *o, CeTree *where, const char *name) {
    CeTree *var=clause_form(o,where,"PVar",1), *arg=clause_form(o,where,"CArg",1);
    if (!var || !arg) return NULL;
    child(var,0)=clause_token(o,where,name);
    child(arg,0)=var;
    return arg;
}

/* Signed and prefix guards share the same reading, including the
 * arity and absence checks. The declaring tree remains unchanged. */
static CeTree *read_signs(GsltReader *o, Theory *t, CeTree *p) {
    bool absent=tag(o,p,"PrAbsentSigned");
    if (!absent && !tag(o,p,"PrSigned")) {
        CeTree *out=p;
        for (size_t i=0;i<p->len;++i) {
            CeTree *arg=read_signs(o,t,child(p,i));
            if (!arg || !(out=changed_child(o,p,out,i,arg))) return NULL;
        }
        return out;
    }
    CeTree *call=child(p,p->len-1);
    size_t n=call->len-1;
    Judgment *j=signed_meaning(t->signs,sign_text(o,child(call,1)),n);
    if (!j || (absent && j->telescope)) return NULL;
    size_t supplied=absent?j->inputs:n;
    CeTree *out=clause_form(o,p,absent?"PrAbsent":"PrNamedQuery",absent?3:2);
    if (!out) return NULL;
    CeTree *args=ce_alloc(o->arena,sizeof(*args));
    *args=(CeTree){.production=-2,.len=supplied,.offset=call->offset,
                   .children=ce_alloc(o->arena,supplied*sizeof(*args->children))};
    for (size_t i=0;i<n;++i) {
        CeTree *arg=child(call,i?i+1:0);
        if (i>=supplied) {
            if (!tag(o,arg,"PVar") || !ce_is(child(arg,0)->spelling,"_")) return NULL;
        } else {
            if (!(child(args,i)=clause_form(o,arg,"CArg",1))) return NULL;
            child(child(args,i),0)=arg;
        }
    }
    if (absent) child(out,0)=child(p,0);
    child(out,out->len-2)=clause_token(o,call,j->name);
    child(out,out->len-1)=args;
    return out;
}

static CeTree *transfer_calls(Frame *f, CeTree *p, Transfer **parts, bool negative, bool conclusion, bool fill) {
    GsltReader *o=f->o;
    if (!tag(o,p,"JApply")) {
        CeTree *updated=p;
        bool absent=tag(o,p,"JPAbsent");
        for (size_t i=0;i<p->len;++i) {
            CeTree *part=transfer_calls(f,child(p,i),parts,absent,conclusion,fill);
            if (!part || !(updated=changed_child(o,p,updated,i,part))) return NULL;
        }
        return updated;
    }
    Judgment *j=judgment(f->theory,name_of(o,child(p,0)));
    if (!j || j->telescope) return p;
    size_t n=negative?j->inputs:j->arity, count=0;
    for (size_t i=0;i<n;++i) if (j->ports[i].name) ++count;
    if (!count) return p;
    CeTree *args=child(p,1);
    bool omit=args->len==n-count;
    if (!omit && args->len!=n) return NULL;
    CeTree *filled=NULL;
    if (fill) {
        if (!omit) return p;
        filled=ce_alloc(o->arena,sizeof(*filled));
        *filled=*args;
        filled->len=n;
        filled->children=ce_alloc(o->arena,n*sizeof(*filled->children));
    }
    size_t given=0;
    for (size_t i=0;i<n;++i) {
        Slot slot=j->ports[i];
        if (!slot.name) {
            if (fill) child(filled,i)=child(args,given++);
            continue;
        }
        Transfer *s=transfer_for(f,parts,slot);
        bool input=i<j->inputs;
        if (fill) {
            const char *key=input || !s->after?s->before:s->after;
            if (!(child(filled,i)=inserted_variable(o,p,key))) return NULL;
        } else if (!omit) s->written=true;
        else {
            s->omitted=true;
            if (conclusion) {
                if (input && !s->before) s->before=slot.name;
                if (!input) s->returned=true;
            } else {
                if (s->after) {
                    ce_error(o->error,p->offset,"a later premise must explicitly name the updated argument in %s",f->rule);
                    return NULL;
                }
                if (!input) s->after=slot.name;
            }
        }
    }
    return fill?changed_child(o,p,p,1,filled):p;
}

static CeTree *pass_arguments(Frame *f, CeTree *row, CeTree *ps) {
    if (!f->theory->handed) return row;
    Transfer *parts=NULL;
    CeTree *goal=child(row,row->len-1);
    if (!transfer_calls(f,goal,&parts,false,true,false) ||
        (ps && !transfer_calls(f,ps,&parts,false,false,false))) return NULL;
    for (Transfer *s=parts;s;s=s->next) if (s->omitted) {
        if (!s->before || (s->after && !s->returned) || s->written ||
            lookup(f,s->before) || uses_name(f->o,row,s->before) || constructor(f->theory,s->before) ||
            (s->after && (lookup(f,s->after) || uses_name(f->o,row,s->after) || constructor(f->theory,s->after)))) {
            ce_error(f->o->error,row->offset,"incompatible explicit and omitted judgment arguments in %s",f->rule);
            return NULL;
        }
    }
    return parts?transfer_calls(f,row,&parts,false,false,true):row;
}

/* Optional notation must surround exactly those fields whose types
 * are bracketed. Only ordinary prefix calls need to be expanded here. */
static bool optional_ports(GsltReader *o, Judgment *j, CeTree *words, bool optional, size_t *field) {
    for (size_t i=0;i<words->len;++i) {
        CeTree *w=child(words,i);
        if (tag(o,w,"JOptional")) {
            if (optional || !optional_ports(o,j,child(w,0),true,field)) return false;
        } else if (tag(o,w,"JNamed") || tag(o,w,"JPlace")) {
            if (*field>=j->arity || !!j->ports[*field].name!=optional) return false;
            ++*field;
        } else if (!tag(o,w,"JWord") && !tag(o,w,"JColon")) return false;
    }
    return true;
}
