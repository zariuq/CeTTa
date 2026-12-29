/* Instantiating a spelling rewrites the declaration and its uses as one
 * persistent value. Source blocks remain available to the other legs of
 * a join. Only operation positions move. A binder is one field, carrying
 * its whole telescope and all occurrences of its local names. */
static bool read_signature(GsltReader *, Theory *, const ModuleValue *);
static bool read_body(GsltReader *, Theory *, ModuleValue *, bool);
typedef struct Fold Fold;

typedef struct {
    Constructor *source, *target;
    CeTree *from, *to;
    size_t *field;
    Fold *fold;
} Replacement;

static CeTree *changed_child(GsltReader *o, CeTree *original, CeTree *value, size_t i, CeTree *part) {
    if (!part || !value) return NULL;
    if (part==child(value,i)) return value;
    if (value==original) {
        value=ce_alloc(o->arena,sizeof(*value));
        *value=*original;
        size_t bytes=value->len*sizeof(*value->children);
        value->children=ce_alloc(o->arena,bytes);
        memcpy(value->children,original->children,bytes);
    }
    child(value,i)=part;
    return value;
}

#include "indexed_exports.inc"
#include "fold.inc"

static CeTree *new_spelling(GsltReader *o, CeTree *old, const char *name) {
    CeTree *value=ce_alloc(o->arena,sizeof(*value));
    *value=*old;
    bool quoted=old->spelling.len && old->spelling.data[0]=='"';
    value->spelling=ce_cstr(o->arena,quoted?gslt_quoted_label(o->arena,name):name);
    return value;
}

static bool in_binder(GsltReader *o, CeTree *x, const char *key) {
    if (tag(o,x,"PBinder")) return ce_is(child(x,0)->spelling,key);
    if (tag(o,x,"PrForAll")) return ce_is(child(x,1)->spelling,key);
    if (tag(o,x,"PMulti")) {
        CeTree *scope=child(x,0);
        for (size_t i=0;i<scope->len;++i) if (ce_is(child(scope,i)->spelling,key)) return true;
    }
    return false;
}

static CeTree *replace_use(GsltReader *o, Replacement *map, CeTree *p, bool bound) {
    if (p==map->from) return map->to;
    if (!p->len) return p;
    const char *old=map->source->name, *name=map->target->name;
    CeTree *out=p;
    bool literal=tag(o,p,"PConst") || tag(o,p,"PCall") || tag(o,p,"PApp") || tag(o,p,"PAppQuoted");
    bool variable=tag(o,p,"PVar") && !bound && !map->source->arity;
    bool moved=(literal || variable) && same(name_of(o,child(p,0)),old);
    if (moved) {
        size_t arity=p->len>1?child(p,1)->len:0;
        if (arity!=map->source->arity) {
            ce_error(o->error,p->offset,"replacement of %s has a mismatched occurrence",old);
            return NULL;
        }
        out=changed_child(o,p,out,0,new_spelling(o,child(p,0),name));
        if (arity) {
            CeTree *args=child(p,1), *order=args;
            for (size_t i=0;i<arity;++i) {
                CeTree *argument=replace_use(o,map,child(args,map->fold?i:map->field[i]),bound);
                order=changed_child(o,args,order,i,argument);
                if (!order) return NULL;
            }
            if (map->fold) return pack_operands(o,p,order,map);
            out=changed_child(o,p,out,1,order);
        }
        return out;
    }
    if (tag(o,p,"PName") || tag(o,p,"PCore")) {
        bool wrapped=tag(o,p,"PName");
        CeTree *word=child(p,0), *token=wrapped?child(word,0):word;
        if (same(name_of(o,token),old)) {
            CeTree *label=new_spelling(o,token,name);
            if (wrapped) label=changed_child(o,word,word,0,label);
            return changed_child(o,p,out,0,label);
        }
    }
    if (tag(o,p,"TDeclModUnit") || tag(o,p,"TDeclCoreModUnit")) {
        CeTree *unit=child(p,p->len-1);
        if (same(name_of(o,unit),old))
            out=changed_child(o,p,out,p->len-1,new_spelling(o,unit,name));
    }
    bool shadow=bound || in_binder(o,p,old);
    for (size_t i=0;i<p->len;++i) {
        CeTree *part=child(out,i);
        if (!part->len) continue;
        CeTree *next=replace_use(o,map,part,shadow);
        out=changed_child(o,p,out,i,next);
        if (!out) return NULL;
    }
    return out;
}

/* Resolve a field permutation before editing the source. In the positional
 * form the numbers count source fields from zero. The two sides can give
 * them entirely different names. */
static bool replacement_fields(GsltReader *o, CeTree *row, Replacement *r) {
    Constructor *x=r->source, *y=r->target;
    if (!same(x->sort,y->sort) || x->arity!=y->arity ||
        x->kind!=y->kind || x->flatten!=y->flatten || !!x->wrapped!=!!y->wrapped ||
        (x->wrapped && x->wrapped->kind!=y->wrapped->kind) ||
        ((x->unit || y->unit) && !same(x->unit,y->unit)))
        return ce_error(o->error,row->offset,"replacement requires the same result and field algebra");
    bool positional=tag(o,row,"RPermute");
    if (positional && (!same(name_of(o,child(row,2)),x->sort) || child(row,0)->len!=x->arity))
        return ce_error(o->error,row->offset,"wrong source type or number of positions");
    r->field=ce_alloc(o->arena,x->arity*sizeof(size_t));
    for (size_t i=0;i<x->arity;++i) {
        size_t k=0;
        if (positional) {
            const char *s=name_of(o,child(child(row,0),i));
            if (!s || strspn(s,"0123456789")!=strlen(s)) return false;
            k=strtoul(s,NULL,10);
        } else while (k<x->arity && !same(x->args[k].name,y->args[i].name)) ++k;
        if (k>=x->arity || !same_slot(x->args[k],y->args[i]))
            return ce_error(o->error,row->offset,"replacement changes or loses a typed argument");
        for (size_t j=0;j<i;++j) if (r->field[j]==k)
            return ce_error(o->error,row->offset,"a replacement must use each argument exactly once");
        r->field[i]=k;
    }
    return true;
}

static bool replace_one(GsltReader *o, ModuleValue *v, size_t stop, CeTree *row) {
    bool positional=tag(o,row,"RPermute");
    CeTree *token=child(row,positional?1:0);
    if (positional) {
        if (tag(o,token,"PName")) token=child(token,0);
        token=child(token,0);
    }
    const char *name=name_of(o,token);
    ModuleValue prefix=*v;
    prefix.count=stop;
    Theory before={0};
    if (!name || !read_signature(o,&before,&prefix)) return false;
    Constructor *old=constructor(&before,name);
    if (!old || old->introduced>=stop)
        return ce_error(o->error,row->offset,"missing source of replacement %s",name);
    CeTree *block=v->blocks[old->introduced], *from=NULL;
    if (tag(o,block,"BTerms")) {
        CeTree *terms=child(block,0);
        for (size_t j=0;j<terms->len;++j) {
            CeTree *candidate=child(terms,j);
            if ((long_constructor(o,candidate) || line_constructor(o,candidate)) &&
                same(name_of(o,child(candidate,0)),name)) from=candidate;
        }
    }
    if (!from) from=indexed_member(o,block,old);
    if (!from) return ce_error(o->error,row->offset,"replacement needs a single source declaration");
    CeTree *next=child(row,row->len-1);
    if (!long_constructor(o,next) && !line_constructor(o,next))
        return ce_error(o->error,next->offset,"expected a single replacement declaration");
    Theory after={.sorts=before.sorts,.nsorts=before.nsorts,.levels=before.levels,
                  .terms=ce_alloc(o->arena,sizeof(Constructor))};
    if (!declaration(o,&after,next) || after.nterms!=1) return false;
    Constructor *taken=constructor(&before,after.terms->name);
    if (taken && taken!=old) return ce_error(o->error,next->offset,"occupied replacement label");
    Replacement map={.source=old,.target=after.terms,.from=from,.to=next};
    if (!positional && old->arity==2 && (map.target->element || map.target->wrapped)) {
        if (!prepare_fold(o,&prefix,&map)) return false;
    } else if (!replacement_fields(o,row,&map)) return false;
    for (size_t i=0;i<stop;++i) {
        if (tag(o,v->blocks[i],"BReplacements")) continue;
        CeTree *kept=retained_equations(o,map.fold,v->blocks[i]);
        v->blocks[i]=replace_use(o,&map,kept,false);
        if (!v->blocks[i]) return false;
        if (tag(o,block,"BInductives") && !same(name,map.target->name)) {
            v->blocks[i]=edit_index_refs(o,v->blocks[i],ce_cstr(o->arena,name),
                                          ce_cstr(o->arena,map.target->name),(IndexShadow){0});
            if (!v->blocks[i]) return false;
        }
    }
    return true;
}
