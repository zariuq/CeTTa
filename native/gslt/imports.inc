/* Modules are immutable within a load. Qualifiers refer to their
 * declaring file. Arguments and let bindings retain their origins. */
typedef struct Source {
    struct Source *next;
    const char *path;
    CeTree *root;
    struct Source **imports;
    bool visiting;
} Source;

/* A catalog of texts is closed. Logical paths resolve relatively as
 * they do in files, without probing the file system for missing names. */
typedef struct {
    Source *loaded;
    const CettaGsltSource *sources;
    CeTree *root;
    CettaGsltLibrary library;
    const char **names;
    size_t count;
} Catalog;

static const char *logical_name(GsltReader *o, const char *file) {
    if (!file || !*file || file[0]=='/') return NULL;
    char *result=ce_format(o->arena,"%s",file);
    size_t used=0;
    for (const char *p=file;*p;) {
        const char *end=p+strcspn(p,"/");
        size_t n=(size_t)(end-p);
        if (n==2 && !strncmp(p,"..",2)) {
            if (!used) return NULL;
            while (used && result[used-1]!='/') --used;
            if (used) --used;
        } else if (n && !(n==1 && *p=='.')) {
            if (used) result[used++]='/';
            memcpy(result+used,p,n);
            used+=n;
        }
        p=*end?end+1:end;
    }
    result[used]=0;
    return used?result:NULL;
}

static bool library_names(GsltReader *o, CettaGsltLibrary library) {
    if (library.count && (!library.directories || library.count>SIZE_MAX/sizeof(*library.directories)))
        return ce_error(o->error,0,"missing library directories");
    for (size_t i=0;i<library.count;++i)
        if (!library.directories[i] || !*library.directories[i])
            return ce_error(o->error,0,"empty library directory");
    return true;
}

static bool index_sources(GsltReader *o, Catalog *catalog) {
    catalog->names=ce_alloc(o->arena,catalog->count*sizeof(*catalog->names));
    for (size_t i=0;i<catalog->count;++i) {
        const CettaGsltSource *item=catalog->sources+i;
        const char *name=logical_name(o,item->name);
        if (!name || !item->bytes || memchr(item->bytes,0,item->length))
            return ce_error(o->error,0,"invalid module name or source text");
        for (size_t j=0;j<i;++j) if (same(name,catalog->names[j]))
            return ce_error(o->error,0,"duplicate module name %s",name);
        catalog->names[i]=name;
    }
    return true;
}

static const char *resolve_document(GsltReader *o, Catalog *catalog, const char *path,
                                    const CettaGsltSource **item) {
    if (catalog->sources) {
        const char *name=logical_name(o,path);
        if (!name) return NULL;
        for (size_t i=0;i<catalog->count;++i) if (same(name,catalog->names[i])) {
            *item=catalog->sources+i;
            return catalog->names[i];
        }
        return NULL;
    }
    char *canonical=realpath(path,NULL);
    if (!canonical) return NULL;
    const char *result=ce_format(o->arena,"%s",canonical);
    free(canonical);
    return result;
}

/* Attached blocks live in their declaring module, outside the theory.
 * The grammar admits identifiers at keyword positions so guest syntax
 * can reuse those words. Check those positions even when no strategy
 * is selected. Field resolution and evaluation belong to selection. */
static bool strategy_word(GsltReader *o, CeTree *item, const char *word) {
    return ce_is(item->spelling,word) ||
           ce_error(o->error,item->offset,"expected %s in Strategy declaration",word);
}

static bool control_fields(GsltReader *o, CeTree *fields) {
    for (size_t i=0;i<fields->len;++i) {
        CeTree *m=child(fields,i);
        if ((tag(o,m,"LocalRequired") || tag(o,m,"LocalGuard")) &&
            !strategy_word(o,child(m,0),"Value")) return false;
    }
    return true;
}

static bool control_entries(GsltReader *o, CeTree *entries, bool questions) {
    bool fallback=false;
    for (size_t i=0;i<entries->len;++i) {
        CeTree *entry=child(entries,i);
        bool star=tag(o,entry,"FallbackWord");
        if (star && !questions) {
            if (fallback) return ce_error(o->error,entry->offset,"a Strategy may have only one fallback word");
            fallback=true;
        }
        CeTree *items=child(entry,star?0:1);
        for (size_t j=0;j<items->len;++j) {
            CeTree *p=child(items,j);
            if (questions) {
                if (tag(o,p,"FallbackSimple") || tag(o,p,"WordUnits") ||
                    (tag(o,p,"WordVisit") && tag(o,child(p,0),"PlainVisit"))) continue;
                return ce_error(o->error,p->offset,"a Strategy for questions requires plain words or units");
            }
            if (star) {
                bool demand=ce_is(child(p,0)->spelling,"demanded");
                if (tag(o,p,"FallbackSimple") && (demand || ce_is(child(p,0)->spelling,"root"))) continue;
                if (tag(o,p,"FallbackRetry") && demand && ce_is(child(p,1)->spelling,"root")) continue;
                return ce_error(o->error,p->offset,"expected root, demanded or demanded(root)");
            }
            if (tag(o,p,"WordUnits"))
                return ce_error(o->error,p->offset,"only a Strategy for questions counts units");
            if (tag(o,p,"WordGuard")) {
                CeTree *test=child(p,1);
                if (!ce_is(test->spelling,"when") && !ce_is(test->spelling,"unless"))
                    return ce_error(o->error,test->offset,"expected when or unless in a Strategy guard");
                if (!strategy_word(o,child(p,3),"is")) return false;
            }
        }
    }
    return true;
}

static bool check_strategy(GsltReader *o, CeTree *s) {
    if (!strategy_word(o,child(s,0),"Strategy") || !strategy_word(o,child(s,2),"for")) return false;
    if (tag(o,s,"NormalWords")) return control_entries(o,child(s,4),false);
    if (tag(o,s,"NumberWords")) {
        if (!strategy_word(o,child(s,4),"Given") || !strategy_word(o,child(s,6),"Digits") ||
            !strategy_word(o,child(s,8),"Arithmetic")) return false;
        CeTree *rows=child(s,9);
        for (size_t i=0;i<rows->len;++i)
            if (!strategy_word(o,child(child(rows,i),2),"by")) return false;
        return control_entries(o,child(s,10),true);
    }
    if (tag(o,s,"ValuedWords") && ce_is(child(s,4)->spelling,"Given"))
        return control_entries(o,child(s,6),true);
    if (!strategy_word(o,child(s,4),"Value")) return false;
    CeTree *values=child(s,5);
    for (size_t i=0;i<values->len;++i) {
        CeTree *v=child(values,i);
        if (tag(o,v,"HeadValue") && !control_fields(o,child(v,1))) return false;
    }
    if (tag(o,s,"ValuedWords")) return control_entries(o,child(s,6),false);
    CeTree *kind=child(s,6), *directives=child(s,7);
    bool focus=ce_is(kind->spelling,"Focus");
    if (!focus && !ce_is(kind->spelling,"Eval"))
        return ce_error(o->error,kind->offset,"expected Eval or Focus in Strategy declaration");
    for (size_t i=0;i<directives->len;++i) {
        CeTree *d=child(directives,i);
        if (!tag(o,d,focus?"Context":"LocalSeq"))
            return ce_error(o->error,d->offset,"Strategy directive outside its section");
        if (focus ? !control_fields(o,child(d,1)) : !strategy_word(o,child(d,0),"seq")) return false;
    }
    return true;
}

static bool check_module(GsltReader *o, CeTree *root) {
    if (tag(o,root,"MFile")) return true;
    if (!tag(o,root,"MFileAttached"))
        return ce_error(o->error,root->offset,"expected a theory module");
    if (!check_strategy(o,child(root,3))) return false;
    CeTree *rest=child(root,4);
    for (size_t i=0;i<rest->len;++i) if (!check_strategy(o,child(rest,i))) return false;
    return true;
}

static bool notation_source(GsltReader *, CeText, CeTree **);

static Source *load_source(GsltReader *o, Catalog *catalog, const char *path, const char *relative, size_t depth) {
    if (depth>256) { ce_error(o->error,0,"import depth exceeded"); return NULL; }
    const CettaGsltSource *item=NULL;
    const char *name=resolve_document(o,catalog,path,&item);
    /* A present but ill-formed page owns its name. Parsing happens
     * only after resolution and cannot trigger a second lookup. */
    if (!name && relative && *relative!='/') {
        for (size_t i=0;!name && i<catalog->library.count;++i) {
            const char *dir=catalog->library.directories[i];
            name=resolve_document(o,catalog,ce_format(o->arena,"%s/%s",dir,relative),&item);
        }
    }
    if (!name) {
        ce_error(o->error,0,catalog->sources?"module %s was not supplied":"cannot resolve module %s",path);
        return NULL;
    }
    for (Source *s=catalog->loaded;s;s=s->next) if (same(s->path,name)) {
        if (!s->visiting) return s;
        ce_error(o->error,0,"cyclic module import");
        return NULL;
    }
    Source *s=ce_alloc(o->arena,sizeof(*s));
    s->path=name;
    if (!depth && catalog->root) s->root=catalog->root;
    else {
        CeText text;
        if (item) text=ce_text(o->arena,(const unsigned char *)item->bytes,item->length);
        else if (!ce_read_file(o->arena,s->path,&text,o->error)) return NULL;
        if (!parse(o,text,&s->root) && !notation_source(o,text,&s->root)) return NULL;
    }
    if (!check_module(o,s->root)) return NULL;
    s->next=catalog->loaded;
    catalog->loaded=s;
    s->visiting=true;
    CeTree *refs=child(s->root,0);
    s->imports=ce_alloc(o->arena,refs->len*sizeof(*s->imports));
    for (size_t i=0;i<refs->len;++i) {
        CeTree *ref=child(refs,i);
        for (size_t j=0;j<i;++j) if (ce_tree_equal(o->grammar,child(ref,1),child(child(refs,j),1))) {
            ce_error(o->error,ref->offset,"duplicate import qualifier");
            return NULL;
        }
        const char *file=name_of(o,child(ref,0));
        if (!file) return NULL;
        const char *slash=strrchr(s->path,'/');
        const char *local=file[0]!='/' && slash?
            ce_format(o->arena,"%.*s/%s",(int)(slash-s->path),s->path,file):file;
        if (!(s->imports[i]=load_source(o,catalog,local,file,depth+1))) return NULL;
    }
    s->visiting=false;
    return s;
}

static const char *path_text(GsltReader *o, CeTree *p) {
    const char *first=name_of(o,child(p,0));
    if (tag(o,p,"MPathOne")) return first;
    return ce_format(o->arena,"%s.%s",first,path_text(o,child(p,1)));
}

/* Attached words are scoped to the selected presentation. Importing
 * another theory's declarations does not grant its issuer. */
static bool strategy_target(GsltReader *o, CeTree *path, const char *selected) {
    CeTree *parts=child(path,0);
    for (size_t i=0;i<parts->len;++i) {
        const char *part=name_of(o,child(child(parts,i),0));
        const char *dot=strchr(selected,'.');
        size_t n=dot ? (size_t)(dot-selected) : strlen(selected);
        if (!part || strlen(part)!=n || strncmp(part,selected,n)) return false;
        if (!dot) return i+1==parts->len;
        selected=dot+1;
    }
    return false;
}

/* Given declares an input position and a single result. The ordinary
 * allocation law matcher still checks the binder, reservation, sorts
 * and every rule that uses the selected relation. */
static bool issuer(GsltReader *o, CeTree *given, CeTree *row) {
    CeTree *items=child(row,1);
    if (items->len!=1 || !tag(o,child(items,0),"WordVisit") ||
        !tag(o,child(child(items,0),0),"PlainVisit"))
        return ce_error(o->error,row->offset,"expected one plain issue relation");
    CeTree *visit=child(child(items,0),0);
    const char *name=name_of(o,child(child(visit,0),0));
    if (!name) return false;
    bool found=false;
    for (size_t i=0;i<given->len;++i) {
        CeTree *head=child(given,i);
        if (!same(name,name_of(o,child(child(head,0),0)))) continue;
        CeTree *ports=tag(o,head,"HeadValue") ? child(head,1) : NULL;
        if (found || !ports || ports->len!=2 || !tag(o,child(ports,0),"LocalRequired") ||
            !tag(o,child(ports,1),"Wildcard"))
            return ce_error(o->error,head->offset,"issue requires one given world and one output");
        found=true;
    }
    if (!found) return ce_error(o->error,row->offset,"missing Given declaration for issue relation %s",name);
    if (o->allocate && !same(o->allocate,name))
        return ce_error(o->error,row->offset,"conflicting allocation relations");
    o->allocate=name;
    return true;
}

static bool read_strategies(GsltReader *o, CeTree *root, const char *selected) {
    if (!tag(o,root,"MFileAttached")) return true;
    CeTree *more=child(root,4);
    for (size_t i=0;i<=more->len;++i) {
        CeTree *b=i ? child(more,i-1) : child(root,3);
        if (!same(name_of(o,child(b,0)),"Strategy") || !same(name_of(o,child(b,2)),"for"))
            return ce_error(o->error,b->offset,"expected Strategy ... for ...");
        if (!tag(o,b,"ValuedWords") && !tag(o,b,"NumberWords")) continue;
        const char *kind=name_of(o,child(b,4));
        if (same(kind,"Value") && tag(o,b,"ValuedWords")) continue;
        if (!same(kind,"Given"))
            return ce_error(o->error,b->offset,"expected Given in question strategy");
        if (!strategy_target(o,child(b,3),selected)) continue;
        CeTree *rows=child(b,b->len-1);
        for (size_t j=0;j<rows->len;++j) {
            CeTree *row=child(rows,j);
            if (tag(o,row,"LocalWord") && same(name_of(o,child(child(row,0),0)),"issue") &&
                !issuer(o,child(b,5),row)) return false;
        }
    }
    return true;
}

static CeTree *resolve_theory(GsltReader *o, Source **at, const char *name, size_t depth) {
    if (depth>256) { ce_error(o->error,0,"cyclic or deep theory application"); return NULL; }
    Source *s=*at;
    const char *dot=strchr(name,'.');
    if (dot) {
        CeTree *imports=child(s->root,0);
        for (size_t i=0;i<imports->len;++i) {
            const char *q=name_of(o,child(child(imports,i),1));
            if (q && strlen(q)==(size_t)(dot-name) && !strncmp(name,q,strlen(q))) {
                *at=s->imports[i];
                return resolve_theory(o,at,dot+1,depth+1);
            }
        }
        ce_error(o->error,0,"unknown import qualifier");
        return NULL;
    }
    CeTree *decls=child(s->root,2), *decl=NULL;
    for (size_t i=0;i<decls->len;++i) {
        CeTree *candidate=child(decls,i);
        if (!same(name_of(o,child(candidate,0)),name)) continue;
        if (decl) { ce_error(o->error,candidate->offset,"duplicate theory"); return NULL; }
        decl=candidate;
    }
    if (!decl) { ce_error(o->error,0,"unknown theory value %s",name); return NULL; }
    return decl;
}

/* Family queries are clients of the theories. The ordinary entry
 * follows them, even on a page that declares just one theory. */
static CeTree *ordinary_entry(GsltReader *o, CeTree *root) {
    CeTree *first=child(root,root->len-1), *entry=first;
    while (tag(o,entry,"MFamilyEntry")) {
        if (!ce_is(child(entry,0)->spelling,"Family")) {
            ce_error(o->error,entry->offset,"expected Family");
            return NULL;
        }
        for (CeTree *p=first;p!=entry;p=child(p,3))
            if (ce_equal(child(p,1)->spelling,child(entry,1)->spelling)) {
                ce_error(o->error,entry->offset,"duplicate family");
                return NULL;
            }
        entry=child(entry,3);
    }
    return entry;
}

/* Each application owns fresh declaration blocks. Referencing a let
 * binding shares those blocks, so a diamond includes its base once.
 * Terms and binders inside the blocks remain the original trees. */
typedef struct BlockOrigin {
    CeTree *owner, *syntax;
    size_t instance;
    struct BlockOrigin **prefix;
    size_t before;
} BlockOrigin;

typedef struct {
    CeTree *where, **blocks, **instances;
    BlockOrigin **origins;
    size_t count, ninstances;
} ModuleValue;

typedef struct ModuleBinding {
    const char *name;
    ModuleValue *value;
    struct ModuleBinding *next;
} ModuleBinding;

typedef struct {
    Source *source;
    CeTree *owner;
    ModuleBinding *values;
    bool checking;
    size_t instance;
} ModuleScope;

static bool present(CeTree *const *items, size_t count, const CeTree *item) {
    for (size_t i=0;i<count;++i) if (items[i]==item) return true;
    return false;
}

static ModuleValue *module_value(GsltReader *o, CeTree *origin) {
    ModuleValue *v=ce_alloc(o->arena,sizeof(*v));
    v->where=origin;
    return v;
}

static ModuleValue *block_value(GsltReader *o, CeTree *body, ModuleScope scope) {
    ModuleValue *v=module_value(o,body);
    CeTree *rest=child(body,body->len-1);
    size_t n=0;
    for (size_t i=0;i<=rest->len;++i) {
        CeTree *b=i?child(rest,i-1):child(body,body->len-2);
        n+=tag(o,b,"BExports")?child(b,0)->len:1;
    }
    v->blocks=ce_alloc(o->arena,n*sizeof(*v->blocks));
    v->origins=ce_alloc(o->arena,n*sizeof(*v->origins));
    for (size_t i=0;i<=rest->len;++i) {
        CeTree *b=i?child(rest,i-1):child(body,body->len-2);
        bool exports=tag(o,b,"BExports");
        for (size_t j=0;j<(exports?child(b,0)->len:1);++j) {
            CeTree *block=ce_alloc(o->arena,sizeof(*block));
            *block=*b;
            if (exports) {
                CeTree *one=ce_alloc(o->arena,sizeof(*one));
                *one=*child(b,0);
                one->children+=j;
                one->len=1;
                block->children=ce_alloc(o->arena,sizeof(*block->children));
                child(block,0)=one;
            }
            BlockOrigin *origin=ce_alloc(o->arena,sizeof(*origin));
            *origin=(BlockOrigin){scope.owner,b,scope.instance,v->origins,v->count};
            v->origins[v->count]=origin;
            v->blocks[v->count++]=block;
        }
    }
    return v;
}

#include "replacements.inc"
#include "exports.inc"

static void include_blocks(CeTree **to, size_t *n, CeTree *const *from, size_t count) {
    for (size_t i=0;i<count;++i)
        if (!present(to,*n,from[i])) to[(*n)++]=from[i];
}

static ModuleValue *join_values(GsltReader *o, CeTree *expr, ModuleValue *first, ModuleValue *second) {
    ModuleValue *v=module_value(o,expr);
    v->blocks=ce_alloc(o->arena,(first->count+second->count)*sizeof(*v->blocks));
    v->origins=ce_alloc(o->arena,(first->count+second->count)*sizeof(*v->origins));
    ModuleValue *parts[]={first,second};
    for (size_t k=0;k<2;++k) for (size_t i=0;i<parts[k]->count;++i) {
        BlockOrigin *origin=parts[k]->origins[i];
        CeTree *block=parts[k]->blocks[i];
        size_t j=0;
        while (j<v->count && v->origins[j]!=origin) ++j;
        if (j==v->count) {
            v->origins[j]=origin;
            v->blocks[v->count++]=block;
        } else if (!ce_tree_equal(o->grammar,block,v->blocks[j])) {
            ce_error(o->error,expr->offset,"one shared declaration has two readings");
            return NULL;
        }
    }
    v->instances=ce_alloc(o->arena,(first->ninstances+second->ninstances)*sizeof(*v->instances));
    include_blocks(v->instances,&v->ninstances,first->instances,first->ninstances);
    include_blocks(v->instances,&v->ninstances,second->instances,second->ninstances);
    return v;
}

/* Syntactically identical clauses can resolve a name differently. For
 * example F(x) = x can mention a constructor in just one of the two
 * theories. Check all readings of this row in their own lexical scopes.
 * The declared projection retains guards and unused parameter domains. */
static bool same_readings(const Theory *required, const CeTree *row,
                          const Theory *supplied, const CeTree *other) {
    size_t i=0, j=0;
    for (;;) {
        while (i<required->nrules && required->rules[i].declaration!=row) ++i;
        while (j<supplied->nrules && supplied->rules[j].declaration!=other) ++j;
        if (i==required->nrules || j==supplied->nrules) {
            if (i!=required->nrules || j!=supplied->nrules) return false;
            break;
        }
        const Rule *x=required->rules+i++, *y=supplied->rules+j++;
        if (!same(x->text,y->text) || x->ndomains!=y->ndomains) return false;
        for (size_t k=0;k<x->ndomains;++k)
            if (!same(x->domains[k],y->domains[k])) return false;
    }
    i=j=0;
    for (;;) {
        while (i<required->ninferences && required->inferences[i].origin!=row) ++i;
        while (j<supplied->ninferences && supplied->inferences[j].origin!=other) ++j;
        if (i==required->ninferences || j==supplied->ninferences)
            return i==required->ninferences && j==supplied->ninferences;
        if (!same(required->inferences[i++].text,supplied->inferences[j++].text)) return false;
    }
}

/* Inductive declarations introduce their universe in read_signature.
 * The same sort satisfies a plain sort requirement before a join.
 * A user-specified carrier or family has its own declaration to check. */
static bool supplied_universe(GsltReader *o, CeTree *row, const ModuleValue *have) {
    if (!tag(o,row,"SRow") || !ce_is(child(row,0)->spelling,"Type")) return false;
    bool supplied=false;
    for (size_t i=0;i<have->count;++i) {
        CeTree *b=have->blocks[i];
        if (tag(o,b,"BInductives") && child(b,0)->len) supplied=true;
        if (!tag(o,b,"BTypes")) continue;
        CeTree *rows=child(b,0);
        for (size_t j=0;j<rows->len;++j)
            if (ce_is(child(child(rows,j),0)->spelling,"Type")) return false;
    }
    return supplied;
}

/* A different origin needs each required declaration, including the
 * domains, collection laws, guards and endpoints. Extra declarations
 * may still change observations in the resulting theory. */
static bool includes_interface(GsltReader *o, ModuleValue *need, const ModuleValue *have,
                               Instance *instance) {
    Obligation **next=instance?&instance->obligations:NULL;
    GsltReader reading={.arena=o->arena,.grammar=o->grammar,.error=o->error,.declared=true};
    Theory required={.name=instance?instance->required:"Interface"};
    Theory supplied={.name=instance && instance->argument?instance->argument:"Argument"};
    bool formed=false;
    for (size_t i=0;i<need->count;++i) {
        CeTree *block=need->blocks[i];
        bool clauses=tag(o,block,"BEquations") || tag(o,block,"BRewrites") || tag(o,block,"BInferences");
        if (!tag(o,block,"BTypes") && !tag(o,block,"BTerms") &&
            !clauses && !tag(o,block,"BJudgments") &&
            !tag(o,block,"BExports") && !tag(o,block,"BFormation") &&
            !tag(o,block,"BReplacements")) return false;
        if (clauses && !formed) {
            ModuleValue argument=*have;
            if (!read_body(&reading,&required,need,false) ||
                !read_body(&reading,&supplied,&argument,false)) return false;
            formed=true;
        }
        CeTree *rows=child(block,0);
        for (size_t j=0;j<rows->len;++j) {
            bool found=tag(o,block,"BTypes") && supplied_universe(o,child(rows,j),have);
            for (size_t k=0;k<have->count && !found;++k) {
                CeTree *other=have->blocks[k];
                if (block->production!=other->production) continue;
                CeTree *entries=child(other,0);
                for (size_t l=0;l<entries->len && !found;++l)
                    found=ce_tree_equal(o->grammar,child(rows,j),child(entries,l)) &&
                          (!clauses || same_readings(&required,child(rows,j),&supplied,child(entries,l)));
            }
            if (found) continue;
            if (!next || !tag(o,block,"BEquations")) return false;
            *next=ce_alloc(o->arena,sizeof(**next));
            (*next)->row=child(rows,j);
            next=&(*next)->next;
        }
    }
    if (instance && instance->obligations) {
        /* Discharge missing equations using only the supplied theory.
         * The consuming theory cannot establish a law of its argument. */
        for (Obligation *p=instance->obligations;p;p=p->next) {
            for (size_t j=0;j<required.nrules;++j)
                if (required.rules[j].equation && required.rules[j].declaration==p->row)
                    p->law=required.rules+j;
            if (!p->law) return false;
        }
        reading.declared=false;
        instance->supplied=ce_alloc(o->arena,sizeof(*instance->supplied));
        instance->supplied->name=instance->argument?instance->argument:instance->parameter;
        ModuleValue independent=*have;
        if (!read_body(&reading,instance->supplied,&independent,false)) return false;
    }
    return true;
}

static CeTree *resolve_in(GsltReader *o, ModuleScope scope, Source **at, const char *path, size_t depth) {
    *at=scope.source;
    CeTree *decl=resolve_theory(o,at,path,depth);
    if (decl && scope.owner && *at==scope.source && decl->offset>=scope.owner->offset) {
        ce_error(o->error,decl->offset,"theory %s is outside the declaration scope",path);
        return NULL;
    }
    return decl;
}

static ModuleValue *module_expr(GsltReader *, ModuleScope, CeTree *, size_t);
static bool read_written_blocks(GsltReader *, ModuleValue *, size_t);

/* A generic instance supplies each formal with a fresh generic
 * instance of its declared interface. Actual arguments are evaluated
 * at the call site. Parameter types and the body use declaration scope. */
static ModuleValue *instantiate_theory(GsltReader *o, ModuleScope caller, Source *source, CeTree *decl,
                                       CeTree *args, bool generic, size_t depth) {
    if (depth>256) { ce_error(o->error,decl->offset,"cyclic or deep theory application"); return NULL; }
    CeTree *params=tag(o,decl,"MClosed")?NULL:child(decl,1);
    if (!generic && (params?params->len:0)!=(args?args->len:0)) {
        ce_error(o->error,decl->offset,"wrong theory arity"); return NULL;
    }
    ModuleScope inner={.source=source,.owner=decl,.checking=caller.checking || generic};
    for (size_t i=0;params && i<params->len;++i) {
        CeTree *param=child(params,i);
        const char *key=name_of(o,child(param,0)), *formal=path_text(o,child(param,1));
        for (ModuleBinding *b=inner.values;b;b=b->next) if (same(b->name,key)) {
            ce_error(o->error,param->offset,"duplicate theory parameter %s",key); return NULL;
        }
        Source *owner=NULL;
        CeTree *required=resolve_in(o,inner,&owner,formal,depth+1);
        if (!required) return NULL;
        ModuleValue *value=generic ? instantiate_theory(o,inner,owner,required,NULL,true,depth+1) :
                                     module_expr(o,caller,child(args,i),depth+1);
        if (!value) return NULL;
        bool inherited=present(value->instances,value->ninstances,required);
        bool named=tag(o,value->where,"MTheory") || tag(o,value->where,"MClosed");
        Instance instance={.theory=name_of(o,child(decl,0)),.parameter=key,.required=formal,.inherited=inherited,
                           .argument=named?name_of(o,child(value->where,0)):NULL};
        if (!inherited) {
            GsltReader check=*o;
            check.next_instance=0;
            ModuleValue *need=instantiate_theory(&check,inner,owner,required,NULL,true,depth+1);
            if (!need) return NULL;
            if (!includes_interface(o,need,value,o->collect_obligations && !inner.checking?&instance:NULL)) {
                if (o->error->message[0]) return NULL;
                ce_error(o->error,child(args,i)->offset,
                         "different theory argument lacks required declarations for %s",formal);
                return NULL;
            }
        }
        if (!inner.checking) {
            Instance *record=ce_alloc(o->arena,sizeof(*record));
            *record=instance;
            record->next=o->instances;
            o->instances=record;
        }
        ModuleBinding *b=ce_alloc(o->arena,sizeof(*b));
        *b=(ModuleBinding){key,value,inner.values};
        inner.values=b;
    }
    inner.instance=o->next_instance++;
    ModuleValue *base=module_expr(o,inner,child(decl,decl->len-1),depth+1);
    if (!base) return NULL;
    ModuleValue *v=module_value(o,decl);
    v->count=base->count;
    v->blocks=base->blocks;
    v->origins=base->origins;
    v->instances=ce_alloc(o->arena,(1+base->ninstances)*sizeof(*v->instances));
    v->instances[v->ninstances++]=decl;
    include_blocks(v->instances,&v->ninstances,base->instances,base->ninstances);
    return v;
}

static ModuleValue *module_expr(GsltReader *o, ModuleScope scope, CeTree *expr, size_t depth) {
    if (depth>256) { ce_error(o->error,expr->offset,"cyclic or deep theory expression"); return NULL; }
    if (tag(o,expr,"MBlocks")) {
        ModuleValue *v=block_value(o,expr,scope);
        return read_written_blocks(o,v,0)?apply_exports(o,v,0):NULL;
    }
    bool reference=tag(o,expr,"MRef");
    if (reference || tag(o,expr,"MApply")) {
        const char *name=path_text(o,child(expr,0));
        if (!name) return NULL;
        if (reference) {
            if (same(name,"Empty")) return module_value(o,expr);
            for (ModuleBinding *b=scope.values;b;b=b->next)
                if (same(name,b->name)) return b->value;
        }
        Source *owner=NULL;
        CeTree *decl=resolve_in(o,scope,&owner,name,depth+1);
        CeTree *args=reference?NULL:child(expr,1);
        return decl?instantiate_theory(o,scope,owner,decl,args,false,depth+1):NULL;
    }
    if (tag(o,expr,"MJoin") || tag(o,expr,"MExtend")) {
        ModuleValue *first=module_expr(o,scope,child(expr,0),depth+1);
        if (!first) return NULL;
        bool join=tag(o,expr,"MJoin");
        ModuleValue *second=join?module_expr(o,scope,child(expr,1),depth+1):block_value(o,expr,scope);
        if (!second) return NULL;
        ModuleValue *v=join_values(o,expr,first,second);
        /* An extension sees its base. Independent arms of a join keep
         * exactly their own declarations, even after reordering. */
        if (v && !join) for (size_t i=first->count;i<v->count;++i) {
            v->origins[i]->prefix=v->origins;
            v->origins[i]->before=i;
        }
        if (!v || join) return v;
        return read_written_blocks(o,v,first->count)?apply_exports(o,v,first->count):NULL;
    }
    if (tag(o,expr,"MLet")) {
        ModuleValue *value=module_expr(o,scope,child(expr,1),depth+1);
        if (!value) return NULL;
        ModuleBinding local={name_of(o,child(expr,0)),value,scope.values};
        scope.values=&local;
        return module_expr(o,scope,child(expr,2),depth+1);
    }
    ce_error(o->error,expr->offset,"unrecognized theory expression");
    return NULL;
}

static ModuleValue *select_body(GsltReader *o, Source *s, const char *name, CeTree *args) {
    ModuleScope scope={.source=s};
    Source *owner=NULL;
    CeTree *decl=resolve_in(o,scope,&owner,name,0);
    return decl?instantiate_theory(o,scope,owner,decl,args,false,0):NULL;
}
