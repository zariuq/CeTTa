/* Compact grammar lines and explicit telescopes introduce the same
 * constructor. A written binding occurrence is syntax for a parameter
 * of the body and does not add a separate operand. */
static bool long_constructor(GsltReader *o, CeTree *row) {
    return tag(o,row,"TDecl") || tag(o,row,"TDeclCore") || tag(o,row,"TDeclQuoted") ||
           tag(o,row,"TDeclCoreWrapped") || tag(o,row,"TDeclWrapped") ||
           tag(o,row,"TDeclCorePolicy") || tag(o,row,"TDeclPolicy") ||
           tag(o,row,"TDeclCorePolicyWrapped") || tag(o,row,"TDeclPolicyWrapped") ||
           tag(o,row,"TDeclCoreMod") || tag(o,row,"TDeclMod") ||
           tag(o,row,"TDeclCoreModUnit") || tag(o,row,"TDeclModUnit");
}

static bool line_constructor(GsltReader *o, CeTree *row) {
    return tag(o,row,"TRule") || tag(o,row,"TRuleCore") || tag(o,row,"TRuleQuoted") ||
           tag(o,row,"TRuleParts") || tag(o,row,"TRulePartsCore") || tag(o,row,"TRulePartsQuoted");
}

static bool lexical_row(GsltReader *o, CeTree *row) {
    return tag(o,row,"TPriorities") || tag(o,row,"TComment") || tag(o,row,"TComments") ||
           tag(o,row,"TSeparator") || tag(o,row,"TTerminator") ||
           tag(o,row,"TCoercions") || tag(o,row,"TLayout") || tag(o,row,"TLayoutTop") ||
           tag(o,row,"TLayoutStop");
}

static const char *directive(GsltReader *o, CeTree *row) {
    if (tag(o,row,"TLayoutIndent")) return "indent";
    if (tag(o,row,"TLayoutBracket")) return "bracket";
    if (tag(o,row,"TLayoutContinue")) return "continue";
    if (tag(o,row,"TInterpolation") || tag(o,row,"TInterpolationOption")) return "interpolation";
    if (tag(o,row,"TSoftEnds") || tag(o,row,"TSoftBefore")) return "soft";
    return NULL;
}

static bool implicit_literals(GsltReader *o, Theory *t, CeTree *p) {
    if (tag(o,p,"TyBase") || tag(o,p,"RIList")) {
        const char *name=name_of(o,child(p,0));
        if (!name || known_sort(t,name)) return name!=NULL;
        if (same(name,"String")) {
            if (!t->string_sort) t->string_sort=name;
            t->string_literal=true;
            t->scalar[t->nsorts]=name;
        }
        else if (same(name,"Integer")) {
            if (!t->integer_sort) t->integer_sort=name;
            t->scalar[t->nsorts]=name;
        }
        else if (same(name,"Double")) {
            t->decimal_sort=name;
            t->scalar[t->nsorts]=name;
        }
        else if (same(name,"Ident") || same(name,"Char")) {
            if (!gslt_token(o,t,name,NULL)) return false;
        } else return true;
        t->sorts[t->nsorts++]=name;
    } else for (size_t i=0;i<p->len;++i)
        if (!implicit_literals(o,t,child(p,i))) return false;
    return true;
}

static size_t constructor_count(GsltReader *o, CeTree *rows) {
    size_t n=0;
    for (size_t j=0;j<rows->len;++j) {
        CeTree *r=child(rows,j);
        n+=tag(o,r,"TConstants")?child(r,1)->len:1;
    }
    return n;
}

static const char *introduced_sort(GsltReader *o, Theory *t, CeTree *row) {
    if (long_constructor(o,row)) return sort_code_name(t,name_of(o,child(row,3)));
    if (tag(o,row,"TConstants") || tag(o,row,"TToken") || tag(o,row,"TCoercions"))
        return sort_code_name(t,name_of(o,child(row,0)));
    if (line_constructor(o,row)) {
        CeTree *type=child(child(row,row->len-1),0);
        if (tag(o,type,"TyBase")) return base_sort(o,t,child(type,0));
    }
    return NULL;
}

static Constructor *begin_constructor(GsltReader *o, Theory *t, CeTree *row,
                                      const char *name, const char *sort, size_t n) {
    if (!name || !known_sort(t,sort) || constructor(t,name)) {
        ce_error(o->error,row->offset,"duplicate constructor or unknown result sort");
        return NULL;
    }
    Constructor *c=&t->terms[t->nterms++];
    *c=(Constructor){.name=name,.sort=sort,.representative=name,.arity=n,
        .args=ce_alloc(o->arena,n*sizeof(Slot)),.reactive=ce_alloc(o->arena,n*sizeof(bool))};
    return c;
}

static bool install_collection(GsltReader *o, Theory *t, CeTree *row, Constructor *c,
                               Collection kind, bool wrapped) {
    if (c->arity!=1 || (c->args[0].levels && !c->args[0].function))
        return ce_error(o->error,row->offset,"expected a single collection field in %s",c->name);
    Slot *slot=c->args;
    const char *element=slot->levels?function_domain(o,t,*slot):slot->sort;
    t->collections=true;
    if (wrapped) {
        c->wrapped=structural_collection(o,t,kind,element,false);
        if (slot->levels) *slot=(Slot){.name=slot->name,.sort=c->wrapped->sort,.collection=c->wrapped};
    } else {
        c->kind=kind;
        c->element=element;
    }
    return true;
}

static bool field_name(GsltReader *o, Constructor *c, CeTree *at, size_t i) {
    if (!c->args[i].name) return false;
    for (size_t j=0;j<i;++j) if (same(c->args[j].name,c->args[i].name))
        return ce_error(o->error,at->offset,"duplicate parameter of %s",c->name);
    return true;
}

/* A single printed word can differ from a constant's label. Keep the
 * spelling for the ambiguity check on undeclared rule variables. */
static bool printed_form(GsltReader *o, Constructor *c, CeTree *items) {
    if (c->arity==1 && items->len==1 && !c->args[0].levels && !c->kind && !c->wrapped) {
        CeTree *p=child(items,0);
        c->silent=tag(o,p,"RICategory") || tag(o,p,"RIName") ||
                  (tag(o,p,"SIVariable") && same(c->args[0].name,name_of(o,child(p,0))));
    }
    if (c->arity || items->len!=1) return true;
    CeTree *part=child(items,0);
    if (!tag(o,part,"SITerminal") && !tag(o,part,"RITerminal")) return true;
    CeText raw=child(part,0)->spelling, text;
    size_t pos=0;
    if (!ce_quoted_value(o->arena,raw,&pos,&text,o->error) || pos!=raw.len) return false;
    if (text.len) c->word=(const char *)text.data;
    return true;
}

static bool explicit_constructor(GsltReader *o, Theory *t, CeTree *row) {
    bool unit=tag(o,row,"TDeclCoreModUnit") || tag(o,row,"TDeclModUnit");
    bool algebra=unit || tag(o,row,"TDeclCoreMod") || tag(o,row,"TDeclMod");
    /* A constructor's evaluation policy does not alter its argument
     * sorts or make a wrapped collection into a bare carrier. */
    bool wrapped=tag(o,row,"TDeclCoreWrapped") || tag(o,row,"TDeclWrapped") ||
                 tag(o,row,"TDeclCorePolicyWrapped") || tag(o,row,"TDeclPolicyWrapped");
    CeTree *params=child(row,1);
    Constructor *c=begin_constructor(o,t,row,name_of(o,child(row,0)),introduced_sort(o,t,row),params->len);
    if (!c) return false;
    bool collection_field=false;
    for (size_t i=0;i<params->len;++i) {
        CeTree *param=child(params,i), *type=child(param,param->len-1);
        Slot *slot=&c->args[i];
        slot->name=name_of(o,child(param,param->len-2));
        bool group=tag(o,param,"TPMulti") || tag(o,param,"TPMultiEmpty");
        bool binder=group || tag(o,param,"TPAnon") || tag(o,param,"TPBinder");
        if (group && !tag(o,type,"TyArrow") && !tag(o,type,"TyMultiArrow")) {
            if (!field_name(o,c,param,i) || !variable_block(o,t,NULL,type,slot)) return false;
            continue;
        }
        if (tag(o,param,"TPBinder") && !(slot->binder=name_of(o,child(param,0)))) return false;
        if (!binder && !tag(o,param,"TPSimple"))
            return ce_error(o->error,param->offset,"expected an argument or abstraction");
        Collection kind=COLLECTION_NONE;
        if (tag(o,type,"TyColl") && params->len==1 && !binder &&
            (kind=collection_kind(name_of(o,child(type,0)),false))) type=child(type,1);
        if (!field_name(o,c,param,i) || !slot_profile(o,t,type,binder?c->sort:NULL,slot)) return false;
        if (kind || slot->collection) collection_field=true;
        if (group && tag(o,param,"TPMulti")) {
            CeTree *names=child(param,0);
            if (!slot->variadic && names->len!=slot->levels)
                return ce_error(o->error,param->offset,"a fixed binder list must match its domains in %s",c->name);
            slot->names=ce_alloc(o->arena,slot->levels*sizeof(*slot->names));
            for (size_t j=0;j<(slot->variadic?1:slot->levels);++j)
                if (!(slot->names[j]=name_of(o,child(names,j)))) return false;
            slot->binder=slot->names[0];
        } else if (slot->binder) {
            slot->names=ce_alloc(o->arena,slot->levels*sizeof(*slot->names));
            slot->names[0]=slot->binder;
        }
        slot->function=!binder && slot->levels;
        if (kind && !install_collection(o,t,param,c,kind,wrapped)) return false;
    }
    if (!printed_form(o,c,child(row,2))) return false;
    if (wrapped && !collection_field)
        return ce_error(o->error,row->offset,"expected a wrapped collection");
    if (algebra) {
        CeTree *mods=child(row,4);
        for (size_t i=0;i<mods->len;++i) {
            const char *word=name_of(o,child(child(mods,i),0));
            if (same(word,"bare") && !c->bare) c->bare=true;
            else if (same(word,"flatten") && !c->flatten) c->flatten=true;
            else if (same(word,"unit") && unit && i+1==mods->len) {
                if (!(c->unit=name_of(o,child(row,5)))) return false;
            } else return ce_error(o->error,row->offset,"unsupported or duplicate modifier of %s",c->name);
        }
        if (!c->kind || unit!=(c->unit!=NULL) ||
            (c->flatten && !same(c->element,c->sort)))
            return ce_error(o->error,row->offset,"incompatible collection modifiers on %s",c->name);
    }
    return true;
}

/* Find names introduced by the printed syntax. A parameter such as
 * x:Term becomes a binder if a later or earlier body asks for ^x.Term. */
static bool printed_binder(GsltReader *o, CeTree *items, const char *name) {
    for (size_t i=0;i<items->len;++i) {
        CeTree *p=child(items,i);
        if (!tag(o,p,"RIBody") && !tag(o,p,"RINamed")) continue;
        CeTree *s=child(p,p->len-1);
        for (;;) {
            if (tag(o,s,"SWritten") && same(name_of(o,child(s,0)),name)) return true;
            CeTree *body=child(s,s->len-1);
            if (!tag(o,body,"SDeeper")) break;
            s=child(body,0);
        }
    }
    return false;
}

static CeTree *printed_domain(GsltReader *o, CeTree *items, const char *name) {
    CeTree *found=NULL;
    for (size_t i=0;i<items->len;++i) {
        CeTree *p=child(items,i);
        if (!tag(o,p,"RIName") || !same(name_of(o,child(p,0)),name)) continue;
        if (found) return NULL;
        found=child(p,1);
    }
    return found;
}

static bool line_scope(GsltReader *o, Theory *t, CeTree *items, CeTree *p, Slot *slot) {
    if (tag(o,p,"SWaiting")) return variable_block(o,t,NULL,child(p,0),slot);
    if (tag(o,p,"SMany")) {
        if (!tag(o,child(p,2),"SBody") ||
            !variable_block(o,t,child(p,1),child(child(p,2),0),slot)) return false;
        slot->binder=slot->names[0]=name_of(o,child(p,0));
        return slot->binder!=NULL;
    }
    size_t levels=1;
    for (CeTree *s=p;tag(o,child(s,s->len-1),"SDeeper");s=child(child(s,s->len-1),0)) ++levels;
    slot->levels=levels;
    slot->domains=ce_alloc(o->arena,levels*sizeof(*slot->domains));
    slot->names=ce_alloc(o->arena,levels*sizeof(*slot->names));
    for (size_t i=0;i<levels;++i) {
        CeTree *type;
        if (tag(o,p,"SNameless")) type=child(p,0);
        else if (tag(o,p,"SBound") || tag(o,p,"SWritten")) {
            const char *hint=name_of(o,child(p,0));
            if (!hint) return false;
            slot->names[i]=hint;
            type=tag(o,p,"SBound")?child(p,1):printed_domain(o,items,hint);
        } else return ce_error(o->error,p->offset,"expected a fixed binder telescope");
        if (!(slot->domains[i]=value_sort(o,t,type,NULL)))
            return ce_error(o->error,p->offset,"missing or ambiguous binder domain");
        p=child(child(p,p->len-1),0);
    }
    slot->binder=slot->names[0];
    if (!(slot->sort=value_sort(o,t,p,&slot->collection)))
        return ce_error(o->error,p->offset,"unknown body result sort");
    return true;
}

static bool line_parts(GsltReader *o, Theory *t, CeTree *items, CeTree *listed,
                       Constructor *c, Collection *kind) {
    Slot *parts=ce_alloc(o->arena,items->len*sizeof(*parts));
    size_t fields=listed?listed->len:0;
    if (!listed) for (size_t i=0;i<items->len;++i) {
        CeTree *p=child(items,i);
        if (!tag(o,p,"RITerminal") && !tag(o,p,"RISep") && !tag(o,p,"RIDelim") &&
            !(tag(o,p,"RIName") && printed_binder(o,items,name_of(o,child(p,0))))) ++fields;
    }
    size_t n=0;
    for (size_t i=0;i<items->len;++i) {
        CeTree *p=child(items,i);
        if (tag(o,p,"RITerminal") || tag(o,p,"RISep")) continue;
        if (tag(o,p,"RIDelim") && same(name_of(o,child(p,0)),"delim")) continue;
        bool named=tag(o,p,"RIName") || tag(o,p,"RINamed") || tag(o,p,"RIFunction");
        const char *key=named?name_of(o,child(p,0)):ce_format(o->arena,"argument:%zu",n);
        if (!key) return false;
        if (tag(o,p,"RIName") && printed_binder(o,items,key)) {
            if (!printed_domain(o,items,key)) return ce_error(o->error,p->offset,"ambiguous written binder %s",key);
            continue;
        }
        Slot *slot=parts+n++;
        slot->name=key;
        CeTree *type=child(p,p->len-1);
        if (tag(o,p,"RIBody") || tag(o,p,"RINamed")) {
            if (!line_scope(o,t,items,type,slot)) return false;
        } else if (tag(o,p,"RIList")) {
            slot->sort=base_sort(o,t,type);
            if (!known_sort(t,slot->sort)) return ce_error(o->error,p->offset,"unknown element sort in %s",c->name);
            if (fields==1) *kind=VECTOR;
            else {
                slot->collection=structural_collection(o,t,VECTOR,slot->sort,true);
                slot->sort=slot->collection->sort;
            }
        } else if (tag(o,p,"RICategory") || tag(o,p,"RIName") || tag(o,p,"RIFunction")) {
            if (fields==1 && tag(o,type,"TyColl") && (*kind=collection_kind(name_of(o,child(type,0)),false))) type=child(type,1);
            if (!slot_profile(o,t,type,NULL,slot)) return false;
            slot->function=tag(o,p,"RIFunction") || (slot->levels && *kind);
        } else return ce_error(o->error,p->offset,"unknown field notation in %s",c->name);
    }
    c->arity=listed?listed->len:n;
    c->args=listed?ce_alloc(o->arena,c->arity*sizeof(Slot)):parts;
    c->reactive=ce_alloc(o->arena,c->arity*sizeof(bool));
    for (size_t i=0;i<c->arity;++i) {
        if (listed) {
            CeTree *decl=child(listed,i);
            const char *key=name_of(o,child(decl,0));
            size_t j=0;
            while (j<n && !same(parts[j].name,key)) ++j;
            Slot *arg=c->args+i;
            arg->name=key;
            if (tag(o,decl,"RPName")) {
                if (j==n) return ce_error(o->error,decl->offset,"undeclared field %s",key);
                *arg=parts[j];
            } else {
                if (tag(o,decl,"RPBody")) {
                    if (!line_scope(o,t,items,child(decl,1),arg)) return false;
                } else if (!slot_profile(o,t,child(decl,1),NULL,arg)) return false;
                if (j<n && !same_slot(parts[j],*arg))
                    return ce_error(o->error,decl->offset,"field %s disagrees with its printed sort",key);
            }
            if (j<n) parts[j].name=NULL;
        }
        if (!field_name(o,c,items,i)) return false;
    }
    if (listed) for (size_t j=0;j<n;++j) if (parts[j].name)
        return ce_error(o->error,items->offset,"unlisted field %s",parts[j].name);
    return true;
}

static bool line_constructor_row(GsltReader *o, Theory *t, CeTree *row) {
    CeTree *body=child(row,row->len-1);
    Constructor *c=begin_constructor(o,t,row,name_of(o,child(row,0)),introduced_sort(o,t,row),0);
    if (!c) return false;
    Collection kind=COLLECTION_NONE;
    if (!line_parts(o,t,child(body,1),row->len==3?child(row,1):NULL,c,&kind)) return false;
    bool flat=false, wrapped=false, bare=false;
    if (tag(o,body,"RBodyWords")) {
        CeTree *words=child(body,2);
        for (size_t i=0;i<words->len;++i) {
            CeTree *w=child(words,i);
            if ((tag(o,w,"RWord") || tag(o,w,"RPlaces")) && ce_is(child(w,0)->spelling,"context")) {
                if (!c->contexts) c->contexts=ce_alloc(o->arena,c->arity*sizeof(*c->contexts));
                c->context_line=row;
                size_t start=0, stop=c->arity;
                if (w->len==2) {
                    char *end=NULL;
                    const char *key=name_of(o,child(w,1));
                    if (!key) return false;
                    errno=0;
                    unsigned long n=strtoul(key,&end,10);
                    if (errno || *end || !n || n>c->arity)
                        return ce_error(o->error,w->offset,"context position does not belong to %s",c->name);
                    start=n-1;
                    stop=n;
                }
                for (size_t j=start;j<stop;++j) {
                    size_t k=0;
                    while (k<c->ncontexts && c->contexts[k]!=j) ++k;
                    if (k==c->ncontexts) c->contexts[c->ncontexts++]=j;
                }
            } else if (tag(o,w,"RPolicy") && !c->policy) {
                CeTree *policy=child(w,0);
                c->policy=tag(o,policy,"EPFold")?"fold":tag(o,policy,"EPOracle")?"oracle":"rewrite";
            } else if (tag(o,w,"RWrapped") && !wrapped) wrapped=true;
            else if (tag(o,w,"RWord") && same(name_of(o,child(w,0)),"flatten") && !flat) flat=true;
            else if (tag(o,w,"RWord") && same(name_of(o,child(w,0)),"bare") && !bare) bare=true;
            else if (tag(o,w,"RUnit") && same(name_of(o,child(w,0)),"unit") && !c->unit) {
                if (!(c->unit=name_of(o,child(w,1)))) return false;
            } else return ce_error(o->error,w->offset,"unsupported or duplicate modifier of %s",c->name);
        }
        if ((!kind && (flat || bare || c->unit)) || (wrapped && (flat || bare || c->unit)) ||
            (flat && (c->arity!=1 || !same(c->args[0].sort,c->sort))))
            return ce_error(o->error,body->offset,"incompatible collection modifiers on %s",c->name);
        c->bare=bare;
        c->flatten=flat;
    }
    return (!kind || install_collection(o,t,row,c,kind,wrapped)) && printed_form(o,c,child(body,1));
}

/* Constructors with no word form a graph of sort inclusions. Return
 * the unique shortest chain in outside-in order, even when checking
 * the empty value of a list declaration before reading any clauses. */
static bool injection_path(GsltReader *o, Theory *t, const char *have, const char *need,
                           Constructor ***path, size_t *length) {
    if (same(have,need)) { *length=0; return true; }
    typedef struct { const char *name; size_t parent, distance, ways; Constructor *via; } Choice;
    Choice *queue=ce_alloc(o->arena,(t->nterms+1)*sizeof(*queue));
    queue[0]=(Choice){.name=have,.ways=1};
    size_t count=1;
    for (size_t i=0;i<count;++i) {
        Choice *here=queue+i;
        if (same(here->name,need)) {
            if (here->ways!=1) return false;
            *length=here->distance;
            if (path) {
                *path=ce_alloc(o->arena,here->distance*sizeof(**path));
                for (size_t k=0;here->via;here=queue+here->parent) (*path)[k++]=here->via;
            }
            return true;
        }
        for (size_t k=0;k<t->nterms;++k) {
            Constructor *c=t->terms+k;
            if (!c->silent || !same(c->args[0].sort,here->name)) continue;
            size_t j=0;
            while (j<count && !same(queue[j].name,c->sort)) ++j;
            if (j==count) queue[count++]=(Choice){c->sort,i,here->distance+1,here->ways,c};
            else if (queue[j].distance==here->distance+1) queue[j].ways=2;
        }
    }
    return false;
}

static Constructor *list_head(GsltReader *o, Theory *t, CeTree *part) {
    CeTree *token=child(part,0);
    if (tag(o,part,"PName")) token=child(token,0);
    return constructor(t,name_of(o,token));
}

static bool declaration(GsltReader *o, Theory *t, CeTree *row) {
    if (lexical_row(o,row)) return true;
    if (t->indexed && requires_indices(t,introduced_sort(o,t,row)))
        return ce_error(o->error,row->offset,"a family result requires all its indices");
    const char *word=directive(o,row);
    if (word) {
        if (!ce_is(child(row,0)->spelling,word) ||
            (same(word,"soft") && !ce_is(child(row,2)->spelling,tag(o,row,"TSoftEnds")?"ends":"before")))
            return ce_error(o->error,row->offset,"unknown lexical directive");
        return true;
    }
    if (tag(o,row,"TLists") || tag(o,row,"TListsSep")) {
        Constructor *cons=list_head(o,t,child(row,2)), *nil=list_head(o,t,child(row,3));
        size_t length;
        return (ce_is(child(row,0)->spelling,"lists") && cons && nil && cons->arity==2 &&
                !nil->arity && !cons->args[1].levels && same(cons->args[1].sort,cons->sort) &&
                injection_path(o,t,nil->sort,cons->sort,NULL,&length)) ||
               ce_error(o->error,row->offset,"list notation needs a binary constructor and its empty value");
    }
    if (tag(o,row,"TToken")) {
        const char *sort=sort_code_name(t,name_of(o,child(row,0)));
        if (!sort) return false;
        for (size_t i=0;i<t->explicit_sorts;++i) if (same(sort,t->sorts[i]))
            return ce_error(o->error,row->offset,"conflicting literal carriers for %s",sort);
        return gslt_token(o,t,sort,child(row,1));
    }
    if (long_constructor(o,row)) return explicit_constructor(o,t,row);
    if (line_constructor(o,row)) return line_constructor_row(o,t,row);
    if (tag(o,row,"TConstants")) {
        const char *sort=introduced_sort(o,t,row);
        CeTree *words=child(row,1);
        for (size_t i=0;i<words->len;++i) {
            CeTree *w=child(words,i);
            if (!begin_constructor(o,t,w,name_of(o,child(w,0)),sort,0)) return false;
        }
        return true;
    }
    return ce_error(o->error,row->offset,"constructor needs a reading for %s",label(o,row));
}
