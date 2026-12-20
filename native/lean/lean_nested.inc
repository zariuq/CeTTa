/* Elaboration of the source telescopes in an inductive export. Each
 * occurrence of an installed family applied to new datatypes contributes
 * its whole mutual group once, specialized at its parameters. The worklist
 * starts with the declared types. Neither numNested nor the exported
 * recursors supply entries. The same ordinary declaration check runs on
 * the resulting block before we use the public names and containers. */
typedef struct {
    TcTerm name, public_name, source, type;
} Constructor;

typedef struct {
    TcTerm type, container;
    Constructor *ctors;
    size_t size, cap;
} TypeFormer;

typedef struct {
    World world;
    TcTerm uvars, levels, source_names, first_level;
    size_t originals, params, cap;
    Terms domains, names;
    TypeFormer *types;
    TcTermMemo installed;
} Expansion;

static void free_expansion(Expansion *b) {
    for (size_t i = 0; i < b->names.size; ++i) free(b->types[i].ctors);
    free(b->types);
    free(b->names.data);
    free(b->domains.data);
    free(b->installed.slots);
}

static bool add_family(Export *e, Expansion *b, TcTerm name, TcTerm type, TcTerm container) {
    if (!name || !type || !container || e->outcome) return false;
    if (b->names.size == b->cap && !grow((void **)&b->types,&b->cap,sizeof(TypeFormer)))
        return fault(e);
    if (!append(e,&b->names,name)) return false;
    b->types[b->names.size-1] = (TypeFormer){.type=type,.container=container};
    return true;
}

static bool add_constructor(Export *e, TypeFormer *t, TcTerm key, TcTerm name, TcTerm source) {
    if (!source || !key || !name || e->outcome) return false;
    if (t->size == t->cap && !grow((void **)&t->ctors,&t->cap,sizeof(Constructor))) return fault(e);
    t->ctors[t->size++] = (Constructor){.name=key,.public_name=name,.source=source};
    return true;
}

/* Index keys for source names are structured Lean names. Temporary
 * indices come from a disjoint sort, even if a later record spells the
 * same name as a temporary name in a particular implementation. */
static TcTerm private_key(Export *e) {
    return name_code(e,tc_integer(e->terms,(int64_t)e->ids.used));
}

static bool recursor_name(Export *e, TcTerm family, size_t index, TcTerm rec) {
    TcTerm row = FORM(symbol(e,"tuple"),family,count(e,index),rec);
    return row && append(e,&e->recursors,row) && append(e,&e->roots,row);
}

static TcTerm public_rec(Export *e, TcTerm owner, size_t index) {
    char field[32] = "rec";
    if (index) snprintf(field,sizeof field,"rec_%zu",index);
    TcTerm part = FORM(FORM(symbol(e,"Free"),text(e,"Text")),text(e,field));
    return name_code(e,CON("lean:str",owner,part));
}

static TcTerm specialize(Export *e, const Expansion *b, TcTerm type, TcTerm levels, TcTerm args) {
    type = checked(e,&b->world,text(e,"Expr"),CON("e.instL",levels,type));
    for (; type && head(e,args,"es.cons",2); args = tc_item(e->terms,args,2)) {
        if (!head(e,type,"e.pi",2)) { stop(e,"refused","container-arity"); return 0; }
        TcTerm body = tc_item(e->terms,type,2), arg = tc_item(e->terms,args,1);
        type = checked(e,&b->world,text(e,"Expr"),CON("e.inst",body,arg,CON("nat.z")));
    }
    for (size_t i = b->params; type && i; --i) type = CON("e.pi",b->domains.data[i-1],type);
    return type;
}

static TcTerm copy_group(Export *e, Expansion *b, TcTerm info, TcTerm levels, TcTerm args) {
    TcTerms *t = e->terms;
    TcTerm name = tc_item(t,info,1), container = CON("cont.some",name,levels,args);
    for (size_t i = b->originals; i < b->names.size; ++i)
        if (b->types[i].container == container) return b->names.data[i];
    TcTerm key = 0;
    for (TcTerm group = tc_item(t,info,7); head(e,group,"names.cons",2); group = tc_item(t,group,2)) {
        TcTerm member = tc_item(t,group,1), prior = tc_memo_get(&b->installed,member);
        if (!head(e,prior,"ci.inductInfo",11)) { stop(e,"fault","container-group"); return 0; }
        TcTerm type = specialize(e,b,tc_item(t,prior,3),levels,args);
        if (!type) return 0;
        TcTerm id = private_key(e);
        if (!add_family(e,b,id,type,CON("cont.some",member,levels,args))) return 0;
        if (member == name) key = id;
        TypeFormer *copy = &b->types[b->names.size-1];
        for (TcTerm cs = tc_item(t,prior,8); head(e,cs,"names.cons",2); cs = tc_item(t,cs,2)) {
            TcTerm ctor = tc_item(t,cs,1), ci = tc_memo_get(&b->installed,ctor);
            if (!head(e,ci,"ci.ctorInfo",8)) { stop(e,"fault","container-constructor"); return 0; }
            TcTerm raw = specialize(e,b,tc_item(t,ci,3),levels,args);
            if (!add_constructor(e,copy,private_key(e),ctor,raw)) return 0;
        }
    }
    if (!key) stop(e,"fault","container-member");
    return key;
}

/* At depth k beyond the shared parameters, specialize in the shared
 * context only. Lowering followed by lifting is the identity exactly
 * when no parameter mentions a local introduced since that context. */
static TcTerm copy_at(Export *e, Expansion *b, TcTerm info, TcTerm fn,
                      const Terms *rev, uint32_t k) {
    size_t n = 0;
    for (TcTerm p = tc_item(e->terms,info,4); head(e,p,"nat.s",1); p = tc_item(e->terms,p,1))
        if (++n > rev->size) return 0;
    if (!n) return 0;
    TcTerm args = CON("es.nil");
    for (size_t i = rev->size - n; i < rev->size; ++i)
        args = CON("es.cons",rev->data[i],args);
    TcTerm nested = checked(e,&b->world,text(e,"Bool"),CON("es.anyMentions",b->source_names,args));
    if (nested != flag(e,true)) return 0;
    if (k) {
        TcTerm depth = count(e,k);
        args = CON("es.nil");
        for (size_t i = rev->size - n; i < rev->size; ++i) {
            TcTerm arg = rev->data[i];
            TcTerm lower = checked(e,&b->world,text(e,"Expr"),CON("e.lowerBy",depth,arg));
            if (!lower) return 0;
            TcTerm lift = checked(e,&b->world,text(e,"Expr"),CON("e.liftN",depth,CON("nat.z"),lower));
            if (lift != arg) { stop(e,"refused","nested-local-parameter"); return 0; }
            args = CON("es.cons",lower,args);
        }
    }
    TcTerm key = copy_group(e,b,info,tc_item(e->terms,fn,2),args);
    if (!key) return 0;
    TcTerm out = CON("e.const",key,b->levels);
    for (size_t i = b->params; i; --i) out = CON("e.app",out,CON("e.bvar",count(e,k+i-1)));
    for (size_t i = rev->size-n; i; --i) out = CON("e.app",out,rev->data[i-1]);
    return out;
}

/* Source constructor occurrences must use the declared levels and the
 * parameter binders in order. Check this before replacement, including
 * occurrences hidden in parameters of phantom containers. At a longer
 * application the walk will visit both this prefix and every index. */
static bool uniform_at(Export *e, const Expansion *b, TcTerm fn, const Terms *rev, uint32_t depth) {
    TcTerm head_name = tc_item(e->terms,fn,1);
    if (rev->size > b->params) return false;
    for (size_t i = 0; i < b->originals; ++i) {
        if (head_name != b->names.data[i]) continue;
        bool ok = rev->size == b->params && depth >= b->params &&
                  tc_item(e->terms,fn,2) == b->levels;
        for (size_t j = 0; ok && j < b->params; ++j)
            ok = rev->data[j] == CON("e.bvar",count(e,depth-b->params+j));
        if (!ok) stop(e,"refused","nonuniform-inductive");
        return true;
    }
    return false;
}

typedef struct {
    TcTerm term, args[4];
    uint32_t depth, next, size;
    bool binder;
} NestedVisit;

/* Explicit traversal of the expression DAG. Encounter order fixes the
 * public auxiliary recursor numbers. Depth is part of every memo key. */
static TcTerm visit_type(Export *e, Expansion *b, TcTerm type, bool uniform) {
    NestedVisit *stack = NULL;
    size_t size = 0, cap = 0;
    TcTermMemo memo = {0};
    Terms rev = {0};
    TcTerm out = 0;
    TcTerms *t = e->terms;
    if (!grow((void **)&stack,&cap,sizeof *stack)) { fault(e); return 0; }
    stack[size++] = (NestedVisit){.term=type};
    while (size && !e->outcome) {
        if (!e->left) { decline(e,"work-budget"); break; }
        --e->left;
        NestedVisit *v = &stack[size-1];
        TcTerm x = v->term;
        uint64_t key = ((uint64_t)v->depth << 32) | x;
        if (!v->next) {
            out = tc_memo_get(&memo,key);
            if (out) { --size; continue; }
            bool app = head(e,x,"e.app",2);
            if (app || (uniform && head(e,x,"e.const",2))) {
                TcTerm fn = x;
                rev.size = 0;
                while (head(e,fn,"e.app",2)) {
                    if (!append(e,&rev,tc_item(t,fn,2))) break;
                    fn = tc_item(t,fn,1);
                }
                if (e->outcome) break;
                if (head(e,fn,"e.const",2)) {
                    if (uniform) {
                        if (uniform_at(e,b,fn,&rev,v->depth)) out = x;
                    } else if (v->depth >= b->params) {
                        TcTerm prior = tc_memo_get(&b->installed,tc_item(t,fn,1));
                        if (prior && head(e,prior,"ci.inductInfo",11))
                            out = copy_at(e,b,prior,fn,&rev,v->depth-b->params);
                    }
                }
            }
            if (e->outcome) break;
            v->binder = head(e,x,"e.pi",2) || head(e,x,"e.lam",2) || head(e,x,"e.let",3);
            bool proj = head(e,x,"e.proj",3);
            if (!out && !app && !v->binder && !proj) out = x;
            if (out) { tc_memo_put(&memo,key,out); --size; continue; }
            v->size = tc_length(t,x);
            for (size_t i = 0; i < v->size; ++i) v->args[i] = tc_item(t,x,i);
            v->next = proj ? 3 : 1;
        } else {
            v->args[v->next-1] = out;
        }
        if (v->next == v->size) {
            out = uniform ? x : form(e,v->args,v->size);
            tc_memo_put(&memo,key,out);
            --size;
        } else {
            NestedVisit child = {.term=v->args[v->next++],.depth=v->depth};
            if (v->binder && v->next == v->size) {
                if (child.depth == UINT32_MAX) { decline(e,"binder-depth"); break; }
                ++child.depth;
            }
            if (size == cap && !grow((void **)&stack,&cap,sizeof *stack)) { fault(e); break; }
            stack[size++] = child;
        }
    }
    free(stack);
    free(memo.slots);
    free(rev.data);
    return e->outcome ? 0 : out;
}

/* The declaration specifies the constructor order and the computed
 * block specifies the recursor order. A serialiser may emit either array
 * in another order. Each key occurs once by the first snapshot check. */
static bool align_record(Export *e, Terms *records, size_t start, size_t end,
                         TcTerm key, const char *why) {
    size_t i = start;
    while (i < end && tc_item(e->terms,records->data[i],1) != key) ++i;
    if (i >= end) return stop(e,"refused",why);
    TcTerm found = records->data[i];
    records->data[i] = records->data[start];
    records->data[start] = found;
    return true;
}

static bool expand(Export *e, Expansion *b, Terms *records, size_t nctors) {
    TcTerm all = tc_item(e->terms,records->data[0],7), group = all;
    for (size_t i = 0; i < b->originals; ++i) {
        if (!head(e,group,"names.cons",2)) return stop(e,"refused","inductive-group");
        if (!align_record(e,records,i,b->originals,tc_item(e->terms,group,1),"inductive-group"))
            return false;
        if (tc_item(e->terms,records->data[i],7) != all) return stop(e,"refused","inductive-group");
        group = tc_item(e->terms,group,2);
    }
    if (group != CON("names.nil")) return stop(e,"refused","inductive-group");
    b->uvars = tc_item(e->terms,records->data[0],2);
    b->levels = checked(e,&b->world,text(e,"Levels"),CON("lvs.paramsFrom",CON("nat.z"),b->uvars));
    if (!b->levels) return false;
    size_t cursor = b->originals;
    for (size_t i = 0; i < b->originals; ++i) {
        TcTerm ci = records->data[i], name = tc_item(e->terms,ci,1), type = tc_item(e->terms,ci,3);
        if (!add_family(e,b,name,type,CON("cont.none"))) return false;
        for (TcTerm cs = tc_item(e->terms,ci,8); head(e,cs,"names.cons",2); cs = tc_item(e->terms,cs,2)) {
            TcTerm key = tc_item(e->terms,cs,1);
            if (!align_record(e,records,cursor,b->originals+nctors,key,"constructor-name")) return false;
            TcTerm ctor = records->data[cursor++];
            if (tc_item(e->terms,ctor,4) != name) return stop(e,"refused","constructor-owner");
            if (!add_constructor(e,&b->types[i],key,key,tc_item(e->terms,ctor,3))) return false;
        }
    }
    if (cursor != b->originals+nctors) return stop(e,"refused","unlisted-constructor");
    b->first_level = family_level(e,&b->world,b->uvars,b->types[0].type,&b->domains);
    if (!b->first_level || b->params > b->domains.size)
        return stop(e,"refused","inductive-parameters");
    b->source_names = list(e,"names.cons","names.nil",&b->names);
    for (size_t i = 0; i < e->history.size; ++i) {
        TcTerm ci = e->history.data[i], name = tc_item(e->terms,ci,1);
        tc_memo_put(&b->installed,name,ci);
        if (tc_memo_get(&b->installed,name) != ci) return fault(e);
    }
    for (size_t i = 0; i < b->names.size; ++i)
        for (size_t j = 0; j < b->types[i].size; ++j) {
            /* The type array can grow during the visit. Each constructor
             * array is complete before its first member is visited. */
            Constructor *c = &b->types[i].ctors[j];
            if (i < b->originals && !visit_type(e,b,c->source,true)) return false;
            c->type = visit_type(e,b,c->source,false);
            if (!c->type) return false;
        }
    return true;
}

static bool bind_recursors(Export *e, Expansion *b, Atom *ts, Terms *records, size_t start) {
    if (records->size-start != b->names.size) return stop(e,"refused","recursor-count");
    Atom *all = array(field(ts->expr.elems[0],"all"));
    if (!all || all->expr.len != b->originals) return malformed(e);
    for (size_t i = 0; i < b->names.size; ++i) {
        size_t owner = i < b->originals ? i : 0;
        size_t k = i < b->originals ? 0 : i-b->originals+1;
        TcTerm name;
        if (!prior(e,all->expr.elems[owner],&e->names,&name)) return false;
        TcTerm rec = public_rec(e,name,k);
        if (!align_record(e,records,start+i,records->size,rec,"recursor-name")) return false;
        if (!recursor_name(e,b->names.data[owner],k,rec)) return false;
    }
    return true;
}

/* The images of container arguments may disappear altogether in the
 * ordinary mutual block. They are checked in the source telescope with
 * only the declared families in scope. All restored signatures and
 * computation rules are then checked with their generated public names.
 * These temporary contexts add nothing to the installed history. */
static bool recheck(Export *e, const Expansion *b, const Terms *records, TcTerm *public_env) {
    TcTerms *t = e->terms;
    TcTerm env = CON("env.host"), ctx = CON("lds.nil");
    for (size_t i = 0; i < b->originals; ++i) env = CON("env.ext",records->data[i],env);
    for (size_t i = 0; i < b->params; ++i) ctx = CON("lds.cons",CON("ld.c",b->domains.data[i]),ctx);
    TcTerm kx = context(e,env,b->uvars);
    for (size_t i = b->originals; i < b->names.size; ++i) {
        TcTerm copy = b->types[i].container;
        TcTerm fn = CON("e.const",tc_item(t,copy,1),tc_item(t,copy,2));
        TcTerm app = checked(e,&b->world,text(e,"Expr"),CON("e.appN",fn,tc_item(t,copy,3)));
        if (!app || !answer_expr(e,&b->world,kx,CON("task.synth",ctx,app,app)))
            return stop(e,"refused","nested-parameter");
    }
    for (size_t i = b->originals; i < records->size; ++i) env = CON("env.ext",records->data[i],env);
    ctx = CON("lds.nil");
    for (size_t i = 0; i < records->size; ++i) {
        TcTerm ci = records->data[i], u = tc_item(t,ci,2), type = tc_item(t,ci,3);
        kx = context(e,env,u);
        if (checked(e,&b->world,text(e,"Bool"),CON("e.levelWF",u,type)) != flag(e,true) ||
            !sort_at(e,&b->world,kx,ctx,type)) return stop(e,"refused","restored-signature");
    }
    *public_env = env;
    return true;
}

/* Check both sides at the generated type. The right side is precisely
 * the closed computation rule stored in the recursor record. Only the
 * equations installed before this block are available in world. */
static bool check_equation(Export *e, const World *world, TcTerm env, TcTerm rule) {
    TcTerms *t = e->terms;
    if (!head(e,rule,"eqn.mk",5)) return stop(e,"fault","equation-shape");
    TcTerm u = tc_item(t,rule,1), type = tc_item(t,rule,4);
    TcTerm kx = context(e,env,u), ctx = CON("lds.nil"), fuel = binary(e,e->fuel,false);
    for (size_t j = 2; j <= 4; ++j)
        if (checked(e,world,text(e,"Bool"),CON("e.levelWF",u,tc_item(t,rule,j))) != flag(e,true))
            return stop(e,"refused","equation-levels");
    if (!sort_at(e,world,kx,ctx,type)) return stop(e,"refused","equation-type");
    for (size_t j = 2; j <= 3; ++j) {
        TcTerm term = tc_item(t,rule,j);
        TcTerm res = checked(e,world,CON("Res",CON("Unit")),CON("chk.checkRes",kx,fuel,ctx,term,term,type));
        if (!res) return false;
        if (head(e,res,"res.out",1)) return decline(e,"kernel-fuel");
        if (!head(e,res,"res.ok",2)) return stop(e,"refused","restored-recursor-rule");
    }
    return true;
}
