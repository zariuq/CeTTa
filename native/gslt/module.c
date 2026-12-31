/* The shared .module presentation retains formation data before lowering
 * to higher-order Transform steps. */
#define _XOPEN_SOURCE 700
#include "presentation.h"
#include "lowering.h"
#include "structural.h"
#include "../../src/utf8.h"
#include <errno.h>
#include <stdlib.h>

#define child(t,i) ((t)->children[(i)])

static bool tag(GsltReader *o, CeTree *t, const char *name) {
    return ce_tree_label(o->grammar,t,name) ||
           (!strcmp(name,"PVar") && ce_tree_label(o->grammar,t,"PQuotedVar"));
}
static const char *label(GsltReader *o, CeTree *t) {
    return t->production < 0 ? "token" : (char *)o->grammar->productions[t->production].label.data;
}
static const char *name_of(GsltReader *o, CeTree *t) {
    CeText s = t->spelling;
    if (s.len && s.data[0] == '"') {
        size_t pos = 0;
        CeText value;
        if (!ce_quoted_value(o->arena,s,&pos,&value,o->error) || pos != s.len) return NULL;
        s = value;
    } else if (s.len >= 4 && !memcmp(s.data,"«",2) && !memcmp(s.data+s.len-2,"»",2)) {
        s = ce_text(o->arena,s.data+2,s.len-4);
    }
    if (!s.len || memchr(s.data,0,s.len)) {
        ce_error(o->error,t->offset,"empty name or embedded zero");
        return NULL;
    }
    return (char *)ce_text(o->arena,s.data,s.len).data;
}


/* Quoting a variable changes its spelling alone. The readable form is
 * Ident with ! and ? also allowed after the first character. Outside
 * that alphabet use the scalar spelling of the source compiler. */
static const char *variable_token(GsltReader *o, const char *name) {
    size_t n=strlen(name);
    CeText probe=ce_cstr(o->arena,name);
    for (size_t i=1;i<n;++i) if (probe.data[i]=='!' || probe.data[i]=='?') probe.data[i]='_';
    for (size_t i=0;i<o->grammar->nlex;++i) {
        const CeLexRule *id=&o->grammar->lex[i];
        size_t matched=0;
        if (ce_is(id->name,"Ident") &&
            ce_regex_match(o->grammar,id->start,id->end,probe,0,&matched) && matched==n) return name;
    }
    if (n>(SIZE_MAX-2)/8) return NULL;
    char *result=ce_alloc(o->arena,8*n+2), *cursor=result;
    for (size_t i=0;i<n;) {
        uint32_t cp, width;
        if (!cetta_utf8_decode_one((const unsigned char *)name,n,i,&cp,&width)) return NULL;
        cursor+=sprintf(cursor,"%c%u",i?'_':'!',cp);
        i+=width;
    }
    return result;
}

static bool parse(GsltReader *o, CeText source, CeTree **root) {
    return cetta_gslt_parse(o->grammar,o->arena,source,root,o->error);
}

/* A lexical precedence category Exp2 denotes Exp when the authored
 * coercion declaration covers level 2. Bound the interval, never
 * allocate one sort per possible level. */
static const char *base_sort(GsltReader *o, Theory *t, CeTree *token) {
    const char *name=name_of(o,token);
    if (!name) return NULL;
    for (Precedence *p=t->levels;p;p=p->next) {
        size_t n=strlen(p->sort);
        if (strncmp(name,p->sort,n) || name[n]<'1' || name[n]>'9') continue;
        char *end;
        errno=0;
        unsigned long value=strtoul(name+n,&end,10);
        if (!errno && !*end && value<=p->through) return p->sort;
    }
    return sort_code_name(t,name);
}

static bool precedence(GsltReader *o, Theory *t, CeTree *row) {
    const char *name=name_of(o,child(row,0)), *number=name_of(o,child(row,1));
    if (!name || !number) return false;
    char *end;
    errno=0;
    unsigned long through=strtoul(number,&end,10);
    if (*end || errno) return ce_error(o->error,row->offset,"invalid precedence level");
    Precedence *p=ce_alloc(o->arena,sizeof(*p));
    *p=(Precedence){name,through,t->levels};
    t->levels=p;
    return true;
}

#include "formation.inc"

static bool fixed_scheme_slot(GsltReader *, Theory *, CeTree *, Slot *);
static bool variable_block(GsltReader *, Theory *, CeTree *, CeTree *, Slot *);

static bool slot_profile(GsltReader *o, Theory *t, CeTree *type, const char *implicit, Slot *slot) {
    if (tag(o,type,"TyMultiArrow")) return variable_block(o,t,child(type,0),child(type,1),slot);
    if (t->universe && !implicit && (tag(o,type,"TyApp") ||
        (tag(o,type,"TyColl") && !collection_kind(name_of(o,child(type,0)),false))))
        return fixed_scheme_slot(o,t,type,slot);
    size_t levels=0;
    for (CeTree *p=type;tag(o,p,"TyArrow");p=child(p,1)) ++levels;
    slot->levels=levels?levels:(implicit!=NULL);
    if (slot->levels) {
        slot->domains=ce_alloc(o->arena,slot->levels*sizeof(*slot->domains));
        if (!levels) slot->domains[0]=implicit;
    }
    for (size_t i=0;i<levels;++i) {
        CeTree *domain=child(type,0);
        slot->domains[i]=value_sort(o,t,domain,NULL);
        if (!slot->domains[i]) return ce_error(o->error,domain->offset,"unknown binder sort at position %zu",i);
        type=child(type,1);
    }
    slot->sort=value_sort(o,t,type,&slot->collection);
    return slot->sort || ce_error(o->error,type->offset,"unknown argument sort");
}

static CeTree *clause_token(GsltReader *o, CeTree *where, const char *name) {
    CeTree *token=ce_alloc(o->arena,sizeof(*token));
    *token=(CeTree){.production=-1,.spelling=ce_cstr(o->arena,name),.offset=where->offset};
    return token;
}

static CeTree *clause_form(GsltReader *o, CeTree *where, const char *form, size_t count) {
    size_t i=0;
    while (i<o->grammar->nproductions && !ce_is(o->grammar->productions[i].label,form)) ++i;
    if (i==o->grammar->nproductions) return NULL;
    CeTree *node=ce_alloc(o->arena,sizeof(*node));
    *node=(CeTree){.symbol=o->grammar->productions[i].lhs,.production=(int)i,.offset=where->offset,
                   .len=count,.children=ce_alloc(o->arena,count*sizeof(*node->children))};
    return node;
}

#include "constructors.inc"

#include "imports.inc"
#include "inquiries.inc"
#include "clauses.inc"
#include "priorities.inc"
#include "indexed.inc"
#include "schemes.inc"

static bool resolve_carriers(GsltReader *, Theory *, const ModuleValue *);

/* A comparison in a condition adds a judgment for its sort. */
static size_t comparisons(GsltReader *o, CeTree *p) {
    size_t n=tag(o,p,"PrEquation") || tag(o,p,"PrApart");
    for (size_t i=0;i<p->len;++i) n+=comparisons(o,child(p,i));
    return n;
}

static bool read_signature(GsltReader *o, Theory *t, const ModuleValue *body) {
    CeArena *a=o->arena;
    size_t ns=0, nt=0, nr=0, nj=0, ni=0;
    bool schemes=false;
    t->operations_only=body->count!=0;
    for (size_t i=0;i<body->count;++i) {
        CeTree *b=body->blocks[i];
        if (!tag(o,b,"BOperations")) t->operations_only=false;
        if (!schemes && sort_scheme(o,b)) schemes=true;
        if (tag(o,b,"BTypes") || tag(o,b,"BExports")) ns+=child(b,0)->len;
        else if (tag(o,b,"BTerms")) nt+=constructor_count(o,child(b,0));
        else if (tag(o,b,"BInductives")) {
            CeTree *families=child(b,0);
            ns+=families->len+1;
            for (size_t j=0;j<families->len;++j) nt+=1+child(child(families,j),4)->len;
            t->indexed=true;
        } else if (tag(o,b,"BOperations")) {
            if (!ce_is(child(b,0)->spelling,"Operations"))
                return ce_error(o->error,b->offset,"expected an Operations declaration");
            nt+=child(b,1)->len;
            t->indexed=true;
        }
        else if (tag(o,b,"BRewrites") || tag(o,b,"BEquations")) {
            size_t n=clause_count(o,child(b,0));
            nr+=n;
            nj+=comparisons(o,child(b,0));
            if (o->declared && tag(o,b,"BEquations")) t->nequations+=n;
        }
        else if (tag(o,b,"BJudgments")) nj+=child(b,0)->len;
        else if (tag(o,b,"BFormation") || tag(o,b,"BReplacements")) continue;
        else if (tag(o,b,"BInferences")) ni+=clause_count(o,child(b,0));
        else return ce_error(o->error,b->offset,"uninterpreted declaration block %s",label(o,b));
    }
    if (schemes) t->indexed=true;
    /* A layout declaration introduces three token categories. The
     * vocabulary may also use the built-in literals and a sort universe. */
    size_t capacity=ns+3*nt+6;
    t->sorts=ce_alloc(a,capacity*sizeof(*t->sorts));
    if (t->operations_only) t->sorts[t->nsorts++]="Type";
    t->scalar=ce_alloc(a,capacity*sizeof(*t->scalar));
    t->exports=ce_alloc(a,ns*sizeof(*t->exports));
    t->terms=ce_alloc(a,(nt+(schemes?capacity:0))*sizeof(*t->terms));
    /* Each judgment can induce at most one negative test. */
    t->judgments=ce_alloc(a,2*nj*sizeof(*t->judgments));
    t->inference_capacity=ni+nj;
    t->inferences=ce_alloc(a,t->inference_capacity*sizeof(*t->inferences));
    t->simple_effects=!t->indexed;
    for (unsigned pass=0;pass<3;++pass) for (size_t i=0;i<body->count;++i) {
        if (pass==1 && !i) t->explicit_sorts=t->nsorts;
        if (schemes && pass==2 && !i && !declare_codes(o,t,body)) return false;
        CeTree *b=body->blocks[i];
        CeTree *rows=child(b,0);
        if (pass==2 && !schemes && tag(o,b,"BTerms") && !implicit_literals(o,t,rows)) return false;
        if (tag(o,b,"BInductives") || tag(o,b,"BOperations")) {
            if (!pass && tag(o,b,"BInductives")) {
                for (size_t j=0;j<rows->len;++j) {
                    CeTree *family=child(rows,j);
                    const char *name=name_of(o,child(family,0));
                    if (!name || known_sort(t,name))
                        return ce_error(o->error,family->offset,"duplicate indexed family");
                    t->sorts[t->nsorts++]=name;
                }
                if (!known_sort(t,"Type")) t->sorts[t->nsorts++]="Type";
            }
            if (pass==2 && !index_block(o,t,b,i)) return false;
            continue;
        }
        for (size_t j=0;j<rows->len;++j) {
            CeTree *row=child(rows,j);
            if (pass==0 && tag(o,b,"BExports")) {
                const char *name=name_of(o,child(row,row->len-1));
                if (!name) return false;
                if (!known_sort(t,name)) t->sorts[t->nsorts++]=name;
                t->exports[t->nexports++]=name;
            }
            if (pass==0 && tag(o,b,"BTypes")) {
                if (!tag(o,row,"SRow") && !tag(o,row,"SCarrier") && !tag(o,row,"SFamily"))
                    return ce_error(o->error,row->offset,"unknown carrier");
                const char *name=name_of(o,child(row,0));
                if (!name || known_sort(t,name)) return ce_error(o->error,row->offset,"duplicate or invalid sort");
                t->sorts[t->nsorts++]=name;
                if (tag(o,row,"SCarrier")) {
                    const char *kind=name_of(o,child(row,1));
                    const char **slot=same(kind,"String")?&t->string_sort:same(kind,"Int")?&t->integer_sort:
                                      same(kind,"Bool")?&t->boolean_sort:NULL;
                    if (!slot) return ce_error(o->error,row->offset,"unknown carrier");
                    if (*slot && same(kind,"String")) t->string_literal=true;
                    if (!*slot) *slot=name;
                    t->scalar[t->nsorts-1]=same(kind,"Int")?"Integer":kind;
                }
            }
            /* A constructor introduces its result sort. Parameters
             * must still refer to declared or introduced sorts. */
            if (pass==0 && tag(o,b,"BTerms") && tag(o,row,"TCoercions") && !precedence(o,t,row))
                return false;
            if (pass==1 && tag(o,b,"BTerms")) {
                if (tag(o,row,"TLayoutIndent") || tag(o,row,"TInterpolation")) {
                    for (size_t k=tag(o,row,"TLayoutIndent")?1:2;k<=3;++k) {
                        const char *cat=name_of(o,child(row,k));
                        if (!cat) return false;
                        if (!known_sort(t,cat)) t->sorts[t->nsorts++]=cat;
                    }
                }
                const char *name=introduced_sort(o,t,row);
                if (!name) continue;
                if (!known_sort(t,name)) t->sorts[t->nsorts++]=name;
            }
            if (pass==2 && tag(o,b,"BTerms")) {
                size_t start=t->nterms;
                if (schemes && coded_constructor(o,row)) {
                    if (!scheme_constructor(o,t,row)) return false;
                } else if (!declaration(o,t,row)) return false;
                for (size_t k=start;k<t->nterms;++k) t->terms[k].introduced=i;
            }
        }
    }
    if (!resolve_carriers(o,t,body)) return false;
    for (size_t i=0;i<t->nterms;++i) nr+=t->terms[i].ncontexts;
    t->rules=ce_alloc(a,nr*sizeof(*t->rules));
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=&t->terms[i];
        if (c->flatten) t->simple_effects=false;
        if (!c->unit) continue;
        Constructor *u=constructor(t,c->unit);
        if (!u || u->arity || !same(u->sort,c->sort))
            return ce_error(o->error,body->where->offset,"ill-sorted unit");
        t->simple_effects=false;
    }
    return (!t->indexed || indexed_declarations(o,t,body)) && check_priorities(o,t,body);
}

#include "laws.inc"

static const char *signature(GsltReader *o, Theory *t) {
    CeArena *a = o->arena;
    /* A large generated language has thousands of formers. Keep one
     * output buffer instead of retaining a copy of every prefix. */
    char *data=NULL;
    size_t bytes=0;
    FILE *out=open_memstream(&data,&bytes);
    if (!out) return NULL;
    fputs("(step one)\n(native-binder lam)\n",out);
    if (t->received) {
        const char *marker=quote(a,t->received), *sort=quote(a,t->quotation->sort);
        fprintf(out,"(result-sort %s %s)\n(congruence %s 0 %s)\n",marker,sort,marker,sort);
    }
    for (size_t j=0; j<t->nterms; ++j) {
        if (t->universe && j==t->nkinds) code_operators(a,t,out);
        Constructor *c = &t->terms[j];
        const char *n = quote(a,c->name);
        if (c->telescope) {
            fprintf(out,"(telescope %s %s)\n",n,c->telescope->text);
            continue;
        }
        bool result=conversion(t,c->sort)!=NULL, telescope_needed=result;
        for (size_t i=0;i<c->arity;++i) if (needs_formation(t,c->args[i])) telescope_needed=true;
        if (telescope_needed && !c->element)
            fprintf(out,"(telescope %s %s)\n",n,telescope(a,t,c));
        else fprintf(out,"(result-sort %s %s)\n",n,quote(a,c->sort));
        if (c->element) continue;
        for (size_t i=0; i<c->arity; ++i) {
            Slot p = c->args[i];
            if (result || needs_formation(t,p)) continue;
            const char *type=c->wrapped?c->wrapped->sort:slot_type(a,p,0,t);
            if (p.levels && !p.function && !t->universe) {
                const char *domain=wire_sort(a,t,p.domains[0]);
                if (p.variadic) domain=ce_format(a,"(Multi %s)",domain);
                type=ce_format(a,"%s (body %s)",type,domain);
            }
            fprintf(out,"(congruence %s %zu %s)\n",n,i,type);
        }
    }
    if (t->universe && t->nterms==t->nkinds) code_operators(a,t,out);
    for (size_t i=0;i<t->nterms;++i) {
        const Constructor *c=t->terms+i;
        if (!c->element || c->telescope) continue;
        fprintf(out,"(collection %s %s (rest (%s %s)) (sort %s)",quote(a,c->name),
                collection_word(c->kind),collection_type(c->kind),wire_sort(a,t,c->element),quote(a,c->sort));
        if (c->flatten) fputs(" flatten",out);
        if (c->unit) fprintf(out," (unit (%s))",quote(a,c->unit));
        fputs(")\n",out);
    }
    bool ok=!ferror(out);
    if (fclose(out)) ok=false;
    const char *result=ok?(const char *)ce_text(a,(unsigned char *)data,bytes).data:NULL;
    free(data);
    return result;
}

/* A capture keeps its typed dependencies, innermost first. The emitted
 * names are distinct within one telescope, even if hints shadow. */
typedef struct RuleBinder {
    const char *sort, *hint, *token;
    Constructor *owner;
    size_t depth;
    struct RuleBinder *outer;
    bool reopened, supplied;
} RuleBinder;

typedef struct Site {
    const char *name;
    RuleBinder *scope;
    struct Site *next;
    const char *sort;
    /* A whole function can be demanded directly at a test port. */
    const Slot *formal;
    bool asked;
} Site;

typedef struct Var {
    struct Var *next;
    struct Var *equal;
    const char *name, *sort;
    RuleBinder *capture;
    const Slot *formal;
    const char *token;
    bool bound, used, pending_sort, offered, declared, support_only, one_sided;
    bool deferred_dependency;
    Collection collection;
    const char *element;
    struct Member *local;
    struct Implicit *inferred;
    size_t input_rests, output_rests, uses;
    size_t port;
} Var;
typedef struct Member {
    const char *name, *token, *sort;
    size_t surrounding, variables;
    RuleBinder *scope;
    struct Member *outer;
} Member;
typedef struct Offer {
    Var *variable;
    struct Offer *next;
} Offer;
/* A value used only in support tests can be replaced there by a new
 * bound name. It still needs an inhabitant at the original type, in
 * the rule or inside the single member test that requires it. */
typedef struct Support {
    Var *value;
    RuleBinder *dependency;
    RuleBinder *place;
    struct Support *next;
} Support;
typedef struct Exclusion {
    const char *binder, *variable;
    CeTree *premise;
    struct Exclusion *next;
    size_t inside;
    bool seen, lexical;
} Exclusion;
typedef struct {
    GsltReader *o;
    Theory *theory;
    Var *vars, *world, *issued;
    Rule *row;
    RuleBinder *scope;
    Member *members;
    struct Guard *guard;
    Support *support;
    const char *witnesses;
    size_t tests;
    Site *sites;
    struct Sign *signs;
    SortScope sorts;
    IndexType **parameters;
    bool *bound_sorts, *needed_sorts;
    struct SchemeUse *instances;
    struct Implicit *implicit;
    struct PendingCall *pending;
    bool result_terms, operand, whole_function;
    bool answer_slot;
    struct InferencePlace *places, *asking;
    struct SortName *locals;
    struct CarrierReadings *readings;
    IndexType *source_arrow;
    const char *rule;
    bool equation, scoped, inference, result, request, sites_changed, asks, relation_reply;
    bool rewrite_pattern;
    size_t ports, block;
    CeTree *conditions, *excluding;
    Exclusion *exclusions;
} Frame;

typedef struct {
    const char *text, *sort;
    RuleView *view;
    Var *variable;
    /* A literal at the root has no chosen operator in the source.
     * Keep its rendered members separate until the carrier is chosen. */
    const char *members;
} Term;

/* Quantifiers and opened binder scopes surround a single typed premise.
 * The variables offered before it are shared by all of its members. */
typedef struct Guard {
    CeTree *source;
    const char *open, *close, *verb, *text;
    Term left, right;
    PremiseView *view;
    Offer *offers;
    Judgment *relation;
    const char *arguments;
    RuleBinder *opened;
    const char *values;
    size_t test;
} Guard;
static Var *lookup(Frame *f, const char *name) {
    for (Var *v=f->vars; v; v=v->next) if (same(v->name,name)) return v;
    return NULL;
}

static Support *tested_value(Frame *f, const Var *v) {
    if (!v) return NULL;
    for (Support *s=f->support;s;s=s->next) if (s->value==v) return s;
    return NULL;
}

static Support *tested_binder(Frame *f, const RuleBinder *binder) {
    for (Support *s=f->support;s;s=s->next)
        if (s->dependency && (s->dependency==binder || same(s->dependency->hint,binder->hint))) return s;
    return NULL;
}

static void require_shared(Frame *, Var *);
#include "binding.inc"
#include "reservation.inc"

typedef struct {
    Collection kind;
    CeTree *members, *rest;
} CollectionPattern;

static CollectionPattern collection_pattern(GsltReader *o, CeTree *p) {
    static const struct { Collection kind; const char *items,*withRest,*only,*empty; } shapes[]={
        {BAG,"PBag","PBagRest","PRestOnly","PEmpty"},
        {SET,"PSet","PSetRest","PSetRestOnly","PSetEmpty"},
        {VECTOR,"PVec","PVecRest","PVecRestOnly","PVecEmpty"}
    };
    for (size_t i=0;i<sizeof(shapes)/sizeof(*shapes);++i) {
        Collection k=shapes[i].kind;
        if (tag(o,p,shapes[i].items)) return (CollectionPattern){k,child(p,0),NULL};
        if (tag(o,p,shapes[i].withRest)) return (CollectionPattern){k,child(p,0),child(p,1)};
        if (tag(o,p,shapes[i].only)) return (CollectionPattern){k,NULL,child(p,0)};
        if (tag(o,p,shapes[i].empty)) return (CollectionPattern){k,NULL,NULL};
    }
    return (CollectionPattern){0};
}

static Constructor *literal_at(Theory *, size_t, Collection, const char *);
#include "actuals.inc"

/* Resolve literals at their declaration, before joining or extending
 * theories. A later constructor can require a named argument but cannot
 * change the operation chosen by an earlier rewrite or inference. */
static bool sees_block(Theory *t, size_t at, size_t block) {
    if (at>=t->nblocks || block>=t->nblocks) return false;
    BlockOrigin *scope=t->origins[at];
    for (size_t i=0;i<scope->before;++i)
        if (scope->prefix[i]==t->origins[block]) return true;
    return false;
}

static bool has_literal(GsltReader *o, CeTree *p) {
    if (collection_pattern(o,p).kind) return true;
    for (size_t i=0;i<p->len;++i) if (has_literal(o,child(p,i))) return true;
    return false;
}

static bool literal_carrier(const Theory *t, const Constructor *c) {
    if (!c->kind || c->bare) return true;
    for (size_t j=0;j<t->nterms;++j) {
        const Constructor *p=t->terms+j;
        if (p!=c && c->kind==p->kind && same(c->sort,p->sort)) return false;
    }
    return true;
}

static bool resolve_carriers(GsltReader *o, Theory *t, const ModuleValue *body) {
    t->origins=body->origins;
    t->nblocks=body->count;
    if (!t->collections) return true;
    bool *keep=ce_alloc(o->arena,t->nterms*sizeof(*keep));
    for (size_t i=0;i<t->nterms;++i) keep[i]=literal_carrier(t,t->terms+i);
    for (size_t k=0;k<body->count;++k) {
        CeTree *b=body->blocks[k];
        bool ends=tag(o,b,"BRewrites") || tag(o,b,"BEquations");
        if ((!ends && !tag(o,b,"BInferences")) || !has_literal(o,b)) continue;
        bool endpoint[VECTOR+1]={0};
        CeTree *rows=child(b,0);
        for (size_t j=0;ends && j<rows->len;++j) {
            CeTree *r=child(rows,j);
            if (r->len<2) continue;
            for (size_t l=r->len-2;l<r->len;++l)
                endpoint[collection_pattern(o,child(r,l)).kind]=true;
        }
        for (size_t i=0;i<t->nterms;++i) {
            Constructor *c=t->terms+i;
            if (keep[i] || !sees_block(t,k,c->introduced)) continue;
            bool peer=false, marked=false;
            for (size_t j=0;j<t->nterms;++j) {
                Constructor *p=t->terms+j;
                if (i==j || c->kind!=p->kind || !same(c->sort,p->sort) ||
                    !sees_block(t,k,p->introduced)) continue;
                peer=true;
                marked|=p->bare;
            }
            if (!marked && peer && endpoint[c->kind])
                return ce_error(o->error,b->offset,"ambiguous bare %s at sort %s",
                                collection_word(c->kind),c->sort);
            if (!peer) keep[i]=true;
        }
    }
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=t->terms+i;
        if (!keep[i]) {
            if (c->unit || c->flatten)
                return ce_error(o->error,body->where->offset,"wrapped constructor %s has a collection law",c->name);
            c->wrapped=structural_collection(o,t,c->kind,c->element,false);
            c->element=NULL;
            c->kind=COLLECTION_NONE;
        } else if (c->kind==BAG && (!t->bag || (c->flatten && c->unit))) t->bag=c;
    }
    return true;
}

static Constructor *literal_at(Theory *t, size_t block, Collection kind, const char *sort) {
    if (!kind || block>=t->nblocks) return collection_at(t,kind,sort);
    if (sort) for (Constructor *c=t->carriers;c;c=c->next_carrier)
        if (c->kind==kind && same(sort,c->sort)) return c;
    Constructor *head=NULL;
    bool tie=false;
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=t->terms+i;
        if (c->kind!=kind || (sort && !same(sort,c->sort)) || !sees_block(t,block,c->introduced)) continue;
        if (!head || (c->bare && !head->bare)) { head=c; tie=false; }
        else if (head->bare==c->bare) tie=true;
    }
    if (!head && !sort) for (Constructor *c=t->carriers;c;c=c->next_carrier) {
        if (c->kind!=kind) continue;
        if (head) return NULL;
        head=c;
    }
    return tie?NULL:head;
}

/* A bare literal selects a carrier at its own occurrence. Matched
 * literal endpoints of one rule share the choice. The alternatives
 * below have the same element sort. Each named result sort retains
 * its own formation and the shared structural case occurs once. */
typedef struct CarrierChoice {
    size_t index, count;
    struct CarrierChoice *prior, *next;
} CarrierChoice;

typedef struct CarrierReadings {
    CarrierChoice *first, *last, *cursor;
    CarrierChoice *root_choice;
    Constructor *endpoint;
    const char **domains;
    size_t ndomains;
    Rule structural;
    bool converted, emitted;
} CarrierReadings;

static bool next_reading(CarrierReadings *plan) {
    for (CarrierChoice *c=plan->last;c;c=c->prior) {
        if (++c->index<c->count) {
            plan->cursor=plan->first;
            plan->endpoint=NULL;
            plan->root_choice=NULL;
            return true;
        }
        c->index=0;
    }
    return false;
}

static CarrierChoice *select_reading(GsltReader *o, CarrierReadings *plan, size_t count) {
    CarrierChoice *choice=plan->cursor;
    if (!choice) {
        choice=ce_alloc(o->arena,sizeof(*choice));
        *choice=(CarrierChoice){.count=count,.prior=plan->last};
        if (plan->last) plan->last->next=choice;
        else plan->first=choice;
        plan->last=choice;
    }
    if (choice->count!=count || choice->index>=count) return NULL;
    plan->cursor=choice->next;
    return choice;
}

static Constructor *carrier_reading(Frame *f, CeTree *at, Collection kind, const char *sort) {
    CarrierReadings *plan=f->readings;
    if (!plan || !kind) return NULL;
    Theory *t=f->theory;
    if (sort && sort_carrier(t,sort)) return NULL;
    if (f->row && plan->endpoint && at==child(f->row->declaration,f->row->declaration->len-1))
        return kind==plan->endpoint->kind?plan->endpoint:NULL;
    size_t count=0;
    Constructor *first=NULL, *selected=NULL;
    CarrierChoice *choice=plan->cursor;
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=t->terms+i;
        if (c->kind!=kind || (sort && !same(sort,c->sort)) || !sees_block(t,f->block,c->introduced)) continue;
        if (!c->bare) continue;
        if (!first) first=c;
        else if (!same(first->element,c->element)) return NULL;
        if (count==(choice?choice->index:0)) selected=c;
        ++count;
    }
    if (count<2) return NULL;
    if (f->guard && f->guard->verb && !sort) return first;
    bool source=f->row && at==f->row->source;
    CeTree *target=f->row && f->row->declaration?
        child(f->row->declaration,f->row->declaration->len-1):NULL;
    if (!sort && (source || at==target) && !f->row->equation) {
        CollectionPattern literal=collection_pattern(f->o,at);
        CeTree *other=source?target:f->row->source;
        if (!literal.rest && (!literal.members || !literal.members->len) &&
            !collection_pattern(f->o,other).kind) return first;
    }
    if (!selected || !(choice=select_reading(f->o,plan,count))) return NULL;
    if (source) plan->endpoint=selected;
    if (source || at==target) plan->root_choice=choice;
    return selected;
}

static bool pattern(Frame *, CeTree *, const char *, bool, Term *);

static bool block_width(GsltReader *o, CeTree *p, size_t *width) {
    if (tag(o,p,"PMulti")) *width=child(p,0)->len;
    else if (tag(o,p,"PMultiEmpty")) *width=0;
    else if (!tag(o,p,"PMultiAnon") || !binder_index(child(p,0),width)) return false;
    return *width<=UINT32_MAX;
}

static bool supplied_function(GsltReader *o, CeTree *arg, Slot slot) {
    return tag(o,arg,"PApplyFormal") && !slot.variadic && (slot.function ||
        (slot.type && slot.type->form==INDEX_FUNCTION && !slot.binder));
}

static bool open_field(Frame *f, CeTree **body, Constructor *owner, Slot slot) {
    GsltReader *o=f->o;
    CeTree *arg=*body;
    if (supplied_function(o,arg,slot)) return true;
    if (tag(o,arg,"PVar")) {
        Var *v=lookup(f,name_of(o,child(arg,0)));
        if (slot.function || (v && v->formal && same_slot(*v->formal,slot))) return true;
    }
    if (slot.variadic) {
        if (tag(o,arg,"PVar")) return true;
        size_t width;
        if (!block_width(o,arg,&width))
            return ce_error(o->error,arg->offset,"expected an explicit binder block in %s",f->rule);
        for (size_t j=0;j<width;++j) {
            const char *hint=tag(o,arg,"PMulti")?name_of(o,child(child(arg,0),j)):NULL;
            f->scope=local_binder(f,slot.domains[0],hint,owner);
        }
        arg=child(arg,arg->len-1);
    }
    /* A fixed telescope can open several consecutive domains at once.
     * The order of the domains is independent of the written grouping. */
    for (size_t d=slot.variadic?1:0;d<slot.levels;) {
        CeTree *names=NULL;
        size_t n=1;
        bool single=tag(o,arg,"PBinder");
        if (tag(o,arg,"PMulti")) {
            names=child(arg,0);
            n=names->len;
        } else if (tag(o,arg,"PMultiAnon")) {
            if (!binder_index(child(arg,0),&n)) n=0;
        } else if (!single && tag(o,arg,"PVar")) {
            /* A body variable in a fixed abstraction field receives
             * the remaining domains from its declaration. */
            while (d<slot.levels) f->scope=local_binder(f,slot.domains[d++],NULL,owner);
            break;
        } else if (!single && !tag(o,arg,"PBinderAnon")) {
            return ce_error(o->error,arg->offset,"expected an abstraction in %s",f->rule);
        }
        if (!n || n>slot.levels-d)
            return ce_error(o->error,arg->offset,"binder group does not fit the field in %s",f->rule);
        for (size_t j=0;j<n;++j) {
            CeTree *key=names?child(names,j):single?child(arg,0):NULL;
            const char *hint=key?name_of(o,key):NULL;
            if (key && !hint) return false;
            f->scope=local_binder(f,slot.domains[d++],hint,owner);
        }
        arg=child(arg,arg->len-1);
    }
    *body=arg;
    return true;
}

#include "sections.inc"
#include "sites.inc"

static bool formal_application(Frame *, CeTree *, const char *, const Slot *, bool, Term *);

/* A method over a dependent telescope takes the slots of that
 * telescope in declaration order. Reopening it below another binder
 * changes neither the method nor its arguments. The ordinary arrow
 * case keeps a function as a value, including an opaque function. */
static bool indexed_function_value(Frame *f, CeTree *arg, Slot slot, Var *v, const char *name,
                                   bool bind, Term *part) {
    GsltReader *o=f->o;
    CeArena *a=o->arena;
    if (name && !v && bind && !f->scope && !constructor(f->theory,name)) {
        Slot *formal=ce_alloc(a,sizeof(*formal));
        *formal=slot;
        v=ce_alloc(a,sizeof(*v));
        *v=(Var){.name=name,.sort=slot.sort,.formal=formal,.token=name,.next=f->vars};
        f->vars=v;
    }
    if (!v || !v->formal || !same_slot(*v->formal,slot) || (!bind && !v->bound))
        return ce_error(o->error,arg->offset,"incompatible function field in %s",f->rule);
    v->bound=true;
    if (!bind) v->used=true;
    ++v->uses;
    const char *text=ce_format(a,"$%s",v->token?v->token:name);
    if (slot.type->form==INDEX_FUNCTION) {
        *part=(Term){.sort=slot.sort,.text=text};
        return true;
    }
    f->scoped=true;
    text=ce_format(a,"(@apply %s",text);
    Frame body=*f;
    for (size_t i=0;i<slot.levels;++i) {
        body.scope=local_binder(&body,slot.domains[i],slot.names[i],NULL);
        text=ce_format(a,"%s %s",text,body.scope->token);
    }
    text=ce_format(a,"%s)",text);
    for (RuleBinder *b=body.scope;b!=f->scope;b=b->outer) text=ce_format(a,"(%s. %s)",b->token,text);
    *part=(Term){.sort=slot.sort,.text=text};
    return true;
}

static bool slot_pattern(Frame *f, CeTree *arg, Constructor *owner, Slot slot, bool bind, Term *part) {
    GsltReader *o=f->o;
    collection_instance(o,f->theory,slot.type,slot.actual);
    if (!slot.levels) return pattern(f,arg,slot.sort,bind,part);
    if (supplied_function(o,arg,slot))
        return formal_application(f,arg,slot.sort,&slot,bind,part);
    if (tag(o,arg,"PSubst"))
        return section_application(f,arg,slot.sort,owner,&slot,bind,part);
    if (!f->inference && tag(o,arg,"PVar")) {
        const char *name=name_of(o,child(arg,0));
        Var *v=lookup(f,name);
        if (name && slot.type && slot.type->form==INDEX_SECTION && !slot.variadic &&
            !scope_name(f->scope,name) && ((!f->scope && !v && bind) || (v && v->formal)))
            return indexed_function_value(f,arg,slot,v,name,bind,part);
        if (slot.function && !v && bind && !constructor(f->theory,name)) {
            Slot *formal=ce_alloc(o->arena,sizeof(*formal));
            *formal=slot;
            v=ce_alloc(o->arena,sizeof(*v));
            *v=(Var){.name=name,.sort=slot.sort,.formal=formal,.token=name,.next=f->vars};
            f->vars=v;
        }
        if (v && v->formal && same_slot(*v->formal,slot) && !scope_name(f->scope,name)) {
            bool outer=f->whole_function;
            f->whole_function=true;
            bool ok=variable(f,child(arg,0),slot.sort,bind || (f->guard && v->declared),part);
            f->whole_function=outer;
            return ok;
        }
        if (slot.function)
            return ce_error(o->error,arg->offset,"expected a function of the declared argument type");
    }
    /* A function port can receive a function as a value. An explicit
     * section, in contrast, opens fresh locals over a captured body. */
    if (slot.type && slot.type->form==INDEX_FUNCTION && tag(o,arg,"PVar") && !f->scope) {
        const char *name=name_of(o,child(arg,0));
        return indexed_function_value(f,arg,slot,name?lookup(f,name):NULL,name,bind,part);
    }
    if (f->inference && tag(o,arg,"PVar")) {
        const char *name=name_of(o,child(arg,0));
        Var *v=lookup(f,name);
        if (!scope_name(f->scope,name) && v && v->formal && same_slot(*v->formal,slot)) {
            *part=(Term){.text=ce_format(o->arena,"$%s",v->token),.sort=slot.sort};
            return true;
        }
    }
    size_t width=0;
    if (slot.variadic && !block_width(o,arg,&width))
        return ce_error(o->error,arg->offset,"expected a block or a variable of block sort in %s",f->rule);
    RuleBinder *outside=f->scope;
    f->scoped=true;
    if (!open_field(f,&arg,owner,slot)) return false;
    if (!pattern(f,arg,slot.sort,bind,part)) return false;
    while (f->scope!=outside) {
        part->text=ce_format(o->arena,"(%s. %s)",f->scope->token,part->text);
        f->scope=f->scope->outer;
    }
    if (slot.variadic) part->text=ce_format(o->arena,"(@bind %zu %s)",width,part->text);
    if (!o->declared || !f->equation || slot.variadic) part->view=NULL;
    return true;
}

static RuleBinder *formal_local(Frame *f, CeTree *arg) {
    size_t index;
    if (tag(f->o,arg,"PVar")) return scope_name(f->scope,name_of(f->o,child(arg,0)));
    if (tag(f->o,arg,"PIndex") && binder_index(child(arg,0),&index)) return scope_at(f->scope,index);
    return NULL;
}

/* Only an application to distinct local names determines a function. */
static bool selects_locals(Frame *f, CeTree *args) {
    for (size_t i=0;i<args->len;++i) {
        RuleBinder *b=formal_local(f,child(child(args,i),0));
        if (!b) return false;
        for (size_t j=0;j<i;++j) if (formal_local(f,child(child(args,j),0))==b) return false;
    }
    return true;
}

/* Explicit higher-order arguments are themselves terms in the current
 * context. Their order is part of the inference, even at equal sorts. */
static bool formal_application(Frame *f, CeTree *p, const char *expected, const Slot *residual,
                               bool bind, Term *out) {
    GsltReader *o=f->o;
    const char *name=name_of(o,child(p,0));
    Var *v=lookup(f,name);
    CeTree *args=child(p,1);
    if (!v && bind && expected && args->len && !f->inference && f->scope && !scope_name(f->scope,name)) {
        Slot *formal=ce_alloc(o->arena,sizeof(*formal));
        formal->sort=expected;
        formal->levels=args->len+(residual?residual->levels:0);
        formal->domains=ce_alloc(o->arena,formal->levels*sizeof(*formal->domains));
        if (residual) memcpy(formal->domains+args->len,residual->domains,
                             residual->levels*sizeof(*formal->domains));
        for (size_t i=0;i<args->len;++i) {
            RuleBinder *b=formal_local(f,child(child(args,i),0));
            if (!b) return ce_error(o->error,p->offset,"missing local argument of %s in %s",name,f->rule);
            formal->domains[i]=b->sort;
        }
        v=ce_alloc(o->arena,sizeof(*v));
        *v=(Var){.name=name,.sort=expected,.formal=formal,.token=name,.next=f->vars};
        f->vars=v;
    }
    size_t count=args->len;
    size_t arity=v && v->formal?v->formal->levels:v && v->capture?v->capture->depth:0;
    Support *fresh=tested_value(f,v);
    /* Either side of an explicit law can apply a function that only the
     * condition determines, as it can use such a value. */
    bool side=f->equation && (o->declared || f->theory->explicit_equations) && !f->guard && v && v->declared;
    if (!v || (v->formal && v->formal->variadic) || (!v->bound && !bind && !side && !f->result && !fresh) ||
        !count || arity!=count+(residual?residual->levels:0) || (residual && (!v->formal || fresh)))
        return ce_error(o->error,p->offset,"unbound or mistyped application of %s in %s",name,f->rule);
    if (v->local && v->local->scope)
        return ce_error(o->error,p->offset,"a value for each member cannot leave out a binder around the test in %s",f->rule);
    if (v->one_sided && f->guard) require_shared(f,v);
    if (!v->bound && f->result) {
        v->bound=true;
        v->offered=true;
    }
    /* A pattern can introduce a higher-order unknown only over a
     * selection of distinct local binders. Occurrences in a premise
     * can then supply arbitrary well-typed arguments in that order. */
    bool supplied=!v->bound && !fresh && v->declared && v->formal &&
        ((bind && !f->scope) || (side && !selects_locals(f,args)));
    bool capture=!v->bound && !fresh && !supplied;
    bool repeated=false;
    RuleBinder **selected=capture?ce_alloc(o->arena,count*sizeof(*selected)):NULL;
    const char *function=ce_format(o->arena,"$%s",v->token?v->token:name);
    if (fresh) {
        Frame local=*f;
        if (!fresh->place || !v->formal) return ce_error(o->error,p->offset,"expected a simple function result");
        function=fresh->place->token;
        for (size_t i=0;i<count;++i)
            local.scope=local_binder(&local,v->formal->domains[i],NULL,NULL);
        for (RuleBinder *b=local.scope;b!=f->scope;b=b->outer)
            function=ce_format(o->arena,"(%s. %s)",b->token,function);
    }
    const char *text=ce_format(o->arena,"(@apply %s",function);
    const char **values=v->formal && v->formal->type ? ce_alloc(o->arena,arity*sizeof(*values)):NULL;
    for (size_t i=0;i<count;++i) {
        const char *domain=v->formal?v->formal->domains[i]:scope_at(v->capture,i)->sort;
        if (values) domain=gslt_instance_slot(o->arena,f->theory,*v->formal,v->formal->actual,values).domains[i];
        Term value;
        CeTree *arg=child(child(args,i),0);
        if (capture) {
            RuleBinder *b=formal_local(f,arg);
            if (!bound_term(f,arg,b,domain,&value)) return false;
            for (size_t j=0;j<i;++j) if (selected[j]==b) {
                if (!v->declared || f->guard || !bind || !f->row)
                    return ce_error(o->error,arg->offset,"repeated binder dependency for %s",name);
                repeated=true;
            }
            selected[i]=b;
        } else {
            bool outer=f->operand;
            f->operand=true;
            if (!pattern(f,arg,domain,supplied,&value)) return false;
            f->operand=outer;
        }
        if (values) values[i]=value.text;
        text=ce_format(o->arena,"%s %s",text,value.text);
    }
    if (repeated) v->deferred_dependency=true;
    else if (capture || supplied) { v->bound=true; f->scoped=true; }
    else v->used=true;
    ++v->uses;
    /* Application consumes just the named arguments. A function port
     * must still agree with the entire remaining telescope. */
    Slot result=values?gslt_instance_slot(o->arena,f->theory,*v->formal,v->formal->actual,values):
                       v->formal?*v->formal:(Slot){.sort=v->sort};
    if (residual) {
        result.levels-=count;
        result.domains+=count;
        if (!same_slot(*residual,result))
            return ce_error(o->error,p->offset,"incompatible partial application of %s in %s",name,f->rule);
    }
    const char *sort=result.sort;
    if (expected && !same(expected,sort))
        return ce_error(o->error,p->offset,"mistyped result of %s in %s",name,f->rule);
    *out=(Term){.sort=sort,.text=ce_format(o->arena,"%s)",text)};
    return true;
}

/* Only bare, undeclared names can be mistaken for a printed constant.
 * The left argument of a freshness condition is always a name. */
static bool unambiguous_variable(Frame *f, CeTree *at, const char *name) {
    for (size_t i=0;i<f->theory->nterms;++i) {
        Constructor *c=&f->theory->terms[i];
        if (c->introduced>=f->block || !same(c->word,name)) continue;
        for (size_t j=0;f->conditions && j<f->conditions->len;++j) {
            CeTree *p=child(f->conditions,j);
            if (tag(f->o,p,"PrFresh") && ce_is(child(p,0)->spelling,name)) return true;
        }
        return ce_error(f->o->error,at->offset,
            "undeclared name %s in %s is written like constructor %s",name,f->rule,c->name);
    }
    return true;
}



#include "abstraction.inc"

static bool pattern(Frame *f, CeTree *p, const char *expected, bool bind, Term *out) {
    GsltReader *o=f->o;
    CeArena *a=o->arena;
    Theory *t=f->theory;
    *out=(Term){0};
    Constructor *literal=NULL;
    if ((t->indexed || tag(o,p,"PMulti") || tag(o,p,"PMultiAnon")) && !f->scope && f->row &&
        (p==f->row->source || p==child(f->row->declaration,f->row->declaration->len-1)) &&
        (tag(o,p,"PBinder") || tag(o,p,"PBinderAnon") || tag(o,p,"PMulti") || tag(o,p,"PMultiAnon")))
        return indexed_abstraction(f,p,expected,bind,out);
    if (tag(o,p,"PBinder") || tag(o,p,"PBinderAnon"))
        return abstraction_endpoint(f,p,expected,bind,out);
    if (tag(o,p,"PVar")) {
        const char *name=name_of(o,child(p,0));
        RuleBinder *b=scope_name(f->scope,name);
        Member *m=member_named(f,name);
        Var *v=lookup(f,name);
        if (m && (!b || b->depth<=m->surrounding)) {
            if (expected && !same(m->sort,expected))
                return ce_error(o->error,p->offset,"wrong sort for collection member %s",name);
            *out=(Term){.sort=m->sort,.text=m->token};
            return true;
        }
        if (b && !(b->reopened && v && v->declared)) return bound_term(f,p,b,expected,out);
        if (v) {
            if (v->inferred) return open_parameter(f,p,v,expected,out);
            if (!expected && v->bound && v->formal && v->formal->levels && !v->capture &&
                f->guard && tag(o,f->guard->source,"PrFresh")) {
                v->used=true;
                *out=(Term){.sort=function_domain(o,t,*v->formal),
                            .text=ce_format(a,"$%s",v->token?v->token:name)};
                return true;
            }
            /* A captured remainder can also be returned as a value. At
             * that occurrence its sort is the structural collection. */
            if (v->collection) structural_collection(o,t,v->collection,v->element,true);
            return variable(f,child(p,0),expected,bind,out);
        }
        literal=constructor(t,name);
        if (nullary_at_source(literal) && literal->introduced>f->block)
            return ce_error(o->error,p->offset,"constant %s is declared after its use in %s",name,f->rule);
        if (!nullary_at_source(literal)) {
            if (!unambiguous_variable(f,p,name)) return false;
            /* A supplied operand can read any already scoped name.
             * Its position does not introduce a new rule parameter. */
            if (f->operand && f->request && !site_of(f,name))
                return ce_error(o->error,p->offset,"unbound operand %s in %s",name,f->rule);
            return variable(f,child(p,0),expected,bind,out);
        }
    }
    if (tag(o,p,"PApplyFormal")) return formal_application(f,p,expected,NULL,bind,out);
    if (tag(o,p,"PIndex")) {
        size_t index;
        if (!binder_index(child(p,0),&index)) return ce_error(o->error,p->offset,"invalid binder index");
        return bound_term(f,p,scope_at(f->scope,index),expected,out);
    }
    if (!f->issued && !o->reflect && tag(o,p,"PSubst") &&
        !tag(o,child(p,0),"PVar")) return section_application(f,p,expected,NULL,NULL,bind,out);
    /* A positive judgment can bind other arguments while reading an
     * application of a body already captured in the source. */
    if ((!bind || (f->guard && f->request)) && (tag(o,p,"PInstantiate") || tag(o,p,"PSubst"))) {
        bool written=tag(o,p,"PInstantiate");
        size_t index=0;
        CeTree *body=child(p,written?2:0), *arg=child(p,written?0:1);
        const char *hint=NULL;
        if (!written && tag(o,body,"PBinder")) {
            hint=name_of(o,child(body,0));
            body=child(body,1);
        }
        if (!tag(o,body,"PVar") || (written && !binder_index(child(p,1),&index)))
            return ce_error(o->error,p->offset,"expected a captured body and an index for substitution");
        const char *name=name_of(o,child(body,0));
        Var *v=lookup(f,name);
        if (!written && !hint && v && v->formal && v->formal->levels==1 && !v->capture) {
            CeTree *apply=clause_form(o,p,"PApplyFormal",2), *item=clause_form(o,p,"CArg",1);
            if (!apply || !item) return false;
            child(item,0)=arg;
            child(apply,0)=child(body,0);
            child(apply,1)=list_of(o,p,1);
            child(child(apply,1),0)=item;
            return formal_application(f,apply,expected,NULL,false,out);
        }
        RuleBinder *slot=!v?NULL:hint?scope_name(v->capture,hint):scope_at(v->capture,index);
        if (!slot || scope_name(f->scope,name) || (hint && scope_name(slot->outer,hint)))
            return ce_error(o->error,p->offset,"unscoped or mistyped substitution in %s",f->rule);
        /* When other arguments also change names, the declaration
         * compiler must construct their explicit substitution spine. */
        if (o->declared && hint)
            for (RuleBinder *b=v->capture;b;b=b->outer)
                if (b!=slot && !scope_name(f->scope,b->hint) && !tested_binder(f,b)) return false;
        Term value;
        if (!pattern(f,arg,slot->sort,false,&value)) return false;
        if (v->one_sided && f->guard) require_shared(f,v);
        v->used=true;
        if (f->issued && value.view && value.view->port==f->issued->port) {
            Rule *rule=f->row;
            Constructor **opens=ce_alloc(a,(rule->nopens+1)*sizeof(*opens));
            if (rule->nopens) memcpy(opens,rule->opens,rule->nopens*sizeof(*opens));
            rule->opens=opens;
            rule->opens[rule->nopens++]=slot->owner;
        }
        if (same(o->reflect,f->rule) && t->received)
            value.text=ce_format(a,"(%s %s)",quote(a,t->received),value.text);
        return application(f,p,v,expected,slot,value.text,f->scope,out);
    }
    CollectionPattern cp=collection_pattern(o,p);
    if (!cp.kind && !literal && !call_pattern(o,p) && !tag(o,p,"PInstance"))
        return ce_error(o->error,p->offset,"no Transform reading for %s in %s",label(o,p),f->rule);
    GsltOperands op={.head=literal};
    Constructor *selected=carrier_reading(f,p,cp.kind,expected);
    if (selected) op=(GsltOperands){selected,cp.members,cp.rest,true,true};
    else if (!literal && !cetta_gslt_operands(o,t,f->block,p,expected,&op))
        return ce_error(o->error,p->offset,"ambiguous or unknown constructor or wrong sort in %s",f->rule);
    Constructor *c=op.head;
    if (!c->telescope && expected && !same(expected,c->sort))
        return ce_error(o->error,p->offset,"wrong sort of %s in %s",c->name,f->rule);
    CeTree *args=op.arguments;
    size_t n=args?args->len:0;
    size_t hidden=prefix_count(c->telescope);
    const char **actuals=hidden?sort_actuals(f,p):NULL;
    if (hidden) use_sort_arguments(f,p,bind || f->equation);
    if ((!op.collection && n+hidden!=c->arity) || (hidden && !actuals) || (!hidden && tag(o,p,"PInstance")))
        return ce_error(o->error,p->offset,"arity of %s in %s",c->name,f->rule);
    if (op.collection) cp=(CollectionPattern){c->kind,args,op.rest};
    if (c->transparent) return pattern(f,child(child(args,0),0),c->sort,bind,out);
    if ((!f->equation || o->declared || f->theory->explicit_equations) && !f->inference) {
        if (!f->equation) {
            if (bind) c->inspected=true;
            else c->constructed=true;
        }
        out->view=ce_alloc(a,sizeof(*out->view));
        *out->view=(RuleView){.head=c,.arity=n+hidden,.parts=ce_alloc(a,(n+hidden)*sizeof(RuleView *))};
    }
    const char *s="";
    const char **values=c->telescope?ce_alloc(a,(n+hidden)*sizeof(*values)):NULL;
    for (size_t i=0;i<hidden;++i) {
        values[i]=actuals[i];
        s=ce_format(a,"%s %s",s,values[i]);
    }
    for (size_t i=hidden; i<n+hidden; ++i) {
        Slot slot=c->args[cp.kind?0:i];
        if (c->telescope) slot=gslt_instance_slot(a,t,slot,values,NULL);
        CeTree *arg=child(child(args,i-hidden),0);
        Term part;
        if (c->wrapped) slot.sort=c->wrapped->sort;
        if (!slot_pattern(f,arg,c,slot,bind,&part)) return false;
        /* Record the parent slot while the child is resolved. A bare
         * name can denote a constant here and a local in another rule.
         * Nested patterns, including those under binders, count too. */
        if (f->rewrite_pattern && !op.collection && part.view && part.view->head &&
            !part.view->head->structural) {
            if (!c->tested) c->tested=ce_alloc(a,c->arity*sizeof(*c->tested));
            c->tested[i]=true;
        }
        if (values) {
            values[i]=part.text;
            for (RuleBinder *b=f->scope;b;b=b->outer) if (same(part.text,b->token))
                values[i]=ce_format(a,"^%zu",f->scope->depth-b->depth);
        }
        s=ce_format(a,"%s %s",s,part.text);
        if (out->view) out->view->parts[i]=part.view;
    }
    const char *key=cp.rest?name_of(o,cp.rest):NULL;
    Member *member=key?member_named(f,key):NULL;
    RuleBinder *place=key?scope_name(f->scope,key):NULL;
    if (member && (!place || place->depth<=member->surrounding)) {
        if (!same(member->sort,structural_sort(a,t,cp.kind,c->element)))
            return ce_error(o->error,cp.rest->offset,"wrong sort for collection remainder %s",key);
        s=ce_format(a,"%s (@rest %s)",s,member->token);
    } else if (cp.rest && !tested_value(f,lookup(f,key))) {
        Term rest;
        if (!variable(f,cp.rest,structural_sort(a,t,cp.kind,c->element),bind,&rest)) return false;
        Var *tail=lookup(f,key);
        tail->collection=cp.kind;
        tail->element=c->element;
        if (bind) ++tail->input_rests;
        else ++tail->output_rests;
        s=ce_format(a,"%s (@rest %s)",s,rest.text);
    }
    if (op.literal && !expected) out->members=s;
    out->text=ce_format(a,"(%s%s)",c->structural?c->name:quote(a,c->representative),s);
    out->sort=gslt_instance_sort(a,t,c,values);
    if (expected && !same(expected,out->sort))
        return ce_error(o->error,p->offset,"the result of %s is at a different index in %s",c->name,f->rule);
    return true;
}

static bool declare_var(Frame *f, CeTree *binding) {
    GsltReader *o=f->o;
    const char *name=name_of(o,child(binding,0));
    CeTree *tp=child(binding,1);
    if (tag(o,tp,"TyArrow")) {
        if (!name || lookup(f,name))
            return ce_error(o->error,binding->offset,"invalid variable declaration in %s",f->rule);
        Slot *formal=ce_alloc(o->arena,sizeof(*formal));
        if (!clause_slot(f,tp,formal)) return false;
        Var *v=ce_alloc(o->arena,sizeof(*v));
        *v=(Var){.name=name,.sort=formal->sort,.formal=formal,.token=name,.declared=true,.next=f->vars};
        f->vars=v;
        return true;
    }
    Collection kind=tag(o,tp,"TyColl")?collection_kind(name_of(o,child(tp,0)),false):COLLECTION_NONE;
    if (kind) tp=child(tp,1);
    if (!name || lookup(f,name))
        return ce_error(o->error,binding->offset,"invalid variable declaration in %s",f->rule);
    const char *sort=clause_sort(f,tp);
    if (!sort) return ce_error(o->error,tp->offset,"unknown variable sort in %s",f->rule);
    Var *v=ce_alloc(o->arena,sizeof(*v));
    *v=(Var){.name=name,.sort=kind?structural_sort(o->arena,f->theory,kind,sort):sort,
             .collection=kind,.element=kind?sort:NULL,.declared=true,.next=f->vars};
    if (kind && f->theory->universe) structural_collection(o,f->theory,kind,sort,true);
    f->vars=v;
    return true;
}

/* An assignment to the whole telescope must exist, even if a parameter
 * occurs nowhere in the two terms. Reuse a closed constant or an actual
 * root capture of that sort. A body captured below a binder supplies
 * no such witness. A collection always contains the empty value. */
static bool needs_witness(const Frame *f, const Var *v) {
    if (v->bound || v->support_only) return false;
    if (v->formal) return true;
    Theory *t=f->theory;
    for (size_t i=0;i<t->nterms;++i)
        if (!t->terms[i].arity && same(t->terms[i].sort,v->sort)) return false;
    for (Var *u=f->vars;u;u=u->next)
        if (u->bound && !u->formal && !u->capture && !u->pending_sort && !u->offered && same(u->sort,v->sort))
            return false;
    return true;
}

/* A value offered to a premise and one offered to a conclusion have
 * the same type. A collection rest already has its structural type. */
static const char *variable_domain(Frame *f, const Var *v) {
    CeArena *a=f->o->arena;
    const char *type=v->formal?slot_type(a,*v->formal,0,f->theory):
                     v->collection?v->sort:wire_sort(a,f->theory,v->sort);
    size_t levels=v->capture?v->capture->depth:0;
    /* A member witness is chosen inside its surrounding scope. Only
     * binders introduced below the member are function arguments. */
    if (v->local && levels>=v->local->surrounding) levels-=v->local->surrounding;
    for (size_t i=levels;i--;)
        type=ce_format(a,"(Arrow %s %s)",wire_sort(a,f->theory,scope_at(v->capture,i)->sort),type);
    return type;
}

static const char *residual_domains(Frame *f) {
    CeArena *a=f->o->arena;
    const char *goals="";
    /* Variables were pushed in reverse declaration order. */
    for (Var *v=f->vars;v;v=v->next) if (v->offered || needs_witness(f,v)) {
        const char *type=variable_domain(f,v);
        goals=v->offered?ce_format(a," (inhabited %s $%s)%s",type,v->token?v->token:v->name,goals)
                        :ce_format(a," (inhabited %s)%s",type,goals);
    }
    for (size_t i=f->sorts.count;i--;) if (f->needed_sorts[i] && !f->bound_sorts[i])
        goals=ce_format(a," (inhabited %s %s)%s",quote(a,f->theory->universe),f->parameters[i]->name,goals);
    return f->witnesses?ce_format(a,"%s%s",f->witnesses,goals):goals;
}

#include "collection_rules.inc"

static void reactive_slot(GsltReader *o, Theory *t, Rule *r, Constructor *c, size_t index) {
    c->reactive[index]=true;
    r->context=true;
    r->owner=c;
    r->slot=index;
    r->to=r->from;
    Slot field=c->args[index];
    const char *domain=field.levels && !field.variadic?field.domains[0]:NULL;
    r->text=ce_format(o->arena,"(context %s %zu%s)\n",quote(o->arena,c->name),index,
        domain ? ce_format(o->arena," (body %s)",wire_sort(o->arena,t,domain)) : "");
    /* A step backwards inside a field is the same place of a reversed step. */
    r->inverse=r->text;
}

/* A single step between corresponding variables, with every other slot
 * independently arbitrary, earns a reactive position. A repeated variable
 * or a constrained sibling is a real premise and cannot be dropped. */
static bool congruence(Frame *f, Rule *r, CeTree *right, CeTree *ps) {
    GsltReader *o=f->o;
    CeTree *left=r->source;
    if (!ps || ps->len!=1 || !tag(o,child(ps,0),"PrStep")) return false;
    CeTree *result=child(child(ps,0),1);
    if (!tag(o,result,"PVar")) return false;
    const char *output=name_of(o,child(result,0));
    for (Var *v=f->vars;v;v=v->next)
        if (!same(v->name,output) && needs_witness(f,v)) return false;
    if (collection_frame(f,r,right,child(ps,0))) return true;
    if (!call_pattern(o,left) || !call_pattern(o,right) || left->len!=2 || right->len!=2 ||
        !ce_tree_equal(o->grammar,child(left,0),child(right,0))) return false;
    Constructor *c=constructor(f->theory,name_of(o,child(left,0)));
    CeTree *xs=child(left,1), *ys=child(right,1), *pr=child(ps,0);
    if (!c || c->kind || xs->len!=c->arity || ys->len!=c->arity) return false;
    size_t index=c->arity;
    const char **names=ce_alloc(o->arena,(c->arity+1)*sizeof(*names));
    size_t total=0;
    for (size_t i=0; i<c->arity; ++i) {
        CeTree *x=child(child(xs,i),0), *y=child(child(ys,i),0);
        if (c->args[i].levels>1) return false;
        if (c->args[i].levels) {
            bool unnamed=tag(o,x,"PBinderAnon") && tag(o,y,"PBinderAnon");
            bool named=tag(o,x,"PBinder") && tag(o,y,"PBinder") &&
                ce_tree_equal(o->grammar,child(x,0),child(y,0));
            if (!named && !unnamed) return false;
            x=child(x,x->len-1); y=child(y,y->len-1);
        }
        if (!tag(o,x,"PVar") || !tag(o,y,"PVar")) return false;
        names[total++]=name_of(o,child(x,0));
        Var *input=lookup(f,names[total-1]);
        if (!input || (c->args[i].levels && !input->capture)) return false;
        if (ce_tree_equal(o->grammar,x,y)) {
            if (o->declared && c->args[i].levels) return false;
            continue;
        }
        if (index!=c->arity || !ce_tree_equal(o->grammar,x,child(pr,0)) ||
            !ce_tree_equal(o->grammar,y,child(pr,1))) return false;
        names[total++]=name_of(o,child(y,0));
        Var *dst=lookup(f,names[total-1]);
        Site *site=site_of(f,names[total-1]);
        if (c->args[i].levels && site && !site->scope) return false;
        if (!dst && constructor(f->theory,names[total-1])) return false;
        if (dst && !same(dst->sort,c->args[i].sort)) return false;
        index=i;
    }
    if (index==c->arity) return false;
    for (size_t i=0;i<total;++i) for (size_t j=0;j<i;++j)
        if (same(names[i],names[j])) return false;
    reactive_slot(o,f->theory,r,c,index);
    return true;
}

static const char *at_sorts(CeArena *a, Theory *t, const char *from, const char *to) {
    const char *source=wire_sort(a,t,from);
    return same(from,to)?source:ce_format(a,"(sorts %s %s)",source,wire_sort(a,t,to));
}

/* The builtin diagonal relation may supply an output formal. The output
 * inherits the scope of its producer, never the scope of its next use. */
static bool equality_output(Frame *f, CeTree *args) {
    GsltReader *o=f->o;
    if (args->len!=2) return ce_error(o->error,args->offset,"eq needs two arguments");
    CeTree *x=child(child(args,0),0), *y=child(child(args,1),0);
    if (call_pattern(o,x) && ce_tree_equal(o->grammar,x,y)) {
        Term checked;
        return pattern(f,x,NULL,false,&checked);
    }
    if (tag(o,x,"PVar") && tag(o,y,"PVar")) {
        Var *u=lookup(f,name_of(o,child(x,0))), *v=lookup(f,name_of(o,child(y,0)));
        if ((!u || !u->bound) && v && v->bound) { u=v; y=x; }
        if (u && u->equal) u=u->equal;
        const char *id=name_of(o,child(y,0));
        v=lookup(f,id);
        if (id && u && u->bound && !u->capture && (!v || same(v->sort,u->sort))) {
            if (v && v->bound) {
                if (v==u || v->equal==u) return true;
            } else {
                Term value;
                if (!variable(f,child(y,0),u->sort,true,&value)) return false;
                lookup(f,id)->equal=u;
                return true;
            }
        }
    }
    return ce_error(o->error,args->offset,"eq needs a root input and an output of its sort");
}

#include "judgments.inc"
#include "endpoints.inc"
#include "guards.inc"
#include "conversion.inc"
#include "step_graph.inc"

/* The observation can contract a word of length one or two back to
 * the same parameter. Check the arities and the two ends of the word
 * before using it as a representation of values. */
typedef struct {
    Constructor *outer, *inner;
    CeTree *leaf;
    bool reversed;
} Contraction;

static Constructor *unary_head(GsltReader *o, Theory *t, CeTree *p) {
    if (!call_pattern(o,p) || p->len!=2 || child(p,1)->len!=1) return NULL;
    Constructor *c=constructor(t,name_of(o,child(p,0)));
    if (!c || c->arity!=1 || c->element || c->wrapped || c->telescope ||
        c->args[0].levels || c->args[0].collection) return NULL;
    return c;
}

static bool contraction(GsltReader *o, Theory *t, CeTree *left, CeTree *right, Contraction *law) {
    bool reversed=tag(o,left,"PVar");
    CeTree *leaf=reversed?left:right, *word=reversed?right:left;
    if (!tag(o,leaf,"PVar")) return false;
    Constructor *outer=unary_head(o,t,word), *inner=NULL;
    if (!outer) return false;
    CeTree *arg=child(child(child(word,1),0),0);
    if (!ce_tree_equal(o->grammar,arg,leaf)) {
        inner=unary_head(o,t,arg);
        if (!inner || !same(outer->args[0].sort,inner->sort) ||
            !ce_tree_equal(o->grammar,child(child(child(arg,1),0),0),leaf)) return false;
    }
    if (!same((inner?inner:outer)->args[0].sort,outer->sort)) return false;
    *law=(Contraction){outer,inner,leaf,reversed};
    return true;
}

/* A single unguarded cancellation has a direct Transform instruction.
 * Both fields must be unary with opposite types. The syntax of the
 * operand and the declared type distinguish this from a general law. */
static bool cancellation(Frame *f, CeTree *expanded, CeTree *end) {
    GsltReader *o=f->o;
    Theory *t=f->theory;
    if (!tag(o,end,"PVar") || !call_pattern(o,expanded) || expanded->len!=2 ||
        child(expanded,1)->len!=1) return false;
    CeTree *nested=child(child(child(expanded,1),0),0);
    if (!call_pattern(o,nested) || nested->len!=2 || child(nested,1)->len!=1 ||
        !ce_tree_equal(o->grammar,child(child(child(nested,1),0),0),end)) return false;
    Constructor *outer=constructor(t,name_of(o,child(expanded,0)));
    Constructor *inner=constructor(t,name_of(o,child(nested,0)));
    Var *v=lookup(f,name_of(o,child(end,0)));
    return outer && inner && outer!=inner && outer->arity==1 && inner->arity==1 &&
        !outer->args[0].levels && !inner->args[0].levels && !outer->element && !inner->element &&
        !outer->wrapped && !inner->wrapped && v && v->declared && !v->formal && !v->collection &&
        same(v->sort,outer->sort) && same(inner->sort,outer->args[0].sort) &&
        same(outer->sort,inner->args[0].sort);
}

static bool compile_reading(GsltReader *o, Theory *t, LawBook *book, CeTree *row, CeTree *head,
                            size_t block, bool equation, const ClauseName *labelled, CarrierReadings *plan) {
    CeArena *a=o->arena;
    CeTree *bindings=NULL, *ps=NULL;
    CeTree *step, one;
    bool unnamed=tag(o,row,"EqPlain") || tag(o,row,"EqIf");
    if (unnamed) {
        if (row->len==3) ps=child(row,0);
    } else if (head) {
        if (tag(o,row,"RwIf") || tag(o,row,"EqNamedIf")) ps=child(row,1);
        else if (tag(o,row,"RwLet")) {
            step=step_premise(o,row);
            if (!step) return false;
            one=(CeTree){.children=&step,.len=1};
            ps=&one;
        }
    } else if (strstr(label(o,row),"Poly")) {
        bindings=child(row,2);
        if (row->len==6) ps=child(row,3);
    } else if (tag(o,row,"RwCore") || tag(o,row,"RwNamedCore") || tag(o,row,"EqCore") || tag(o,row,"EqNamedCore"))
        bindings=child(row,1);
    else if (tag(o,row,"RwCoreIf") || tag(o,row,"RwNamedCoreIf") ||
             tag(o,row,"EqCoreIf") || tag(o,row,"EqNamedCoreIf")) {
        bindings=child(row,1); ps=child(row,2);
    } else return ce_error(o->error,row->offset,"no reading for %s",label(o,row));
    if (head && !clause_head(o,head,&bindings)) return false;
    if (ps && !(ps=read_signs(o,t,ps)))
        return ce_error(o->error,row->offset,"unknown or malformed judgment sign");
    const char *name=labelled->name;
    if (!name) return false;
    bool explicit_law=equation && (o->declared || t->explicit_equations);
    for (size_t i=0;i<t->nrules;++i)
        if (same(t->rules[i].name,name)) return ce_error(o->error,row->offset,"duplicate rule %s",name);
    Rule *r=&t->rules[t->nrules++];
    r->name=name; r->equation=equation;
    r->declaration=row;
    r->block=block;
    r->source=child(row,row->len-2);
    if (equation && !head && !ps && !unnamed && book->rows && !explicit_law) {
        if (!match_law(o,book,t,r)) return false;
        if (r->law) return true;
    }
    if (!equation && same(o->reflect,name) &&
        !check_reflection(o,book,t,r,bindings,ps)) return false;
    CeTree *target=child(row,row->len-1);
    Frame f={.o=o,.theory=t,.rule=name,.equation=equation,.row=r,.block=block,.conditions=ps,.readings=plan};
    if (!clause_sorts(&f,head?head:row,bindings) || !solve_actuals(&f,row,bindings,ps)) return false;
    if (bindings) for (size_t i=0;i<bindings->len;++i)
        if (!declare_var(&f,child(bindings,i))) return false;
    if (!local_exclusions(&f)) return false;
    if (!locate_captures(&f,target)) return false;
    constrain_abstract_ends(&f,r->source,target);
    Term left, right;
    const char *start=literal_hint(&f,r->source,target);
    f.rewrite_pattern=!equation;
    if (!pattern(&f,r->source,start,true,&left)) return false;
    f.rewrite_pattern=false;
    /* A diagonal occurrence tests a function. It never determines one.
     * The same source pattern must also capture it on distinct slots. */
    for (Var *v=f.vars;v;v=v->next)
        if (v->deferred_dependency && !v->bound)
            return ce_error(o->error,r->source->offset,"repeated binder dependency for %s",v->name);
    r->from=left.sort;
    Judgment *formed=equation?conversion(t,left.sort):NULL;
    if (formed) return conversion_equation(&f,formed,left,target);
    Constructor *covered=NULL;
    if (!equation) {
        /* Coverage of a constructor by an unconditional linear rule.
         * No tests on fields, no repetition and no binder slots. */
        CeTree *p=r->source;
        if (call_pattern(o,p) || (tag(o,p,"PVar") && left.view && left.view->head)) {
            Constructor *root=constructor(t,name_of(o,child(p,0)));
            root->redex=true;
            bool total=!ps && !prefix_count(root->telescope);
            for (size_t i=0;total && i<root->arity;++i) {
                CeTree *arg=child(child(child(p,1),i),0);
                total=tag(o,arg,"PVar") && left.view && i<left.view->arity && left.view->parts[i] &&
                      !left.view->parts[i]->head;
                for (size_t j=0;total && j<i;++j)
                    total=!ce_tree_equal(o->grammar,arg,child(child(child(p,1),j),0));
            }
            if (total) covered=root;
        } else t->simple_effects=false;
    }
    if (!equation && congruence(&f,r,target,ps)) {
        r->step_premise=true;
        return true;
    }
    if (ps || equation) t->simple_effects=false;
    r->conditional=ps!=NULL;
    /* A law can be used in either direction. A test can count on a
     * capture only when both sides supply the parameter. */
    if (explicit_law) {
        bool both=left.members && collection_pattern(o,target).kind;
        if (!pattern(&f,target,both || undecided(left.variable)?NULL:left.sort,false,&right)) return false;
        for (Var *v=f.vars;v;v=v->next)
            v->one_sided=v->bound && (!uses_name(o,r->source,v->name) || !uses_name(o,target,v->name));
    }
    Guard *guards=ps?ce_alloc(a,ps->len*sizeof(*guards)):NULL;
    size_t count=0;
    if (!compile_guards(&f,guards,&count)) return false;
    f.result=!equation;
    bool arrow=function_sort(t,left.sort) && (tag(o,target,"PBinder") || tag(o,target,"PBinderAnon") ||
               tag(o,target,"PMulti") || tag(o,target,"PMultiAnon") ||
               (tag(o,target,"PVar") && !constructor(t,name_of(o,child(target,0))) &&
                !lookup(&f,name_of(o,child(target,0)))));
    if (!explicit_law && !pattern(&f,target,equation || arrow?left.sort:literal_hint(&f,target,r->source),false,&right))
        return false;
    bool linked=false;
    if (!resolve_ends(&f,&left,&right,&linked)) return false;
    const char *domains=residual_domains(&f);
    if (*domains) {
        if (equation && !explicit_law)
            return ce_error(o->error,row->offset,"an equation requires a witness for an unused parameter");
        r->conditional=true;
        t->needs_domains=true;
        t->simple_effects=false;
    } else if (covered) covered->covered=true;
    r->input=left.view;
    r->output=right.view;
    if (o->declared) {
        /* Keep unused domains too. Quantification over an empty sort
         * differs from dropping the parameter from an obligation. */
        size_t size=f.ports;
        for (Var *v=f.vars;v;v=v->next) if (!v->port) ++size;
        r->domains=ce_alloc(a,size*sizeof(*r->domains));
        r->ndomains=size;
        r->value_ports=true;
        size_t extra=f.ports;
        for (Var *v=f.vars;v;v=v->next) {
            if (v->formal || v->capture || v->collection || v->local || !v->sort ||
                !known_sort(t,v->sort) || undecided(v)) r->value_ports=false;
            r->domains[v->port?v->port-1:extra++]=v->sort;
        }
    }
    r->keeps_rest=true;
    for (Var *v=f.vars;v;v=v->next) if (v->input_rests) {
        r->takes_rest=true;
        if (v->input_rests!=1 || v->output_rests!=1 || v->uses!=2) r->keeps_rest=false;
    }
    if (f.issued && !reserve_result(&f)) return false;
    if (t->ports<f.ports) t->ports=f.ports;
    if (equation && o->declared && t->nequations==1 && !ps && !*domains &&
        (cancellation(&f,r->source,target) || cancellation(&f,target,r->source))) {
        for (size_t j=0;j<t->njudgments;++j) if (t->judgments[j].formation) return false;
        r->text=ce_format(a,"(equation %s %s = %s)\n",quote(a,name),left.text,right.text);
        return true;
    }
    /* A declaration retains the authored law, including its conditions.
     * Only the observer needs evidence that one representative suffices.
     * In particular it must never erase a guarded identity. */
    if (equation && !explicit_law) {
        ++t->nequations;
        if (!ps && ce_tree_equal(o->grammar,r->source,target)) {
            r->law="Reflexivity";
            r->projected=true;
            return true;
        }
        /* A syntactic PVar can resolve to a nullary constructor. Only
         * a genuine parameter licenses contraction at every argument. */
        Contraction law;
        if (!ps && contraction(o,t,r->source,target,&law)) {
            Var *v=law.reversed?left.variable:right.variable;
            if (!v || v->capture || v->formal || v->local || v->collection || v->pending_sort ||
                !same(v->sort,law.outer->sort) || !same(v->name,name_of(o,child(law.leaf,0))))
                return ce_error(o->error,row->offset,"contraction requires a free value parameter in %s",name);
            if (law.inner) law.outer->cancel=law.inner->name;
            else law.outer->transparent=true;
            r->text=ce_format(a,"(equation %s (at %s %s = %s))\n",
                quote(a,name),quote(a,left.sort),left.text,right.text);
            r->projected=true;
            return true;
        }
        const Constructor *source=constant_pattern(o,t,r->source,bindings), *made=constant_pattern(o,t,target,bindings);
        if (!source || !made)
            return ce_error(o->error,row->offset,"equation %s requires a canonical form beyond constant aliases",name);
        const char *old=made->representative;
        const char *rep=source->representative;
        /* Keep the specified unit as the representative, including when
         * aliases are chained or the equation is oriented towards it.
         * Searching the reverse unit law would generate arbitrary copies
         * of a component which should instead disappear on insertion. */
        for (size_t i=0;i<t->nterms;++i) if (same(old,t->terms[i].unit)) {
            const char *swap=old; old=rep; rep=swap;
            break;
        }
        for (size_t i=0;i<t->nterms;++i)
            if (same(t->terms[i].representative,old)) t->terms[i].representative=rep;
        r->projected=true;
        r->constant_alias=true;
    }
    if (!write_readings(&f,r,left,right,linked,guards,count,domains)) return false;
    if (!equation && t->control && t->control->graph && block<t->control->original_blocks &&
        !step_graph_row(&f,left,right,guards,count,domains)) return false;
    /* A bare multiset with no unit or flattening has the same extensional
     * matching in either orientation, including the shared remainder. */
    bool inverse=!r->conditional && !equation && !f.scoped;
    if (t->collections) for (size_t i=0;i<t->nterms;++i) {
        Constructor *entry=t->terms+i;
        if (entry->wrapped || entry->unit || entry->flatten || entry->kind==SET || t->nequations) inverse=false;
    }
    for (Var *v=f.vars;v;v=v->next) if (!v->used || v->capture) inverse=false;
    if (inverse && !r->nforms) r->inverse=ce_format(a,"(rewrite %s (at %s %s ~> %s))\n",
        quote(a,name),at_sorts(a,t,right.sort,left.sort),right.text,left.text);
    if (inverse && r->nforms==2 && r->from && r->to && left.members && right.members) {
        const char *type=r->forms[1].from;
        r->inverse=ce_format(a,"(rewrite %s (at %s %s ~> %s) (at %s (%s%s) ~> (%s%s)))\n",
            quote(a,name),at_sorts(a,t,right.sort,left.sort),right.text,left.text,
            type,type,right.members,type,left.members);
    }
    if (inverse && r->nforms && left.variable && left.variable==right.variable)
        r->inverse=r->text;
    /* A condition that only asks judgments about values of the target is
     * the same condition backwards. */
    bool judged=r->conditional && ps && !equation && !f.scoped && !r->nforms && !t->nequations &&
                !t->collections && same(left.sort,right.sort);
    for (size_t i=0;judged && i<ps->len;++i) {
        CeTree *pr=child(ps,i);
        bool absent=tag(o,pr,"PrAbsent");
        judged=(absent || tag(o,pr,"PrQuery") || tag(o,pr,"PrNamedQuery")) &&
               judgment(t,name_of(o,child(pr,absent)))!=NULL;
    }
    for (Var *v=f.vars;judged && v;v=v->next) judged=!v->capture && uses_name(o,target,v->name);
    if (judged) {
        Rule reversed=*r;
        if (!write_readings(&f,&reversed,right,left,linked,guards,count,domains)) return false;
        r->inverse=reversed.text;
    }
    return true;
}

static bool compile_row(GsltReader *o, Theory *t, LawBook *book, CeTree *row, CeTree *head,
                        size_t block, bool equation, const ClauseName *labelled) {
    CarrierReadings choices={0};
    Rule *first=NULL, **tail=&first;
    bool different=false;
    size_t bytes=0;
    do {
        choices.emitted=false;
        if (!compile_reading(o,t,book,row,head,block,equation,labelled,&choices)) return false;
        if (choices.cursor) return false;
        if (choices.first && !choices.converted) {
            if (!choices.emitted) return false;
            Rule *alt=t->rules+ --t->nrules;
            if (first && first->context!=alt->context) return false;
            if (first && ((!same(first->from,alt->from) && first->from!=alt->from) ||
                          (!same(first->to,alt->to) && first->to!=alt->to))) different=true;
            size_t len=strlen(alt->text);
            if (len>=SIZE_MAX-bytes) return false;
            bytes+=len;
            *tail=ce_alloc(o->arena,sizeof(Rule));
            **tail=*alt;
            tail=&(*tail)->next_case;
            *alt=(Rule){0};
        }
    } while (next_reading(&choices));
    if (first) {
        Rule *r=t->rules+t->nrules++;
        *r=*first;
        r->first_case=first;
        r->next_case=NULL;
        if (different || choices.domains) {
            size_t length=0;
            for (Rule *p=first;p;p=p->next_case) length+=p->nforms?p->nforms:1;
            r->forms=ce_alloc(o->arena,length*sizeof(*r->forms));
            r->nforms=0;
            /* Named cases precede their shared structural formations,
             * just as they do in the generated rule. */
            for (size_t pass=0;pass<2;++pass) for (Rule *p=first;p;p=p->next_case) {
                for (size_t i=0;i<(p->nforms?p->nforms:1);++i) {
                    if ((i!=0)!=pass) continue;
                    RuleSorts pair=p->nforms?p->forms[i]:(RuleSorts){p->from,p->to,NULL};
                    if (!pair.from || !pair.to) return false;
                    if (!same(r->from,pair.from)) r->from=NULL;
                    if (!same(r->to,pair.to)) r->to=NULL;
                    size_t j=0;
                    while (j<r->nforms && !(same(r->forms[j].from,pair.from) && same(r->forms[j].to,pair.to))) ++j;
                    if (j==r->nforms) r->forms[r->nforms++]=(RuleSorts){pair.from,pair.to,NULL};
                }
            }
        }
        /* A rigid observation of the first case cannot exclude the
         * remaining ones. Keep all their typed views separately. */
        r->input=r->output=NULL;
        r->inverse=NULL;
        char *joined=ce_alloc(o->arena,bytes+1), *at=joined;
        for (Rule *p=first;p;p=p->next_case) at=stpcpy(at,p->text);
        r->text=r->context?joined:
            ce_format(o->arena,"(%s %s%s)\n",equation?"equation":"rewrite",quote(o->arena,r->name),joined);
    }
    if (choices.structural.text) t->rules[t->nrules++]=choices.structural;
    else if (choices.converted) --t->nequations;
    return true;
}

#include "context_lines.inc"

static bool uses_operation(GsltReader *o, CeTree *p, const char *name) {
    if ((call_pattern(o,p) || tag(o,p,"PInstance")) && same(name_of(o,child(p,0)),name))
        return true;
    for (size_t i=0;i<p->len;++i) if (uses_operation(o,child(p,i),name)) return true;
    return false;
}

/* Select one reading before interpreting patterns. Otherwise a constant
 * projected by an early alias may silently disappear from the premise
 * of a later guarded law. An explicit conversion keeps both spellings. */
static bool projected_equation(GsltReader *o, Theory *t, LawBook *book, CeTree *row,
                               size_t count, const ModuleValue *body, bool *retract) {
    if (!(tag(o,row,"EqCore") || tag(o,row,"EqNamedCore") || tag(o,row,"EqNamed"))) return false;
    CeTree *left=child(row,row->len-2), *right=child(row,row->len-1);
    CeTree *bindings=NULL;
    if (tag(o,row,"EqNamed")) {
        CeTree *heads=child(row,0);
        if (heads->len!=1 || !clause_head(o,child(heads,0),&bindings)) return false;
    } else bindings=child(row,1);
    for (size_t i=0;bindings && i<bindings->len;++i) {
        const char *x=name_of(o,child(child(bindings,i),0));
        if (!x || (!uses_name(o,left,x) && !uses_name(o,right,x))) return false;
    }
    if (ce_tree_equal(o->grammar,left,right)) return true;
    if (constant_pattern(o,t,left,bindings) && constant_pattern(o,t,right,bindings)) return true;
    Contraction law;
    if (contraction(o,t,left,right,&law)) {
        const char *name=name_of(o,child(law.leaf,0));
        if (!name) return false;
        const Constructor *constant=constructor(t,name);
        if (constant && !constant->arity) {
            bool shadowed=false;
            for (size_t i=0;bindings && i<bindings->len;++i)
                if (same(name,name_of(o,child(child(bindings,i),0)))) shadowed=true;
            if (!shadowed) return false;
        }
        if (!law.inner) return true;
        *retract=true;
        if (count!=1 || law.outer->ncontexts || law.inner->ncontexts) return false;
        /* S(S x) = x has a single possible overlap. Either contraction
         * of S(S(S x)) yields S x. Only use this normal form when the
         * operational rules are independent of the chosen spelling. */
        if (law.inner==law.outer) {
            for (size_t i=0;i<body->count;++i) {
                CeTree *block=body->blocks[i];
                if ((tag(o,block,"BRewrites") || tag(o,block,"BInferences")) &&
                    uses_operation(o,block,law.outer->name)) return false;
            }
        }
        return true;
    }
    Rule candidate={.declaration=row,.name="candidate"};
    return book->rows && row->len==4 && match_law(o,book,t,&candidate) && candidate.law;
}

static bool mentions(GsltReader *o, CeTree *p, const char *name) {
    if (tag(o,p,name)) return true;
    for (size_t i=0;i<p->len;++i) if (mentions(o,child(p,i),name)) return true;
    return false;
}

static bool select_equations(GsltReader *o, Theory *t, LawBook *book, const ModuleValue *body) {
    size_t count=0;
    for (size_t i=0;i<body->count;++i) if (tag(o,body->blocks[i],"BEquations"))
        count+=clause_count(o,child(body->blocks[i],0));
    if (!count) return true;
    t->assumptions=ce_alloc(o->arena,count*sizeof(*t->assumptions));
    if (o->declared) return true;
    /* A constant may occur in the result of a later constructor.
     * Replacing it in patterns alone would change the index of a term
     * without transporting the enclosing telescope.
     * A judgment and a /= b compare terms as they are written. A law that
     * puts one spelling in the place of another would change the answer. */
    bool written=t->indexed || t->forming, asked=false, retract=false;
    for (size_t i=0;i<body->count;++i) {
        /* Controller judgments are generated on the guest's chosen
         * representatives and validated for invariance when admitted. */
        if (t->control && i>=t->control->original_blocks) break;
        CeTree *b=body->blocks[i];
        written|=tag(o,b,"BJudgments") || mentions(o,b,"PrApart");
        asked|=mentions(o,b,"PrQuery") || mentions(o,b,"PrNamedQuery") || mentions(o,b,"PrAbsent");
    }
    if (written) {
        t->explicit_equations=true;
        t->nequations=count;
        return true;
    }
    if (t->bag && t->bag->flatten && t->bag->unit && !book->rows && !load_laws(o,book)) return false;
    /* Check the whole proposed projection on a private signature.
     * Two laws may fit the same schema with incompatible operations.
     * Then keep every equation for conversion and install no shortcut. */
    Theory probe=*t;
    CeError ignored={0};
    GsltReader reader=*o;
    reader.error=&ignored;
    if (book->rows) {
        size_t bytes=t->nterms*sizeof(*t->terms);
        probe.terms=ce_alloc(o->arena,bytes);
        memcpy(probe.terms,t->terms,bytes);
        if (t->bag) probe.bag=constructor(&probe,t->bag->name);
    }
    for (size_t i=0;i<body->count;++i) if (tag(o,body->blocks[i],"BEquations")) {
        CeTree *rows=child(body->blocks[i],0);
        for (size_t j=0;j<rows->len;++j)
            if (!projected_equation(&reader,&probe,book,child(rows,j),count,body,&retract)) {
                t->explicit_equations=true;
                t->nequations=count;
                return true;
            }
    }
    /* So does a table of facts. But a process that is sent as a name
     * needs the retract, and there the laws keep the canonical terms. */
    if (asked && !retract && !probe.laws) {
        t->explicit_equations=true;
        t->nequations=count;
    }
    return true;
}

#include "strategy.inc"

static bool read_theory(GsltReader *o, Theory *t, Source *source, const char *selected, bool signature_only) {
    CeTree *entry=ordinary_entry(o,source->root), *args=NULL;
    if (!entry) return false;
    if (selected && strchr(selected,'(')) {
        CeTree *application=NULL;
        if (!cetta_gslt_application(o->grammar,o->arena,selected,&application,o->error)) return false;
        selected=path_text(o,child(application,0));
        if (!selected) return false;
        args=child(application,1);
    }
    if (!selected) {
        if (tag(o,entry,"MEntry") || tag(o,entry,"MChosen")) {
            selected=path_text(o,child(entry,0));
            if (entry->len==2) args=child(entry,1);
        } else {
            CeTree *theories=child(source->root,2);
            if (theories->len!=1) return ce_error(o->error,entry->offset,"select a theory with #Theory");
            selected=name_of(o,child(child(theories,0),0));
        }
        if (!selected) return false;
    }
    if (!read_strategies(o,source->root,selected)) return false;
    ModuleValue *body=select_body(o,source,selected,args);
    if (!body) return false;
    t->name=selected;
    t->instances=o->instances;
    t->origin=source;
    t->notation=o->notation;
    CeTree *root=source->root;
    if (tag(o,root,"MFileAttached")) t->strategies=1+child(root,4)->len;
    if (!read_inquiries(o,t,child(root,root->len-1))) return false;
    if (!o->strategy) return read_body(o,t,body,signature_only);
    Theory base={.name=t->name,.instances=t->instances,.origin=t->origin,.notation=t->notation};
    body=controlled_theory(o,t,body,root,&base);
    if (!body || !read_body(o,t,body,signature_only)) return false;
    return signature_only || control_retains(o,&base,t);
}

bool cetta_gslt_formal(GsltReader *reader, const Theory *installed, const char *name, Theory *formal) {
    if (!reader || !installed || !installed->origin || !name || !*name || !formal) return false;
    GsltReader view={.arena=reader->arena,.grammar=reader->grammar,.error=reader->error,.declared=true};
    Source *source=installed->origin;
    CeTree *decl=resolve_theory(&view,&source,name,0);
    if (!decl) return false;
    ModuleValue *body=instantiate_theory(&view,(ModuleScope){.source=source,.checking=true},
                                          source,decl,NULL,true,0);
    *formal=(Theory){.name=name,.origin=source};
    return body && read_body(&view,formal,body,false);
}

#include "layers.inc"
#include "notation.inc"

static const char *rule_text(const Rule *r, bool reverse) {
    if (r->projected) return NULL;
    /* A guard of an equation asks about the original relation. Copying
     * the equation into the inverse changes its meaning. OSLF obtains
     * the source and result classes from the forward program. */
    return reverse?(r->equation?NULL:r->inverse):r->text;
}

static const char *program_text(CeArena *a, const Theory *t, bool reverse) {
    size_t base=strlen(t->signature), n=base;
    for (size_t i=0;i<t->nrules;++i) {
        const char *s=rule_text(t->rules+i,reverse);
        if (!s) continue;
        size_t k=strlen(s);
        if (k>=SIZE_MAX-n) return NULL;
        n+=k;
    }
    if (n==base) return t->signature;
    char *start=ce_alloc(a,n+1), *p=stpcpy(start,t->signature);
    for (size_t i=0;i<t->nrules;++i) {
        const char *s=rule_text(t->rules+i,reverse);
        if (s) p=stpcpy(p,s);
    }
    return start;
}

/* A reversed rule with a judgment as its condition needs that judgment
 * in the reversed program. One that observes a step would observe it
 * backwards there, so its rules stay without an inverse. */
static bool reverse_program(GsltReader *o, Theory *t, JudgmentProgram judgments) {
    bool steps=t->judgment_steps || t->relations || !judgments.declarations;
    for (size_t i=0;i<t->njudgments;++i) {
        const char *observation=t->judgments[i].observation;
        steps|=same(observation,"~>") || same(observation,"~>*");
    }
    const char *suffix=judgments.carriers;
    t->inverse_complete=true;
    for (size_t i=0;i<t->nrules;++i) {
        Rule *r=t->rules+i;
        if (r->projected || r->equation) continue;
        if (r->conditional && !r->context && r->inverse) {
            if (steps) r->inverse=NULL;
            else suffix=judgments.declarations;
        }
        if (!r->inverse) t->inverse_complete=false;
    }
    const char *text=program_text(o->arena,t,true);
    if (!text) return ce_error(o->error,0,"program too large");
    t->reverse=suffix?ce_format(o->arena,"%s%s",text,suffix):text;
    return true;
}

/* The notation (p ~> q) inside a term is a call of the declared binary
 * constructor. Preserve the tree supplied by the caller and share all
 * unchanged subtrees. In particular no reduction premise is introduced. */
static CeTree *constructor_calls(GsltReader *o, CeTree *node) {
    CeTree *result=node;
    for (size_t i=0;i<node->len;++i) {
        CeTree *part=constructor_calls(o,child(node,i));
        if (!part) return NULL;
        if (part==child(node,i)) continue;
        if (result==node) {
            result=ce_alloc(o->arena,sizeof(*result));
            *result=*node;
            result->children=ce_alloc(o->arena,node->len*sizeof(*node->children));
            memcpy(result->children,node->children,node->len*sizeof(*node->children));
        }
        child(result,i)=part;
    }
    if (!tag(o,node,"PRewrite")) return result;
    CeTree *call=clause_form(o,node,"PCall",2), *args=list_of(o,node,2);
    if (!call) return NULL;
    child(call,0)=clause_token(o,node,"\"~>\"");
    child(call,1)=args;
    for (size_t i=0;i<2;++i) {
        CeTree *item=child(args,i)=clause_form(o,child(result,i),"CArg",1);
        if (!item) return NULL;
        child(item,0)=child(result,i);
    }
    return call;
}

#include "data_replies.inc"
#include "term_notation.inc"

static bool read_body(GsltReader *o, Theory *t, ModuleValue *body, bool signature_only) {
    CeArena *a=o->arena;
    for (size_t i=0;i<body->count;++i) {
        CeTree *block=body->blocks[i];
        if (tag(o,block,"BInferences") || tag(o,block,"BEquations") || tag(o,block,"BRewrites")) {
            if (!(body->blocks[i]=constructor_calls(o,block))) return false;
            if (!t->checks_absence) t->checks_absence=has_absence(o,body->blocks[i]);
        }
    }
    if (!expand_data_reply(o,body) || !read_signature(o,t,body)) return false;
    if (!judgment_signatures(o,t,body)) return false;
    if (t->indexed) {
        const char *all="AnySubject";
        while (carrier_name_used(t,all)) all=ce_format(o->arena,"Any%s",all);
        t->all_objects=all;
    }
    for (size_t i=0;i<body->count;++i) {
        CeTree *b=body->blocks[i];
        if (tag(o,b,"BFormation") && !formation_block(o,t,child(b,0))) return false;
    }
    name_carriers(o,t);
    if (signature_only) return true;
    /* A selected controller already read the guest at its own signature.
     * The notation never applies to the controller's private clauses. */
    if (t->notation && !t->control && !term_notation(o,t,body)) return false;
    LawBook book={0};
    if (o->reflect && !load_laws(o,&book)) return false;
    if (!select_equations(o,t,&book,body)) return false;
    ClauseName *names=clause_names(o,body);
    if (!names) return false;
    for (unsigned pass=2;pass<4;++pass) for (size_t i=0;i<body->count;++i) {
        CeTree *b=body->blocks[i];
        if (pass==3 && tag(o,b,"BTerms")) {
            for (size_t k=0;k<t->nterms;++k) {
                Constructor *c=t->terms+k;
                if (c->introduced==i && c->ncontexts && !line_contexts(o,t,&book,c)) return false;
            }
        }
        if (!tag(o,b,pass==2?"BEquations":"BRewrites")) continue;
        CeTree *rows=child(b,0);
        for (size_t j=0;j<rows->len;++j) {
            CeTree *row=child(rows,j);
            CeTree *heads=clause_row(o,row)?child(row,0):NULL;
            for (size_t k=0;k<(heads?heads->len:1);++k) {
                /* Retain every equational premise before projection.
                 * A canonicalizer may contract it immediately and a
                 * formation theory may give it a judgment reading. */
                if (pass==2) {
                    CeTree *owner=body->origins[i]->owner;
                    const char *from=owner?name_of(o,child(owner,0)):t->name;
                    if (!from) return false;
                    t->assumptions[t->nassumptions++]=(CettaGsltLaw){from,names->name};
                }
                if (!compile_row(o,t,&book,row,heads?child(heads,k):NULL,i,pass==2,names++)) return false;
            }
        }
    }
    name_carriers(o,t);
    sorted_labels(o,t);
    if (t->conversions && !t->nequations) t->explicit_equations=false;
    if (t->explicit_equations && t->laws)
        return ce_error(o->error,body->where->offset,"overlapping structural and general conversions");
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=t->terms+i;
        if (c->unit) c->unit=constructor(t,c->unit)->representative;
    }
    if (!structural_coverage(o,t,body->where)) return false;
    if (!finish_reading(o,t)) return false;
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=&t->terms[i];
        if (!c->cancel) continue;
        if (t->nequations!=1) return ce_error(o->error,body->where->offset,"retraction needs an isolated equation");
        Constructor *inner=constructor(t,c->cancel);
        if (c->inspected || inner->inspected)
            return ce_error(o->error,body->where->offset,"rule inspects a retract");
        for (size_t j=0;j<t->nrules;++j) {
            Rule *rule=&t->rules[j];
            if (rule->equation) continue;
            if (rule->owner==c || rule->owner==inner)
                return ce_error(o->error,body->where->offset,"retraction requires inert constructors");
        }
    }
    t->signature=signature(o,t);
    if (!t->signature) return ce_error(o->error,body->where->offset,"cannot emit the signature");
    t->program=program_text(a,t,false);
    if (!t->program) return ce_error(o->error,body->where->offset,"program too large");
    JudgmentProgram judgments={0};
    if (!compile_judgments(o,t,body,&judgments) || !reverse_program(o,t,judgments)) return false;
    if (t->control && t->control->tables && !open_control_tables(o,t)) return false;
    name_carriers(o,t);
    return true;
}

/* Project the closed, declared-step target from the same syntax tree.
 * A context contributes a frame. Its source name is not a transition. */
bool cetta_gslt_declared_program(CeGrammar *g, CeArena *arena, CeTree *root, const char *entry,
                                 GsltProgram *out) {
    return cetta_gslt_declared_sources(g,arena,root,NULL,0,(CettaGsltLibrary){0},entry,out);
}

bool cetta_gslt_declared_sources(CeGrammar *g, CeArena *arena, CeTree *root,
                                 const CettaGsltSource *sources, size_t count,
                                 CettaGsltLibrary library, const char *entry, GsltProgram *out) {
    CeError error={0};
    GsltReader reader={.grammar=g,.arena=arena,.error=&error,.declared=true};
    if (!g || !arena || !root || !entry || !out || !tag(&reader,root,"MFile")) return false;
    Source plain={.root=root}, *source=&plain;
    if (sources) {
        Catalog catalog={.sources=sources,.count=count,.root=root,.library=library};
        if (!count || count>SIZE_MAX/sizeof(*catalog.names) ||
            !library_names(&reader,library) || !index_sources(&reader,&catalog))
            return false;
        source=load_source(&reader,&catalog,catalog.names[0],NULL,0);
        if (!source) return false;
    } else if (count || child(root,0)->len) return false;
    Theory t={0};
    if (!read_theory(&reader,&t,source,*entry?entry:NULL,false) || error.message[0]) return false;
    *out=(GsltProgram){.text=t.program,.rules=t.ninferences,.frames=reader.additional_frames};
    for (size_t i=0;i<t.nrules;++i) {
        if (t.rules[i].equation) continue;
        if (t.rules[i].context) ++out->frames;
        else ++out->rules;
    }
    return true;
}

bool cetta_gslt_read(GsltReader *o, Theory *t, GsltInput input) {
    if (!o || !o->arena || !o->grammar || !o->error || !t) return false;
    if (!library_names(o,input.library)) return false;
    Catalog catalog={.sources=input.sources,.count=input.count,.library=input.library};
    const char *path=input.path, *selected=input.theory;
    if (catalog.sources) {
        if (path || !catalog.count || catalog.count>SIZE_MAX/sizeof(*catalog.names))
            return ce_error(o->error,0,"expected a closed catalog of named module texts");
        if (!index_sources(o,&catalog)) return false;
        path=catalog.names[0];
    } else if (!path || !*path || catalog.count) {
        return ce_error(o->error,0,"expected a module source");
    }
    o->instances=NULL;
    Source *source=load_source(o,&catalog,path,NULL,0);
    if (!source) return false;
    selected=selected && *selected?ce_format(o->arena,"%s",selected):NULL;
    return read_theory(o,t,source,selected,input.signature_only);
}

bool cetta_gslt_operands(GsltReader *o, Theory *t, size_t block, CeTree *p, const char *sort, GsltOperands *out) {
    CollectionPattern cp=collection_pattern(o,p);
    if (!cp.kind && !call_pattern(o,p) && !tag(o,p,"PInstance")) return false;
    bool literal=cp.kind!=COLLECTION_NONE;
    /* A field supplies its collection kind. The punctuation of a
     * literal is decisive only when no field determines that kind. */
    const Constructor *field=literal && sort?sort_carrier(t,sort):NULL;
    if (field) cp.kind=field->kind;
    Constructor *head=literal?literal_at(t,block,cp.kind,sort):constructor(t,name_of(o,child(p,0)));
    if (!head) return false;
    CeTree *args=literal?cp.members:p->len>1?child(p,p->len-1):NULL;
    if (!literal && head->kind) {
        if (!args || args->len!=1) return false;
        CeTree *field=child(child(args,0),0);
        cp=collection_pattern(o,field);
        if (tag(o,field,"PVar") && !constructor(t,name_of(o,child(field,0))))
            cp=(CollectionPattern){head->kind,NULL,child(field,0)};
        if (!cp.kind) return false;
        args=cp.members;
    }
    *out=(GsltOperands){head,args,cp.rest,cp.kind!=COLLECTION_NONE,literal};
    return true;
}
