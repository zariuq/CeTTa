/* Cesta owns the checked protocol. The same control graph gives both
 * single-invocation observations and hook-indexed steps for shared models. */
#include "internal.h"
#include <errno.h>
#include <stdlib.h>

typedef struct Site {
    const char *head, *position;
    size_t index, branches;
    struct Site *to[2], *next;
    bool first;
} Site;

typedef struct Limit {
    const char *name;
    size_t value;
    bool used;
    struct Limit *next;
} Limit;

typedef struct {
    CeArena arena;
    CeError error;
    Limit *limits;
    Site *sites, *last;
    const char *selected;
    size_t count, remaining;
    bool bound;
} Projection;

static bool identifier(const char *s) {
    return s && *s && strspn(s,"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_")==strlen(s);
}

static bool decimal(const char *s, size_t *v) {
    if (!s || !*s || strspn(s,"0123456789")!=strlen(s)) return false;
    errno=0;
    unsigned long long n=strtoull(s,NULL,10);
    if (errno || n>SIZE_MAX) return false;
    *v=(size_t)n;
    return true;
}

static bool options(Projection *p, int argc, char **argv) {
    for (int i=0;i<argc;++i) {
        const char *s=argv[i];
        if (!strncmp(s,"select=",7) && !p->selected && identifier(s+7)) p->selected=s+7;
        else if (!strncmp(s,"work=",5) && !p->remaining && decimal(s+5,&p->remaining) && p->remaining) continue;
        else if (!strncmp(s,"limit=",6)) {
            const char *end=strchr(s+6,':');
            size_t n;
            if (!end || !decimal(end+1,&n)) return ce_error(&p->error,0,"expected limit=FIELD:N");
            const char *key=ce_format(&p->arena,"%.*s",(int)(end-s-6),s+6);
            if (!identifier(key)) return ce_error(&p->error,0,"invalid limit field");
            for (Limit *l=p->limits;l;l=l->next)
                if (same(l->name,key)) return ce_error(&p->error,0,"repeated limit %s",key);
            Limit *l=ce_alloc(&p->arena,sizeof(*l));
            *l=(Limit){key,n,false,p->limits};
            p->limits=l;
        } else return ce_error(&p->error,0,"invalid protocol option %s",s);
    }
    if (!p->remaining) p->remaining=100000;
    return true;
}

static CeAtom *read_body(Projection *p, const char *path) {
    CeText text;
    if (!ce_read_file(&p->arena,path,&text,&p->error)) return NULL;
    /* Cesta writes one plan per declaration in source order. */
    unsigned char *data=ce_alloc(&p->arena,text.len+3);
    data[0]='(';
    memcpy(data+1,text.data,text.len);
    data[text.len+1]=')';
    CeAtom *plans=NULL, *body=NULL;
    if (!ce_atom_read(&p->arena,(CeText){data,text.len+2},&plans,&p->error)) return NULL;
    for (size_t i=0;i<plans->len;++i) {
        CeAtom *plan=plans->items[i];
        const char *version=plan->len>1 ? atom_text(plan->items[0]) : NULL;
        bool bound=same(version,"cesta-protocol-plan/2");
        if ((!bound && !same(version,"cesta-protocol-plan/1")) || !identifier(atom_text(plan->items[1]))) {
            ce_error(&p->error,plan->offset,"expected a Cesta protocol plan");
            return NULL;
        }
        if (p->selected && !same(p->selected,atom_text(plan->items[1]))) continue;
        if (body) { ce_error(&p->error,plan->offset,"select one protocol by name with select=NAME"); return NULL; }
        p->bound=bound;
        for (size_t j=2;j<plan->len;++j) if (form(plan->items[j],"Body",1)) {
            if (body) { ce_error(&p->error,plan->offset,"duplicate Body in plan"); return NULL; }
            body=plan->items[j]->items[1];
        }
        if (!body) { ce_error(&p->error,plan->offset,"missing protocol Body"); return NULL; }
    }
    if (!body) ce_error(&p->error,0,"no matching Cesta protocol plan");
    return body;
}

static bool bound_value(Projection *p, CeAtom *a, size_t *value) {
    if (decimal(atom_text(a),value)) return true;
    const char *name=form(a,"Limit",1)?atom_text(a->items[1]):NULL;
    if (!identifier(name)) return ce_error(&p->error,a->offset,"invalid loop bound");
    for (Limit *l=p->limits;l;l=l->next) if (same(name,l->name)) {
        l->used=true;
        *value=l->value;
        return true;
    }
    return ce_error(&p->error,a->offset,"supply the field snapshot with limit=%s:N",name);
}

static Site *visit(Projection *p, CeAtom *a, Site *resume) {
    if (!p->remaining) { ce_error(&p->error,a->offset,"protocol projection exceeded work"); return NULL; }
    --p->remaining;
    if (form(a,"Continue",0)) {
        if (!resume) ce_error(&p->error,a->offset,"Continue outside a loop");
        return resume;
    }
    if (form(a,"Loop",3)) {
        /* Build the countdown backwards. Every Continue in one iteration
         * shares its successor. Exhaustion leaves the inner loop. */
        size_t n=0;
        if (!bound_value(p,a->items[1],&n)) return NULL;
        Site *next=visit(p,a->items[3],resume);
        while (next && n) { --n; next=visit(p,a->items[2],next); }
        return next;
    }
    bool binary=form(a,"Call",3) || form(a,"Acquire",3) ||
                (p->bound && (form(a,"Claim",3) || form(a,"Resume",3)));
    bool unary=form(a,"Release",2) || form(a,"Transfer",2) ||
               (p->bound && (form(a,"TransferTo",2) || form(a,"Discharge",2)));
    if (!form(a,"Return",1) && !binary && !unary) {
        ce_error(&p->error,a->offset,"unrecognized protocol control");
        return NULL;
    }
    const char *kind=atom_text(a->items[0]), *name=atom_text(a->items[1]);
    if (!identifier(name)) { ce_error(&p->error,a->offset,"invalid action name"); return NULL; }
    Site *s=ce_alloc(&p->arena,sizeof(*s));
    s->index=p->count++;
    s->head=ce_format(&p->arena,"%s_%s",kind,name);
    s->branches=a->len-2;
    s->position=s->branches?ce_format(&p->arena,"p%zu",s->index):s->head;
    s->first=true;
    for (Site *u=p->sites;u;u=u->next) if (same(u->head,s->head)) { s->first=false; break; }
    if (p->last) p->last->next=s;
    else p->sites=s;
    p->last=s;
    for (size_t i=0;i<s->branches;++i) {
        s->to[i]=visit(p,a->items[i+2],resume);
        if (!s->to[i]) return NULL;
    }
    return s;
}

static const char *outcome(const Site *s, size_t i) {
    return s->branches==2?(i?"No":"Yes"):"Next";
}

static void flow(const Projection *p, const Site *root, FILE *out) {
    fputs("  Theory Flow() {\n    Types { Position; State; }\n"
          "    Terms {\n      \"Start\" . |- : State;\n",out);
    for (Site *s=p->sites;s;s=s->next) {
        if (s->first) fprintf(out,"      \"%s\" . site:Position |- : State;\n",s->head);
        fprintf(out,"      \"p%zu\" . |- : Position;\n",s->index);
    }
    fprintf(out,"    }\n    Rewrites {\n      Begin : \"Start\" ~> \"%s\"(\"p%zu\");\n",
            root->head,root->index);
    for (Site *s=p->sites;s;s=s->next) for (size_t i=0;i<s->branches;++i) {
        Site *to=s->to[i];
        fprintf(out,"      %s%zu : \"%s\"(\"p%zu\") ~> \"%s\"(\"p%zu\");\n",
                outcome(s,i),s->index,s->head,s->index,to->head,to->index);
    }
    fputs("    }\n  }\n",out);
}

static void actions(const Projection *p, Site *root, FILE *out) {
    fputs("  Theory Actions() {\n    Types { Position; Action; }\n"
          "    Terms {\n      \"Start\" . |- : Position;\n",out);
    for (Site *s=p->sites;s;s=s->next) if (s->first) {
        if (!s->branches) fprintf(out,"      \"%s\" . |- : Position;\n",s->head);
        for (size_t i=0;i<s->branches;++i)
            fprintf(out,"      \"%s_%s\" . site:Position |- : Action;\n",outcome(s,i),s->head);
    }
    fputs("    }\n  }\n  Theory Steps() {\n    Actions()\n",out);
    if (root->branches) {
        root->position="Start";
        bool terms=false;
        for (Site *s=p->sites;s;s=s->next) if (s!=root && s->branches) {
            if (!terms) fputs("    Terms {\n",out);
            terms=true;
            fprintf(out,"      \"%s\" . |- : Position;\n",s->position);
        }
        if (terms) fputs("    }\n",out);
        fputs("    Rewrites {\n",out);
        for (Site *s=p->sites;s;s=s->next) for (size_t i=0;i<s->branches;++i) {
            const char *label=outcome(s,i);
            fprintf(out,"      %s%zu : \"%s_%s\"(\"%s\") ~> \"%s\";\n",
                    label,s->index,label,s->head,s->position,s->to[i]->position);
        }
        fputs("    }\n",out);
    } else fprintf(out,"    Equations { Initial . |- \"Start\" = \"%s\"; }\n",root->head);
    fputs("  }\n",out);
}

int oslf_protocol(const char *path, int argc, char **argv, FILE *out) {
    Projection p={0};
    CeAtom *body=options(&p,argc,argv)?read_body(&p,path):NULL;
    Site *root=body?visit(&p,body,NULL):NULL;
    for (Limit *l=p.limits;root && l;l=l->next) if (!l->used) {
        ce_error(&p.error,0,"unused limit %s",l->name);
        root=NULL;
    }
    if (root) {
        fputs("Module ProtocolFlow {\n",out);
        flow(&p,root,out);
        actions(&p,root,out);
        fputs("  theory Flow()\n}\n",out);
    } else fprintf(stderr,"oslf: %s\n",p.error.message);
    ce_arena_free(&p.arena);
    return root?(fflush(out) || ferror(out)?1:0):2;
}
