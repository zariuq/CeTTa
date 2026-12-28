/* A Cesta protocol plan describes one invocation. Explore both results of
 * every Boolean hook, even when its implementation returns just one. */
#include "internal.h"
#include <stdlib.h>

typedef struct {
    CeArena arena;
    CeError error;
    size_t positions;
    const char *terms, *rules;
    const char **heads;
    size_t nheads;
} Projection;

static bool identifier(const char *s) {
    return s && *s && strspn(s,"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_")==strlen(s);
}

static const char *visit(Projection *p, CeAtom *a) {
    bool leaf=form(a,"Return",1);
    bool binary=form(a,"Call",3) || form(a,"Acquire",3);
    if (!leaf && !binary && !form(a,"Release",2) && !form(a,"Transfer",2)) {
        ce_error(&p->error,a->offset,"unrecognized protocol control");
        return NULL;
    }
    const char *kind=atom_text(a->items[0]), *name=atom_text(a->items[1]);
    if (!identifier(name)) { ce_error(&p->error,a->offset,"invalid action name"); return NULL; }
    CeArena *arena=&p->arena;
    size_t index=p->positions++;
    const char *head=ce_format(arena,"%s_%s",kind,name);
    size_t i=0;
    while (i<p->nheads && !same(head,p->heads[i])) ++i;
    if (i==p->nheads) {
        p->heads=ce_resize(p->heads,p->nheads+1,sizeof(*p->heads));
        p->heads[p->nheads++]=head;
        p->terms=ce_format(arena,"%s      \"%s\" . site:Position |- : State;\n",p->terms,head);
    }
    p->terms=ce_format(arena,"%s      \"p%zu\" . |- : Position;\n",p->terms,index);
    const char *subject=ce_format(arena,"\"%s\"(\"p%zu\")",head,index);
    for (size_t j=2;j<a->len;++j) {
        const char *to=visit(p,a->items[j]);
        if (!to) return NULL;
        const char *label=binary?(j==2?"Yes":"No"):"Next";
        p->rules=ce_format(arena,"%s      %s%zu : %s ~> %s;\n",p->rules,label,index,subject,to);
    }
    return subject;
}

int oslf_protocol(const char *path, FILE *out) {
    Projection p={.terms="",.rules=""};
    CeText text;
    CeAtom *plan=NULL,*body=NULL;
    bool ok=ce_read_file(&p.arena,path,&text,&p.error) && ce_atom_read(&p.arena,text,&plan,&p.error);
    if (ok && plan->len>1 && same(atom_text(plan->items[0]),"cesta-protocol-plan/1") &&
        identifier(atom_text(plan->items[1]))) {
        for (size_t i=2;i<plan->len;++i) if (form(plan->items[i],"Body",1)) {
            if (body) { ok=false; break; }
            body=plan->items[i]->items[1];
        }
    }
    const char *first=ok && body ? visit(&p,body) : NULL;
    if (first) {
        fprintf(out,"Module ProtocolFlow {\n  Theory Flow() {\n    Types { Position; State; }\n"
            "    Terms {\n      \"Start\" . |- : State;\n%s    }\n"
            "    Rewrites {\n      Begin : \"Start\" ~> %s;\n%s    }\n  }\n  theory Flow()\n}\n",
            p.terms,first,p.rules);
    } else fprintf(stderr,"oslf: %s\n",p.error.message[0]?p.error.message:"expected one Cesta v1 protocol plan with a Body");
    free(p.heads);
    ce_arena_free(&p.arena);
    return first ? (fflush(out) || ferror(out) ? 1 : 0) : 2;
}
