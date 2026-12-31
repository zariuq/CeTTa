/* Operators named together have one precedence. A strict comparison
 * between groups survives every later identification of levels. The
 * remaining graph must be acyclic, and each level can repeat on at most
 * one side. No total order is imposed on unrelated operators. */
typedef struct Priority Priority;
typedef struct Tighter {
    Priority *from, *to;
    struct Tighter *next;
} Tighter;

struct Priority {
    Priority *parent, *ready;
    Tighter *out;
    size_t incoming;
    unsigned sides;
};

static Priority *priority_root(Priority *p) {
    Priority *root=p;
    while (root->parent) root=root->parent;
    while (p!=root) {
        Priority *next=p->parent;
        p->parent=root;
        p=next;
    }
    return root;
}

static bool priority_line(GsltReader *o, Theory *t, CeTree *row, size_t block,
                          Priority *levels, Tighter **edges) {
    if (ce_is(child(row,0)->spelling,"soft")) {
        CeTree *groups=child(row,1);
        if (groups->len==1 && tag(o,child(groups,0),"PGroup")) {
            CeTree *names=child(child(groups,0),0);
            if (names->len==1 && tag(o,child(names,0),"PCore")) return true;
        }
        return ce_error(o->error,row->offset,"a soft keyword needs one quoted word");
    }
    if (!ce_is(child(row,0)->spelling,"priorities"))
        return ce_error(o->error,row->offset,"expected priorities");
    CeTree *groups=child(row,1);
    Priority *previous=NULL;
    for (size_t i=0;i<groups->len;++i) {
        CeTree *group=child(groups,i), *names=child(group,group->len-1);
        unsigned side=0;
        if (tag(o,group,"PSided")) {
            CeText s=child(group,0)->spelling;
            if (ce_is(s,"left")) side=1;
            else if (ce_is(s,"right")) side=2;
            else return ce_error(o->error,group->offset,"expected left or right");
        }
        Priority *p=NULL;
        for (size_t j=0;j<names->len;++j) {
            CeTree *word=child(names,j), *token=child(word,0);
            if (tag(o,word,"PName")) token=child(token,0);
            Constructor *c=constructor(t,name_of(o,token));
            if (!c || c->introduced>block)
                return ce_error(o->error,word->offset,"priority needs a constructor in scope");
            Priority *q=priority_root(levels+(c-t->terms));
            if (!p) p=q;
            if (p!=q) {
                q->parent=p;
                p->sides|=q->sides;
            }
        }
        if (!p) return ce_error(o->error,group->offset,"empty priority group");
        p->sides|=side;
        if (p->sides==3)
            return ce_error(o->error,group->offset,"one priority level repeats from both sides");
        if (previous) {
            Tighter *e=ce_alloc(o->arena,sizeof(*e));
            *e=(Tighter){previous,p,*edges};
            *edges=e;
        }
        previous=p;
    }
    return true;
}

static bool check_priorities(GsltReader *o, Theory *t, const ModuleValue *body) {
    Priority *levels=NULL;
    Tighter *edges=NULL;
    for (size_t i=0;i<body->count;++i) {
        CeTree *block=body->blocks[i];
        if (!tag(o,block,"BTerms")) continue;
        CeTree *rows=child(block,0);
        for (size_t j=0;j<rows->len;++j) {
            CeTree *row=child(rows,j);
            if (!tag(o,row,"TPriorities")) continue;
            if (!levels) levels=ce_alloc(o->arena,t->nterms*sizeof(*levels));
            if (!priority_line(o,t,row,i,levels,&edges)) return false;
        }
    }
    t->priorities=levels;
    if (!edges) return true;
    while (edges) {
        Tighter *e=edges;
        edges=e->next;
        Priority *p=priority_root(e->from);
        e->to=priority_root(e->to);
        ++e->to->incoming;
        e->next=p->out;
        p->out=e;
    }
    size_t count=0;
    Priority *ready=NULL;
    for (size_t i=0;i<t->nterms;++i) {
        Priority *p=levels+i;
        if (p->parent) continue;
        ++count;
        if (!p->incoming) { p->ready=ready; ready=p; }
    }
    while (ready) {
        Priority *p=ready;
        ready=p->ready;
        --count;
        for (Tighter *e=p->out;e;e=e->next) if (!--e->to->incoming) {
            e->to->ready=ready;
            ready=e->to;
        }
    }
    return !count || ce_error(o->error,body->where->offset,"the priorities contradict each other");
}
