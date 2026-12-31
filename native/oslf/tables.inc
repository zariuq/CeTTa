/* A table is immutable for the life of an installation. Source rows
 * use the same object syntax as queries. A step provider instead calls
 * a constructor of the guest with the input ports and reads the single
 * result port from its typed Transform step. */
static bool provider_taken(Oslf *o, External *r) {
    return r->via || same(r->name,o->allocate) || same(r->name,o->guest.bodies.relation);
}

static bool choose_provider(Oslf *o) {
    if (!o->via) return true;
    Theory *t=&o->guest;
    External *chosen=NULL;
    for (External *r=t->relations;r;r=r->next) {
        size_t n=strlen(r->name);
        if (strncmp(o->via,r->name,n) || o->via[n]!=':') continue;
        Constructor *head=constructor(t,o->via+n+1);
        if (!head) continue;
        if (chosen || provider_taken(o,r) || head->element || head->wrapped || head->arity+1!=r->arity)
            return ce_error(&o->error,0,"ambiguous or incompatible relation step");
        for (size_t i=0;i<head->arity;++i)
            if (head->args[i].levels || !same(head->args[i].sort,r->sorts[i]))
                return ce_error(&o->error,0,"wrong input sort for relation step %s",r->name);
        r->via=head;
        chosen=r;
    }
    return chosen || ce_error(&o->error,0,"expected a declared relation and request constructor");
}

static External *table_signature(Oslf *o, const char *name, const char **sorts, size_t n) {
    Theory *t=&o->guest;
    External *r=ce_alloc(&o->arena,sizeof(*r));
    *r=(External){.name=name,.sorts=sorts,.arity=n,.types="",.next=t->relations};
    for (size_t i=0;i<n;++i)
        r->types=ce_format(&o->arena,"%s %s",r->types,quote(&o->arena,sorts[i]));
    t->relations=r;
    return r;
}

static void provide_row(Oslf *o, External *r, const char *values, const char **columns) {
    Tuple *row=ce_alloc(&o->arena,sizeof(*row));
    *row=(Tuple){.values=ce_format(&o->arena,"%s",values),.columns=columns};
    if (r->last) r->last->next=row;
    else r->first=row;
    r->last=row;
    ++r->count;
    r->supplied=true;
}

static bool read_row(Graph *g, char *line) {
    Oslf *o=g->o;
    CeAtom *app;
    if (!ce_atom_read(&o->arena,ce_cstr(&o->arena,line),&app,&o->error)) return false;
    const char *name=app->len?atom_text(app->items[0]):NULL;
    if (!name || !*name || same(name,"eq")) return fail(g,"expected a table row (Relation argument ...)");
    if (judgment(&o->guest,name)) return fail(g,"an authored judgment already supplies this relation");
    External *r=relation_named(&o->guest,name);
    size_t n=app->len-1;
    if (r && (provider_taken(o,r) || r->arity!=n)) return fail(g,"wrong table arity or competing providers");
    const char **sorts=r?r->sorts:ce_alloc(&o->arena,n*sizeof(*sorts));
    const char *values="";
    const char **columns=ce_alloc(&o->arena,n*sizeof(*columns));
    for (size_t i=0;i<n;++i) {
        Node *item=read_term(g,app->items[i+1],sorts[i],NULL,NULL,false);
        if (!item || item->open || item->lambda || g->incomplete)
            return fail(g,"expected a well-sorted closed value in a relation table");
        if (!r) sorts[i]=item->sort;
        columns[i]=ce_format(&o->arena,"%s",item->text);
        values=ce_format(&g->arena,"%s %s",values,item->text);
    }
    if (!r) r=table_signature(o,name,sorts,n);
    provide_row(o,r,values,columns);
    return true;
}

/* Materialize a complement used as a rule premise only on sorts that
 * are exhaustively enumerable. A unary observation alone can just test
 * membership of the given argument, including in an infinite sort. */
static bool complement_rows(Graph *g, External *r, size_t index, const char *values) {
    if (!g->remaining) return false;
    --g->remaining;
    if (index==r->arity) {
        for (Tuple *row=r->negative->first;row;row=row->next) if (same(row->values,values)) return true;
        /* These rows implement a written premise. Observations of the
         * complement always consult the columns of the original table. */
        provide_row(g->o,r,values,NULL);
        return true;
    }
    for (Node *n=g->nodes;n;n=n->next)
        if (!n->open && same(n->sort,r->sorts[index]) &&
            !complement_rows(g,r,index+1,ce_format(&g->arena,"%s %s",values,n->text)))
            return false;
    return true;
}

static bool close_relation(Graph *g, char *line) {
    char *save=NULL;
    const char *name=strtok_r(line," \t",&save), *opposite=strtok_r(NULL," \t",&save);
    if (!name || strtok_r(NULL," \t",&save) || same(name,opposite) ||
        same(name,"eq") || same(opposite,"eq")) return fail(g,"expected closed Relation [Complement]");
    Oslf *o=g->o;
    External *r=relation_named(&o->guest,name), *other=relation_named(&o->guest,opposite);
    if (!opposite) {
        if (!r || provider_taken(o,r) || r->negative || r->closed)
            return fail(g,"unknown, supplied or duplicate relation closure");
        r->closed=r->supplied=true;
        return true;
    }
    if (!r && !other) return fail(g,"an empty table needs a relation signature");
    if (!r) r=table_signature(o,name,other->sorts,other->arity);
    if (!other) other=table_signature(o,opposite,r->sorts,r->arity);
    if (!same(r->types,other->types) || provider_taken(o,r) || provider_taken(o,other) ||
        r->closed || r->negative || other->supplied)
        return fail(g,"incompatible or duplicate closed table");
    r->closed=true;
    r->supplied=other->supplied=true;
    other->negative=r;
    if (!other->declared) return true;
    for (size_t i=0;i<other->arity;++i)
        if (!enumerate(g,other->sorts[i],NULL))
            return fail(g,"a complement used by a rule needs enumerable arguments");
    if (!complement_rows(g,other,0,"")) return fail(g,"complement enumeration exhausted its allowance");
    return true;
}

static bool read_rows(Graph *g) {
    Oslf *o=g->o;
    if (!o->tables) return true;
    CeText source;
    if (!ce_read_file(&o->arena,o->tables,&source,&o->error)) return false;
    if (memchr(source.data,0,source.len)) return fail(g,"embedded zero in a relation table");
    /* Closure lines can precede facts. Read all facts first. */
    size_t count=0, lines=1;
    for (size_t i=0;i<source.len;++i) lines+=source.data[i]=='\n';
    char **closing=ce_alloc(&g->arena,lines*sizeof(*closing));
    char *save=NULL;
    for (char *s=strtok_r((char *)source.data,"\n",&save);s;s=strtok_r(NULL,"\n",&save)) {
        s=trim(s);
        if (!*s || *s=='#') continue;
        if (!strncmp(s,"closed",6) && (s[6]==' ' || s[6]=='\t')) closing[count++]=s+7;
        else if (!read_row(g,s)) return false;
    }
    for (size_t i=0;i<count;++i) if (!close_relation(g,closing[i])) return false;
    return true;
}

static bool install_providers(Graph *g) {
    Oslf *o=g->o;
    Theory *t=&o->guest;
    if (!choose_provider(o) || !read_rows(g)) return false;
    CeArena *arena=&o->arena;
    char *data=NULL;
    size_t bytes=0;
    FILE *out=open_memstream(&data,&bytes);
    if (!out) return fail(g,"cannot open relation stream");
    bool control=t->control && t->control->before_tables;
    fputs(control?t->control->before_tables:t->program,out);
    for (Node *n=g->nodes;n;n=n->next) if (n->literal) ++t->nliterals;
    t->literals=ce_alloc(arena,t->nliterals*sizeof(*t->literals));
    size_t count=0;
    for (Node *n=g->nodes;n;n=n->next) if (n->literal) {
        t->literals[count++]=ce_format(arena,"%s",n->literal);
        fprintf(out,"(result-sort %s %s)\n",quote(arena,n->literal),quote(arena,n->sort));
    }
    for (External *r=t->relations;r;r=r->next) {
        if (r->via) {
            Constructor *c=r->via;
            fprintf(out,"(relation-step %s (sorts%s) (from %s %s",quote(arena,r->name),r->types,
                    quote(arena,c->sort),quote(arena,c->name));
            for (size_t i=0;i<c->arity;++i) fprintf(out," %zu",i);
            fprintf(out,") (to %s %zu))\n",quote(arena,r->sorts[c->arity]),c->arity);
        } else if (r->supplied && r->declared) {
            fprintf(out,"(%s %s (sorts%s)",r->closed || r->negative?"relation-table":"relation-facts",
                    quote(arena,r->name),r->types);
            for (Tuple *row=r->first;row;row=row->next) fprintf(out," (tuple%s)",row->values);
            fputs(")\n",out);
        }
    }
    if (control) gslt_control_tables(t,out);
    if (fclose(out)) { free(data); return fail(g,"cannot finish relation stream"); }
    t->program=(char *)ce_text(arena,data,bytes).data;
    free(data);
    return true;
}

bool oslf_tables(Oslf *o) {
    if (!o->tables && !o->via) return true;
    Graph g={.o=o,.remaining=100000,.canonical=100000};
    bool ok=install_providers(&g);
    ce_arena_free(&g.arena);
    return ok;
}
