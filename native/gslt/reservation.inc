/* The allocation request is binary. Its input is a bound supply and
 * its output must be a new parameter. The typed rule, not the shape of
 * the program being run, determines where its reservation is recorded. */
static bool reserve_request(Frame *f, CeTree *args) {
    GsltReader *o=f->o;
    if (args->len!=2 || f->issued || same(o->allocate,"eq"))
        return ce_error(o->error,args->offset,"expected one allocation request with two ports");
    CeTree *w=child(child(args,0),0), *n=child(child(args,1),0);
    if (!tag(o,w,"PVar") || !tag(o,n,"PVar"))
        return ce_error(o->error,args->offset,"expected a supply and an output variable");
    Var *world=lookup(f,name_of(o,child(w,0))), *fresh=lookup(f,name_of(o,child(n,0)));
    if (!world || !world->bound || world->capture || world->equal || !fresh || fresh->bound ||
        same(world->sort,fresh->sort))
        return ce_error(o->error,args->offset,"allocation needs a supply and a separate unused output");
    f->world=world;
    f->issued=fresh;
    return true;
}

static bool has_port(RuleView *v, size_t port) {
    return v && port && v->port==port;
}

static bool reserve_result(Frame *f) {
    Rule *r=f->row;
    RuleView *left=r->input, *right=r->output;
    Allocation *a=&f->theory->allocation;
    size_t input=f->world->port, atom=f->issued->port;
    if (!left || !right || !left->head || left->head!=right->head || left->head->element)
        return ce_error(f->o->error,r->declaration->offset,"allocation must keep the configuration carrier");
    size_t cell=0;
    while (cell<left->arity && !has_port(left->parts[cell],input)) ++cell;
    RuleView *update=cell<left->arity?right->parts[cell]:NULL;
    if (!update || !update->head || update->head->element || update->arity!=2)
        return ce_error(f->o->error,r->declaration->offset,"allocation must extend the incoming supply");
    size_t prior=has_port(update->parts[0],input)?0:1;
    if (!has_port(update->parts[prior],input) || !has_port(update->parts[1-prior],atom))
        return ce_error(f->o->error,r->declaration->offset,"expected the old supply and the issued atom");
    if (a->run && (a->run!=left->head || a->world_slot!=cell ||
                   a->reserve!=update->head || a->prior_slot!=prior))
        return ce_error(f->o->error,r->declaration->offset,"conflicting allocation sites");
    a->run=left->head;
    a->reserve=update->head;
    a->world_slot=cell;
    a->prior_slot=prior;
    r->issues=true;
    return true;
}

static bool preserves_supply(Allocation *a, Rule *r) {
    if (r->issues) return true;
    if (r->context) return r->owner!=a->run || r->slot!=a->world_slot;
    if (!same(r->from,a->run->sort) && !same(r->to,a->run->sort)) return true;
    if (!r->input || !r->output || r->input->head!=a->run || r->output->head!=a->run)
        return false;
    RuleView *input=r->input->parts[a->world_slot];
    return input && has_port(r->output->parts[a->world_slot],input->port);
}

static bool finish_reading(GsltReader *o, Theory *t) {
    if (o->reflect && !t->received) return ce_error(o->error,0,"unknown reflective delivery rule");
    if (!o->allocate) return true;
    Allocation *a=&t->allocation;
    if (!a->run) return ce_error(o->error,0,"unknown allocation relation");
    const char *world=a->reserve->sort, *atom=a->reserve->args[1-a->prior_slot].sort;
    if (same(world,a->run->sort) || same(atom,a->run->sort) ||
        scalar_kind(t,world) || scalar_kind(t,atom) || token_at(t,world) || token_at(t,atom))
        return ce_error(o->error,0,"allocation needs distinct configuration, supply and atom sorts");
    for (size_t i=0;i<t->nterms;++i) {
        Constructor *c=&t->terms[i];
        for (size_t j=0;j<c->arity;++j) {
            Slot *slot=&c->args[j];
            bool cell=(c==a->reserve && j==a->prior_slot) || (c==a->run && j==a->world_slot);
            if (same(slot->sort,a->run->sort) || (same(slot->sort,world) && !cell) ||
                binds_sort(*slot,a->run->sort) || binds_sort(*slot,world))
                return ce_error(o->error,0,"allocation needs a single configuration with its own supply");
        }
        if (same(c->sort,world) && c!=a->reserve) {
            if (a->start || c->arity) return ce_error(o->error,0,"allocation needs a free world with one initial value");
            a->start=c;
        }
    }
    if (!a->start) return ce_error(o->error,0,"allocation needs a world of atom reservations");
    for (size_t i=0;i<t->nrules;++i) {
        Rule *r=&t->rules[i];
        if (rule_starts(t,r,world) || rule_returns(t,r,world) || !preserves_supply(a,r))
            return ce_error(o->error,r->declaration->offset,"rule %s can change the supply outside allocation",r->name);
        if (!r->context && r->step_premise)
            return ce_error(o->error,r->declaration->offset,
                            "indirect allocation needs a provider for derived configurations");
    }
    return true;
}
