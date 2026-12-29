/* Each configuration carries a free finite supply. Symbols provided by
 * the caller (var:) and private handles issued here (new:) are disjoint.
 * The next ordinal depends solely on the configuration, never on branch
 * order, wall time or the history of the query handle. A simultaneous
 * batch of allocators would need a joint reservation step. */
static const char *allocation_table(Graph *g, Node *state) {
    Allocation *a=&g->o->guest.allocation;
    if (state->head!=a->run) return NULL;
    Node *world=state->parts[a->world_slot], *w=world;
    size_t size=0;
    while (w->head==a->reserve) {
        Node *name=w->parts[1-a->prior_slot];
        if (!name->atom || contains_node(w->parts[a->prior_slot],name)) {
            fail(g,"a supply must reserve distinct atoms");
            return NULL;
        }
        ++size;
        w=w->parts[a->prior_slot];
    }
    if (w->head!=a->start) {
        fail(g,"a supply must end in its initial value");
        return NULL;
    }
    CeArena *arena=&g->arena;
    const char *sort=a->reserve->args[1-a->prior_slot].sort;
    Node *next=free_name(g,sort,ce_format(arena,"new:%zu",size));
    if (contains_node(state,next)) {
        fail(g,"the supply does not account for the live private names");
        return NULL;
    }
    return ce_format(arena,"(relation-table %s (sorts %s %s) (tuple %s %s))",
        quote(arena,g->o->allocate),quote(arena,world->sort),quote(arena,sort),world->text,next->text);
}
