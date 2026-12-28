/* Participants are opt-in permissions, not individually executable
 * grants. Their rule schemas open independently. Only the issuer's
 * explicit ports connect the resulting variable frames. */
static bool relay_port_occurs(const Atom *term, void *data) {
    const Atom *variable = data;
    return term->kind == ATOM_VAR && var_id_eq(term->var_id, variable->var_id);
}

static bool relay_participant(Atom *spec) {
    if (!relay_tagged(spec, "Participant") || spec->expr.len != 5 || !relay_data(spec)) return false;
    Atom **fields = spec->expr.elems;
    Atom *team = fields[1], *role = fields[2], *ports = fields[3], *rule = fields[4];
    if (!relay_tagged(team, "Team") || team->expr.len < 4 ||
        team->expr.elems[1]->kind != ATOM_SYMBOL || !relay_tagged(ports, "Ports") ||
        !relay_tagged(rule, "Rule") || rule->expr.len != 3) return false;
    bool listed = false;
    for (CettaExprIndex i = 2; i < team->expr.len; ++i) {
        Atom *seat = team->expr.elems[i];
        if (seat->kind != ATOM_SYMBOL) return false;
        for (CettaExprIndex j = 2; j < i; ++j)
            if (atom_eq(seat, team->expr.elems[j])) return false;
        listed |= atom_eq(role, seat);
    }
    if (!listed) return false;

    /* Only the simultaneous fragment: positive ports on the private
     * store, followed by absence checks at the same cut. A delegated
     * evaluator or an aggregate extension is not a read port. */
    Atom *source = rule->expr.elems[1];
    bool list = relay_tagged(source, ",");
    CettaExprLen count = list ? source->expr.len - 1 : 1;
    Atom **items = list ? source->expr.elems + 1 : &source;
    CettaExprLen positive = 0;
    for (CettaExprIndex i = 0; i < count; ++i) {
        Atom *part = items[i];
        if (part->kind != ATOM_EXPR || part->expr.len != 2) return false;
        if (relay_tagged(part, "absent")) continue;
        if (positive != i || (!relay_tagged(part, "read") && !relay_tagged(part, "take"))) return false;
        ++positive;
    }
    for (CettaExprIndex i = 1; i < ports->expr.len; ++i) {
        Atom *port = ports->expr.elems[i];
        if (port->kind != ATOM_EXPR || port->expr.len != 2 ||
            port->expr.elems[0]->kind != ATOM_SYMBOL || port->expr.elems[1]->kind != ATOM_VAR) return false;
        for (CettaExprIndex j = 1; j < i; ++j) {
            Atom *other = ports->expr.elems[j];
            if (atom_eq(port->expr.elems[0], other->expr.elems[0]) ||
                atom_eq(port->expr.elems[1], other->expr.elems[1])) return false;
        }
        bool bound = false;
        for (CettaExprIndex j = 0; j < positive && !bound; ++j) {
            bool complete = false;
            bound = atom_graph_any_checked(items[j]->expr.elems[1], relay_port_occurs,
                NULL, port->expr.elems[1], SIZE_MAX, &complete);
            if (!bound && !complete) return false;
        }
        if (!bound) return false;
    }
    return true;
}

typedef struct {
    Atom *name, *representative;
    bool linked;
} RelayPort;

static Atom *relay_connect_port(Arena *arena, Atom *variable, void *context) {
    (void)arena;
    Atom *shared = cetta_var_map_lookup(context, variable->var_id);
    return shared ? shared : variable;
}

static CettaExprLen relay_output_count(Atom *body) {
    return relay_tagged(body, ",") ? body->expr.len - 1 : 1;
}

static bool rigid_key(const TmMachine *, const Atom *);
static bool same_read_key(const TmReadKey *, const Atom *, bool);
static int flat_read_refutes(const TmMachine *, const Atom *, const Atom *, TmCaptureSet *);

/* Find a necessary capacity bound for one group of ports. All reads
 * in a group may use a single survivor. Disregard variable equalities
 * and count even uncertain candidates; this only proves shortages.
 * Probe the largest repeated demand to bound overhead by one scan.
 * The ordinary scoped matcher still chooses every actual witness. */
typedef struct RelayDemand {
    TmReadKey key;
    CettaCount takes;
    bool reads;
    struct RelayDemand *next;
} RelayDemand;

static int relay_room(TmMachine *m, Space *space, Atom **sources, CettaExprLen n) {
    if (m->program->mixed.in_term_binders) return 1;
    RelayDemand *groups = NULL, *best = NULL;
    CettaCount need = 1;
    for (CettaExprIndex i = 0; i < n; ++i) {
        Atom *src = sources[i];
        bool list = relay_tagged(src, ",");
        CettaExprLen length = list ? src->expr.len - 1 : 1;
        Atom **items = list ? src->expr.elems + 1 : &src;
        for (CettaExprIndex j = 0; j < length; ++j) {
            Atom *port = items[j];
            if (relay_tagged(port, "absent")) continue;
            Atom *pattern = port->expr.elems[1];
            if (!rigid_key(m, pattern) || relay_tagged(pattern, ",") ||
                relay_tagged(pattern, "part:match")) continue;
            RelayDemand *group = groups;
            while (group && !same_read_key(&group->key, pattern, true)) group = group->next;
            if (!group) {
                group = work(m, sizeof *group);
                if (!group) return -1;
                group->key.pattern = pattern;
                group->next = groups;
                groups = group;
            }
            if (relay_tagged(port, "take")) ++group->takes;
            else group->reads = true;
            if (group->takes + group->reads > need) {
                best = group;
                need = group->takes + group->reads;
            }
        }
    }
    if (!best) return 1;
    CETTA_SCOPED_SPACE_OBSERVE(scan, space);
    CettaCount end = space_length64(space);
    for (CettaIndex i = 0; i < end && need; ++i) {
        if (end - i < need) return 0;
        if (!cetta_eval_episode_step(&m->episode, 1)) return -1;
        Atom *stored = space_get_at64(space, i);
        if (!stored || tm_capacity_failed()) return -1;
        if (flat_read_refutes(m, best->key.pattern, stored, NULL) != 1) --need;
    }
    return need == 0;
}

/* The public receipt exposes just the declared makes, split by role.
 * A comma in a value returned by a hole is data, not another port. */
static Atom *relay_firing_view(RelayProposal *p, Atom *team, RelayGrant **grants, CettaExprLen n) {
    if (n > SIZE_MAX / sizeof(Atom *) - 2) return NULL;
    Arena *a = &p->arena;
    Atom **packet = arena_alloc(a, (n + 2) * sizeof *packet);
    if (!packet || !(packet[0] = atom_symbol(a, "Firing")) ||
        !(packet[1] = atom_deep_copy_single(a, team->expr.elems[1]))) return NULL;
    CettaExprIndex at = 0;
    for (CettaExprIndex i = 0; i < n; ++i) {
        Atom *body = grants[i]->rule->expr.elems[4]->expr.elems[2];
        CettaExprLen width = relay_output_count(body);
        if (width > p->made->expr.len - at || width > SIZE_MAX / sizeof(Atom *) - 1) return NULL;
        Atom **items = arena_alloc(a, (width + 1) * sizeof *items);
        if (!items || !(items[0] = atom_deep_copy_single(a, team->expr.elems[2+i]))) return NULL;
        if (width) memcpy(items + 1, p->made->expr.elems + at, width * sizeof *items);
        at += width;
        packet[i+2] = atom_expr(a, items, width + 1);
        if (!packet[i+2]) return NULL;
    }
    return at == p->made->expr.len ? atom_expr(a, packet, n + 2) : NULL;
}

/* Replace the private draft, never the ticket, its issuing members,
 * the original marks or the disclosed receipt. On refusal even the
 * draft stays available: a blocker may later be withdrawn. */
static Atom *relay_retarget(TmMachine *m, RelayWorld *world, RelayProposal *old, RelayProposal *p) {
    if (!p->made) return relay_refuse(m, world, old, 0, "blocked");
    if (!atom_eq(old->made, p->made) || old->removed_len != p->removed_len ||
        (old->after != NULL) != (p->after != NULL) ||
        (p->after && (!old->stable || !p->stable)))
        return relay_refuse(m, world, old, 0, "changed-firing");
    Atom *answer = atom_symbol(&m->arena, "revalidated");
    if (!answer) return NULL;
    RelayHistory *h = world->history;
    RelayEvent *event = NULL;
    if (h) {
        int64_t parents[2] = {h->version, old->proposed};
        event = relay_prepare_event(h, &h->arena, "Revalidated", NULL, parents, 2);
        if (!event) return NULL;
    }
    if (!space_read_token_matches_live_space(p->before, world->space))
        return relay_refuse(m, world, old, 0, "stale");
    Space *drop = old->after;
    old->after = p->after;
    p->after = drop;
    old->before = p->before;
    old->through = world->origins->issued;
    if (p->removed_len)
        memcpy(old->removed, p->removed, p->removed_len * sizeof *p->removed);
    if (h) old->proposed = relay_link_event(h, event);
    return answer;
}

static Atom *relay_together(TmMachine *m, TmBranch *b, RelayWorld *world,
                            RelayGrant **grants, Atom *members, RelayProposal *old) {
    Arena *a = &m->arena;
    Space *space = world->space;
    CettaExprLen n = members->expr.len;
    Atom *team = grants[0]->rule->expr.elems[1];
    if (team->expr.len - 2 != n) return atom_symbol(a, "wrong-team");
    CettaExprLen width = 1, capacity = 0;
    for (CettaExprIndex i = 0; i < n; ++i) {
        Atom **spec = grants[i]->rule->expr.elems;
        if (!atom_eq(team, spec[1]) || !atom_eq(team->expr.elems[i+2], spec[2]))
            return atom_symbol(a, "wrong-team");
        CettaExprLen ports = spec[3]->expr.len - 1;
        CettaExprLen makes = relay_output_count(spec[4]->expr.elems[2]);
        if (makes > SIZE_MAX / sizeof(Atom *) - width ||
            ports > SIZE_MAX / sizeof(RelayPort) - capacity) return NULL;
        width += makes;
        capacity += ports;
    }
    RelayPort *links = capacity ? work(m, capacity * sizeof *links) : NULL;
    Atom **sources = work(m, (n + 1) * sizeof *sources);
    Atom **outputs = work(m, width * sizeof *outputs);
    if ((capacity && !links) || !sources || !outputs) return NULL;
    sources[0] = outputs[0] = atom_symbol(a, ",");
    if (!sources[0]) return NULL;
    CettaExprLen used = 0;
    CettaExprIndex at = 1;
    for (CettaExprIndex i = 0; i < n; ++i) {
        if (!cetta_eval_episode_step(&m->episode, 1)) return NULL;
        Atom *opened = fresh_variant(m, &b->bindings, grants[i]->rule, false);
        if (!opened) return NULL;
        Atom *ports = opened->expr.elems[3], *rule = opened->expr.elems[4];
        CettaVarMap ties;
        cetta_var_map_init(&ties);
        for (CettaExprIndex j = 1; j < ports->expr.len; ++j) {
            Atom **port = ports->expr.elems[j]->expr.elems;
            CettaExprIndex k = 0;
            while (k < used && !atom_eq(links[k].name, port[0])) ++k;
            if (k == used) {
                links[used++] = (RelayPort){port[0], port[1], false};
            } else {
                links[k].linked = true;
                if (!cetta_var_map_add(&ties, port[1]->var_id, links[k].representative)) {
                    cetta_var_map_free(&ties);
                    return NULL;
                }
            }
        }
        if (ties.len) rule = cetta_atom_rewrite_vars(a, rule, relay_connect_port, &ties, true);
        cetta_var_map_free(&ties);
        if (!rule) return NULL;
        sources[i+1] = rule->expr.elems[1];
        Atom *out = rule->expr.elems[2];
        if (relay_tagged(out, ",")) {
            for (CettaExprIndex j = 1; j < out->expr.len; ++j) outputs[at++] = out->expr.elems[j];
        } else outputs[at++] = out;
    }
    for (CettaExprIndex i = 0; i < used; ++i)
        if (!links[i].linked) return atom_symbol(a, "unlinked-port");
    size_t count = old ? old->route.len : 0;
    CettaIndex *slots = count ? work(m, count * sizeof *slots) : NULL;
    if (count && !slots) return NULL;
    if (old) {
        if (!world->origins) return NULL;
        for (size_t i = 0; i < count; ++i) {
            CettaIndex id = old->route.slots[i];
            slots[i] = id ? relay_origin(world->origins, id, true) : 0;
            if (id && !slots[i]) return relay_refuse(m, world, old, 0, "lost-occurrence");
        }
    } else {
        int room = relay_room(m, space, sources + 1, n);
        if (room < 1) return room < 0 ? NULL : atom_symbol(a, "no-match");
    }
    Atom *sources_term = atom_expr(a, sources, n + 1);
    Atom *outputs_term = atom_expr(a, outputs, width);
    if (!sources_term || !outputs_term) return NULL;
    CettaTransformRoute route = {.slots = slots, .len = count, .replay = old != NULL,
        .old_prefix = old ? relay_old_prefix(world->origins, old->through) : 0};
    RelayProposal *p = relay_prepare_rule(m, b, space, 0, sources_term, outputs_term, members, route);
    if (!p) return NULL;
    if (p->made) {
        p->made = relay_firing_view(p, team, grants, n);
        if (!p->made) { relay_free_proposal(p); return NULL; }
    }
    if (old) {
        Atom *answer = relay_retarget(m, world, old, p);
        relay_free_proposal(p);
        return answer;
    }
    if (!p->made) { relay_free_proposal(p); return atom_symbol(a, "no-match"); }
    if (!relay_track(world)) { relay_free_proposal(p); return NULL; }
    p->through = world->origins->issued;
    count = p->route.len;
    slots = p->route.slots;
    p->route.slots = count ? arena_alloc(&p->arena, count * sizeof *slots) : NULL;
    if (count && !p->route.slots) { relay_free_proposal(p); return NULL; }
    for (size_t i = 0; i < count; ++i) {
        CettaIndex id = slots[i] ? relay_origin(world->origins, slots[i], false) : 0;
        if (slots[i] && !id) { relay_free_proposal(p); return NULL; }
        p->route.slots[i] = id;
    }
    return relay_publish(m, relay_proposal_kind, p, relay_free_proposal);
}
