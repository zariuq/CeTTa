/* A program that answers one command after the other. What its declarations
 * need is made ready once. The store changes with the commands that change it.
 * A session also keeps tables of terms, whose entries later texts name by
 * number, and lines.
 *
 * A line is a sequent under a label: names with their sorts, hypotheses, and a
 * judgment. It says that at all values of the names, the judgment is derivable
 * wherever the hypotheses are. A derivation cites it as an inference. A line is
 * either taken as given, or it is the last sequent of a derivation that holds
 * at all these values: then it adds no judgment to those that are derivable, and
 * no question looks for it. */

typedef struct {
    TcTerm name;
    ReceiptTable entries;
    size_t capacity;
    uint32_t noted;         /* the entries that `shown` has looked at */
    uint32_t held;          /* the entries that were not released */
    uint32_t retained;      /* prefix watermark: entries [0..retained) already in session->prefix */
} SessionTable;

/* An entry of a table, by its number, with the place of the next one that shows
 * the same value, and in the first of them that of the last. Places count from
 * one, zero is none. */
typedef struct { uint64_t number; uint32_t table, next, last; } SessionPlace;

struct TcJudgmentSession {
    TcProgram *executor;   /* when reading a typed Transform file, the only executable program */
    TcJudgments *program;   /* as it was read, with the commands that wait */
    TcJudgments view;       /* the same with what a run adds */
    tc_contexts *declared;  /* the contexts of the program's own derivations */
    TcProgram *store;
    TcInterpretation how;
    const TcJudgmentStore *host;
    TcSpelling returned;
    TcSpellingWrites temporary;
    JudgmentDisplay display;
    ProgramView formation;
    JudgmentReading *definitions;
    JudgmentSites sites;
    JudgmentEntry entry;
    JudgmentReadView retained;
    bool checks, proofs, written;    /* the marks that the declarations left */
    bool show_selected;
    Form binder;
    TcOutside outside, command;   /* in a command, as in a program, no assumption is a sequent */
    SessionTable *tables;
    size_t ntables, table_capacity;
    TcTermMemo table_places, line_places;   /* by name and by label, from one */
    TcTerm filling;         /* the name of the table that this operation adds */
    /* The terms whose entry has their parts in its text, each with the place of
     * the first such entry that was not released. A value is told by these. */
    ReceiptTerms shown;
    size_t past;            /* the places whose entry was released */
    TcTermMemo sorts;       /* what the program uses as sorts, once a constructor was added */
    SessionPlace *places;
    size_t place_capacity;
    /* The inferences of the lines stand behind those of the program. */
    tc_call_rule *rules;
    JudgmentLemma *lines;
    size_t first_line, nlines, rule_capacity, line_capacity;
    TcTermMemo hypotheses;  /* the places from one of the lines that stand for a sequent, while a derivation is read */
    tr_state *nothing;      /* a store without atoms */
    size_t permanent;       /* the terms before this place stay. Zero: all terms do */
    size_t least, room;     /* the size of the table at which terms are dropped: at first, and the next time */
    TcTermRoom inside;      /* for the terms that a question makes and that nobody needs before it is answered */
    /* Monotone root prefix for append-only session collections; reset on any release or destructive commit. */
    TcRootPrefix *prefix;
    uint64_t prefix_collection;
    const tr_state *retained_frame;
    bool frame_dirty;
    size_t retained_displays;
    size_t retained_constructors;
    size_t retained_sorts;
    size_t retained_tables;
    size_t retained_lines;
    TcTerms *region_overlay;/* opt-in single-worker scratch overlay (CETTA_TCALC_REGION=1) */
    TcRegionStats region_stats;
};

static void session_reset_prefix(TcJudgmentSession *session) {
    tc_root_prefix_free(session->prefix);
    session->prefix = NULL;
    session->prefix_collection = 0;
    session->retained_frame = NULL;
    session->frame_dirty = true;
    session->retained_displays = 0;
    session->retained_constructors = 0;
    session->retained_sorts = 0;
    session->retained_tables = 0;
    session->retained_lines = 0;
    for (size_t i = 0; i < session->ntables; ++i) session->tables[i].retained = 0;
}

static bool tcalc_region_enabled(void) {
    const char *env = getenv("CETTA_TCALC_REGION");
    if (!env || !*env) return false;
    return strcmp(env, "1") == 0 || strcmp(env, "on") == 0 ||
           strcmp(env, "yes") == 0 || strcmp(env, "true") == 0;
}

static TcTerms *session_region_overlay(TcJudgmentSession *session) {
    if (!session || !tcalc_region_enabled()) return NULL;
    TcTerms *base = tc_program_terms(session->store);
    if (!base || base->digits || base->base_nodes) return NULL;
    if (!session->region_overlay) session->region_overlay = tc_terms_new_overlay(base);
    return session->region_overlay;
}

void tc_session_region_stats(const TcJudgmentSession *session, TcRegionStats *out) {
    if (!out) return;
    if (!session) *out = (TcRegionStats){0};
    else *out = session->region_stats;
}

/* ---- Tables and lines ------------------------------------------------------ */

static SessionTable *session_table(const TcJudgmentSession *session, TcTerm name) {
    TcTerm place = tc_memo_get(&session->table_places, name);
    return place ? &session->tables[place - 1] : NULL;
}

static bool session_entry(void *data, TcTerm name, uint64_t number, EntryTerm *entry) {
    SessionTable *table = session_table(data, name);
    return table && receipt_known(&table->entries, number, entry);
}

/* The line with this label, or NULL. One that was taken back leaves its label
 * without a line. */
static const JudgmentLemma *session_labeled(const TcJudgmentSession *session, TcTerm label) {
    TcTerm place = tc_memo_get(&session->line_places, label);
    const JudgmentLemma *line = place && place <= session->nlines ? &session->lines[place - 1] : NULL;
    return line && line->label == label ? line : NULL;
}

static OutsideLine session_outside_line(const TcJudgmentSession *session, const JudgmentLemma *line) {
    return line ? (OutsideLine){session->outside.inferences + (size_t)(line - session->lines), line->parameters, line->nouter, line->outer} :
                  (OutsideLine){.place = SIZE_MAX};
}

static OutsideLine session_line_place(void *data, TcTerm label) {
    return session_outside_line(data, session_labeled(data, label));
}

/* Only so many lines stay. */
static void session_drop_lines(TcJudgmentSession *session, size_t count) {
    size_t before = session->sites.count;
    while (session->nlines > count) {
        --session->nlines;
        free((void *)session->lines[session->nlines].context);
        free(session->lines[session->nlines].outer);
        if (session->executor) continue;
        tc_call_rule *rule = &session->rules[session->first_line + session->nlines];
        judgment_goals_free(rule->goals, rule->ngoals);
        free((void *)rule->fresh_parents);
    }
    session->sites.count = session->first_line + session->nlines;
    session->view.nlines = session->nlines;
    if (session->nlines < session->retained_lines) session_reset_prefix(session);
    if (!session->executor && session->sites.count < before)
        tc_inference_index_shorten(session->sites.index, session->sites.count, before);
}

/* A typed file retains the sequent itself. Its Pi telescope preserves
 * the scope of each parameter across the conclusion and hypotheses. */
static TcTerm session_closed_line(TcJudgmentSession *session, TcTerms *terms, const JudgmentLemma *line) {
    size_t n = line->ncontext;
    if (n >= UINT32_MAX-1) return 0;
    tc_assumption *rows = calloc(n+1, sizeof *rows);
    if (!rows) return 0;
    if (n) memcpy(rows, line->context, n * sizeof *rows);
    rows[n] = (tc_assumption){.judgment = line->conclusion.mode,
                              .input = line->conclusion.input, .output = line->conclusion.output};
    tr_term claim = judgment_close_sequent(session->program, terms, rows, n+1);
    free(rows);
    return claim ? tr_value_written(session->program->context, claim) : 0;
}

/* Takes the context of the line and its outer names. */
static bool session_add_inference(TcJudgmentSession *session, TcTerms *terms, JudgmentLemma *line) {
    size_t place = session->sites.count;
    for (size_t i = 0; i < line->ncontext; ++i) line->parameters += line->context[i].family == JUDGMENT_BINDING;
    JudgmentLemma *lines = judgment_grow(session->lines, session->nlines, &session->line_capacity, sizeof(*lines));
    if (lines) session->view.lines = session->lines = lines;
    tc_call_rule *rules = NULL;
    tc_call_rule rule = {0};
    bool ok = lines && session->nlines < UINT32_MAX - 1;
    if (ok && session->executor) {
        line->telescope = session_closed_line(session, terms, line);
        ok = line->telescope != 0;
    } else if (ok) {
        rules = judgment_grow(session->rules, place, &session->rule_capacity, sizeof(*rules));
        if (rules) session->sites.rules = session->rules = rules;
        ok = rules && judgment_lemma_rule(session->program, terms, line, line->conclusion.mode, &rule);
    }
    if (!ok) {
        free((void *)line->context);
        free(line->outer);
        return false;
    }
    if (rules && line->parameters) {   /* the values at which it is cited have the sorts of its names */
        rule.parameters = line->parameters;
        rule.check_parameters = judgment_parameters_formed;
        rule.parameter_data = &session->sites;
    }
    if (rules) rules[place] = rule;
    lines[session->nlines++] = *line;
    ++session->sites.count;
    session->view.nlines = session->nlines;
    return true;
}

/* Takes the context of the line. */
static bool session_add_line(TcJudgmentSession *session, Reader *r, TcTerm label, JudgmentLemma *line) {
    line->label = label;
    if (!session_add_inference(session, r->terms, line)) return no_memory(r);
    if (tc_memo_put(&session->line_places, label, (TcTerm)session->nlines)) return true;
    session_drop_lines(session, session->nlines - 1);
    return no_memory(r);
}

typedef struct {
    tr_ctx *context;
    tr_term *names;
    size_t count, capacity;
} SessionOuterNames;

static bool session_outer_name(uint32_t number, void *data) {
    SessionOuterNames *outer = data;
    tr_term *names = judgment_grow(outer->names, outer->count, &outer->capacity, sizeof(*names));
    if (!names) return false;
    outer->names = names;
    return (names[outer->count++] = tr_name(outer->context, number)) != TR_NONE;
}

/* A sequent among the assumptions of a step is an inference there. It stands
 * behind the lines until the derivation is checked, and only the steps cite it
 * that have it in their context. The names that it has from the context are
 * none of its own: each step gives them as themselves. */
static OutsideLine session_hypothesis(void *data, tr_term sequent) {
    TcJudgmentSession *session = data;
    TcTerm place = tc_memo_get(&session->hypotheses, sequent);
    if (place) return session_outside_line(session, &session->lines[place - 1]);
    TcTerms *terms = tc_program_terms(session->store);
    tr_ctx *context = session->program->context;
    SessionOuterNames outer = {.context = context};
    JudgmentSequent says;
    if (!tr_term_visit_names(context, sequent, 0, session_outer_name, &outer) || outer.count > UINT32_MAX ||
        !judgment_open_sequent(session->program, terms, sequent, tr_term_names(context, sequent), &says)) {
        free(outer.names);
        return session_outside_line(session, NULL);
    }
    tc_assumption conclusion = says.entries[says.count - 1];
    JudgmentLemma line = {.context = says.entries, .ncontext = says.count - 1, .only_cited = true, .deeper = UINT64_MAX,
                          .conclusion = {conclusion.judgment, conclusion.input, conclusion.output},
                          .outer = outer.names, .nouter = (uint32_t)outer.count};
    if (!session_add_inference(session, terms, &line)) return session_outside_line(session, NULL);
    if (!tc_memo_put(&session->hypotheses, sequent, (TcTerm)session->nlines)) {
        session_drop_lines(session, session->nlines - 1);
        return session_outside_line(session, NULL);
    }
    return session_outside_line(session, &session->lines[session->nlines - 1]);
}

/* The table of this name, a new one if there is none, whose first entry then
 * has this number. */
static SessionTable *session_open_table(TcJudgmentSession *session, Reader *r, const Form *name, uint64_t first) {
    if (name->kind != F_SYMBOL) {
        fail(r, name->line, name->column, "the name of a table is a word");
        return NULL;
    }
    TcTerm word = tc_symbol(r->terms, name->text, name->length);
    SessionTable *table = word ? session_table(session, word) : NULL;
    if (table) return table;
    SessionTable *tables = word && session->ntables < UINT32_MAX - 1 ?
        judgment_grow(session->tables, session->ntables, &session->table_capacity, sizeof(*tables)) : NULL;
    if (tables) session->tables = tables;
    if (!tables || !tc_memo_put(&session->table_places, word, (TcTerm)(session->ntables + 1))) {
        no_memory(r);
        return NULL;
    }
    session->filling = word;
    tables[session->ntables] = (SessionTable){.name = word, .entries.first = first};
    return &tables[session->ntables];
}

/* A new table stays if the operation that adds it succeeds. */
static void session_keep_table(TcJudgmentSession *session, bool ok) {
    TcTerm word = session->filling;
    session->filling = 0;
    if (word && ok) ++session->ntables;
    else if (word) {
        free(session->tables[session->ntables].entries.cells);
        tc_memo_replace(&session->table_places, word, 0);
    }
}

static bool session_reserve(Reader *r, SessionTable *table, size_t more) {
    if (more > UINT32_MAX - table->entries.count || table->entries.first > (uint64_t)INT64_MAX - table->entries.count - more)
        return fail(r, r->line, r->column, "a table has at most 2^32 - 1 entries");
    while (table->capacity < table->entries.count + more) {
        ReceiptCell *cells = judgment_grow(table->entries.cells, table->capacity, &table->capacity, sizeof(*cells));
        if (!cells) return no_memory(r);
        table->entries.cells = cells;
    }
    return true;
}

/* The store as the commands have left it. */
static bool session_state(TcJudgmentSession *session) {
    return judgment_state(&session->view, session->store, session->host, session->sites.set != NULL, &session->entry);
}

/* The same as the status of an operation that needs it: 1 for memory that ran out, 2 with a message if an atom cannot
 * be read. */
static int session_ready(TcJudgmentSession *session, FILE *err) {
    if (session_state(session)) return 0;
    if (tc_program_terms(session->store)->failed || tc_memory_short()) return 1;
    fputs("error: could not read the entry store as closed terms\n", err);
    return 2;
}

/* ---- Open and close -------------------------------------------------------- */

/* A derivation that was read again is forgotten, with what it asked to observe. */
static void session_forget_receipt(TcJudgmentSession *session) {
    TcJudgments *program = session->program;
    judgment_free_derivation(program->receipt, program->receipt_contexts, program->nreceipt);
    free((void *)program->receipt_context);
    if (program->contexts != session->declared) tc_contexts_free(program->contexts);
    program->contexts = session->declared;
    program->receipt = NULL;
    program->receipt_contexts = NULL;
    program->receipt_context = NULL;
    program->nreceipt = program->nreceipt_context = 0;
    program->expected_root = (JudgmentConclusion){0};
    program->open_receipt = program->shared_receipt = false;
    program->instances = program->premise_scopes = program->computations = false;
    program->computation_citations = program->computation_occurrences = program->computation_selections = false;
    program->computation_constructors = 0;
    program->check_formation = session->checks;
    program->proofs = session->proofs;
    program->written = session->written;
}

/* What the program holds now, for a run. The sites keep the address of the
 * view, and nothing of an earlier question. A collection that a run has met
 * stays in the store and in the tables. */
static void session_look(TcJudgmentSession *session) {
    tr_ctx_set_limit(session->program->context, TR_BUDGET);
    /* A new formation may admit more constructor arguments. */
    finite_signature_close(session->sites.finite);
    session->sites.finite = NULL;
    session->sites.question = 0;
    session->returned = session->display.computations = 0;
    session->program->open_collections |= session->view.open_collections;
    session->view = *session->program;
    session->view.display = &session->display;
    if (session->view.listing.source && !session->view.returned_names) session->view.returned_names = &session->returned;
    session->view.lines = session->lines;
    session->view.nlines = session->nlines;
    session->view.first_line = session->first_line;
    session->formation = tc_program_view(session->store);
    session->formation.proof_suggestions = session->view.suggestions;
    session->formation.proof_assumptions = session->view.assumptions;
}

void tc_judgment_session_close(TcJudgmentSession *session) {
    if (!session) return;
    session_reset_prefix(session);
    session_forget_receipt(session);
    for (size_t i = 0; i < session->ntables; ++i) free(session->tables[i].entries.cells);
    session_drop_lines(session, 0);
    free(session->tables); free(session->lines); free(session->rules);
    free(session->table_places.slots); free(session->line_places.slots); free(session->sorts.slots);
    free(session->hypotheses.slots);
    receipt_free(&session->shown);
    free(session->places);
    free(session->temporary.slots);
    tr_state_free(session->nothing);
    judgment_view_release(&session->retained);
    judgment_entry_free(&session->entry);
    judgment_sites_close(&session->sites);
    judgment_free_readings(session->definitions, session->program->nlemmas);
    tc_terms_free(session->region_overlay);
    free(session);
}

/* A question can assume hypotheses. The declarations are checked before any
 * of those assumptions is visible. NULL with the exit status where the program
 * answers nothing. */
static TcJudgmentSession *session_open(TcJudgments *program, TcProgram *store, const TcInterpretation *how,
                                       const TcJudgmentStore *host, FILE *out, FILE *err, int *status) {
    ProgramView formation = tc_program_view(store);
    *status = 2;
    for (size_t i = 0; i < formation.rules; ++i) {
        if (formation.rule[i].contextual) continue;
        fputs("error: an explicit query program uses a command to advance its store\n", err);
        return NULL;
    }
    *status = 1;
    TcJudgmentSession *session = calloc(1, sizeof(*session));
    if (!session) return NULL;
    session->program = program;
    session->declared = program->contexts;
    session->store = store;
    session->how = *how;
    session->host = host;
    session->display = (JudgmentDisplay){.initial = store};
    session->checks = program->check_formation;
    session->proofs = program->proofs;
    session->written = program->written;
    session->definitions = program->definitions && program->nlemmas ?
        calloc(program->nlemmas, sizeof(*session->definitions)) : NULL;
    if (program->definitions && program->nlemmas && !session->definitions) { free(session); return NULL; }
    session_look(session);
    session->formation.proof_suggestions = session->formation.proof_assumptions = 0;
    if (!judgment_sites_open(&session->view, (JudgmentProof){tc_program_terms(store), &session->formation, &session->how},
                             how->budget, session->definitions, out, &session->sites)) {
        judgment_free_readings(session->definitions, program->nlemmas);
        free(session);
        return NULL;
    }
    session->first_line = session->sites.count;
    if (how->store == TC_STORE_SET) session->sites.set = &session->entry;
    if (session->sites.declarations != TR_ADMITTED) {
        *status = ferror(out) || tc_memory_short() || tc_program_terms(store)->failed ? 1 : 0;
        tc_judgment_session_close(session);
        return NULL;
    }
    session_look(session);
    *status = 0;
    return session;
}

/* A proof question can come at any time, so its inference is made ready too. */
static TcJudgmentSession *session_attach(TcJudgmentSession *session, int *status) {
    TcJudgments *program = session->program;
    size_t count = session->first_line;
    if (!session->executor) {
        session->rule_capacity = count + 8;
        session->rules = calloc(session->rule_capacity, sizeof(*session->rules));
        session->nothing = tr_state_new(program->context);
        if (!session->rules || !session->nothing) {
            tc_judgment_session_close(session);
            *status = 1;
            return NULL;
        }
        if (count) memcpy(session->rules, session->sites.rules, count * sizeof(*session->rules));
        session->sites.rules = session->rules;
    }
    session->outside = (TcOutside){session, session->store, program->context, session_entry, session_line_place,
                                   session_hypothesis, session->executor ? program->nproof_ports : count};
    session->command = session->outside;
    session->command.hypothesis = NULL;
    if (program->binder)
        session->binder = (Form){.kind = F_SYMBOL, .text = program->binder, .length = strlen(program->binder)};
    return session;
}

TcJudgmentSession *tc_judgment_session_open(TcJudgments *program, TcProgram *store, const TcInterpretation *how,
                                            const TcJudgmentStore *host, FILE *out, FILE *err, int *status) {
    bool proofs = program->proofs;
    program->proofs = program->definitions = true;
    TcJudgmentSession *session = session_open(program, store, how, host, out, err, status);
    program->proofs = proofs;
    if (!session) return NULL;
    session->proofs = proofs;
    return session_attach(session, status);
}

/* ---- Questions and commands ------------------------------------------------ */

typedef struct {
    tc_call_report report;
    TcDerivationScopes scopes;
    JudgmentSelection selected;
    tc_prepared_admission *proposal;   /* what a command publishes, see session_publish */
    bool stale;
} SessionAnswer;

static void session_free_answer(SessionAnswer *answer) {
    judgment_selection_free(&answer->selected);
    tc_call_report_free(&answer->report);
    tc_derivation_scopes_free(&answer->scopes);
    tc_prepared_admission_free(answer->proposal);
}

/* What a command has come to. One that is prepared has its verdict before it is published, too. */
static tr_verdict session_admission(SessionAnswer *answer, tc_admission_status status) {
    answer->stale = status == TC_ADMISSION_STALE;
    return status == TC_ADMISSION_PREPARED || status == TC_ADMISSION_PUBLISHED ? TR_ADMITTED :
           status == TC_ADMISSION_REFUSED ? TR_REFUSED :
           status == TC_ADMISSION_EXHAUSTED ? TR_BUDGET_EXHAUSTED : TR_NO_VERDICT;
}

/* The answers to a formed question, or what a command is going to publish. The exit status. */
static int session_search(TcJudgmentSession *session, JudgmentQuery query, const TcInterpretation *how,
                          uint64_t *remaining, SessionAnswer *answer, FILE *err) {
    TcJudgments *program = &session->view;
    TcTerms *terms = tc_program_terms(session->store);
    const TcJudgmentStore *host = session->host;
    JudgmentSites *sites = &session->sites;
    JudgmentEntry *entry = &session->entry;
    const JudgmentMode *mode = judgment_interface(program, query.mode);
    *answer = (SessionAnswer){0};
    tc_call_report *result = &answer->report;
    session->display.reads = &entry->displays;
    int status = session_ready(session, err);
    if (status) return status;
    if (mode->command) {
        uint64_t budget = how->budget;
        sites->question = 0;
        tr_firing_ext authority = {.has_budget = true, .budget = budget};
        tc_admission_options options = {
            .formation = judgment_formation_checks(sites),
            .authority = host ? &authority : NULL, .providers = tc_set_providers, .nproviders = tc_set_nproviders,
            .version = host && host->revision ? judgment_read_version : NULL, .version_data = (void *)host};
        TcInputViews views = judgment_views(sites, query.in_order);
        views.own_names = query.own_names;
        views.only_answers = query.only_answers && !judgment_checked_whole(program, terms, &query);
        tc_admission_status admitted = tc_prepare_admission_with_views(entry->frame, sites->rules, sites->count,
            query.mode, query.input, (size_t)budget, &options, views, &answer->proposal, result, &answer->scopes);
        if (host && host->revision && host->revision(host->ops.store) != entry->revision)
            admitted = TC_ADMISSION_STALE;
        result->verdict = session_admission(answer, admitted);
    } else {
        size_t work = (size_t)(program->proof_question ? *remaining : how->budget);
        tc_query_cursor *cursor = judgment_open_search(entry->frame, sites, query, work, NULL,
                                                      tc_set_providers, tc_set_nproviders, NULL);
        if (!cursor) return 1;
        tc_query_status progress;
        do {
            size_t spent;
            progress = tc_query_advance(cursor, SIZE_MAX, &spent);
            if (program->proof_question) *remaining = spent <= *remaining ? *remaining - spent : 0;
        } while (progress == TC_QUERY_PAUSED);
        bool finished = tc_query_take_report(cursor, result);
        tc_query_take_scopes(cursor, &answer->scopes);
        tc_query_close(cursor);
        if (!finished) return 1;
    }
    bool selected = judgment_select_answers(program, terms, &session->formation, how, query, entry->frame,
                                            remaining, result, &answer->scopes, sites, NULL, &answer->stale,
                                            &answer->selected);
    return selected && !terms->failed ? 0 : 1;
}

/* What a command has prepared goes into the store and stays there. An operation that ends with an error has published
 * nothing. So all that its answer needs is made before this is called, and only the verdict can still change: then the
 * answer is that nothing was published. False without memory, before anything is published. */
static bool session_publish(TcJudgmentSession *session, SessionAnswer *answer) {
    TcTerms *terms = tc_program_terms(session->store);
    const TcJudgmentStore *host = session->host;
    JudgmentEntry *entry = &session->entry;
    tc_admission_view view;
    tc_admission_status status = TC_ADMISSION_UNAVAILABLE;
    if (host) {
        status = tc_check_admission(entry->frame, answer->proposal);
        if (status == TC_ADMISSION_PREPARED)
            status = tc_admission_inspect(answer->proposal, &view) ?
                judgment_commit(&session->view, terms, host, entry, view) : TC_ADMISSION_UNAVAILABLE;
        if (status == TC_ADMISSION_PUBLISHED) session_reset_prefix(session);
    } else if (tc_admission_inspect(answer->proposal, &view)) {
        bool set = session->sites.set != NULL;
        if (set && !judgment_expect_made(entry, view.firing.nmakes)) return false;
        status = tc_publish_admission(entry->frame, answer->proposal, TR_ADMITTED, &answer->report.commit);
        if (status == TC_ADMISSION_PUBLISHED) {
            if (set) judgment_note_made(entry, terms, &answer->report.commit);
            if (view.firing.ntakes > 0) session_reset_prefix(session);
            else session->frame_dirty = true;
        }
    }
    tc_call_report *told = &answer->selected.view;
    told->verdict = session_admission(answer, status);
    if (told->verdict != TR_ADMITTED) told->nanswers = 0;
    return !terms->failed;
}

static bool session_publishes(const SessionAnswer *answer) {
    return answer->proposal && answer->selected.view.verdict == TR_ADMITTED;
}

/* Whether what is written so far has found no memory. */
static bool session_lost(FILE *out) { return (fflush(out) || ferror(out)) && tc_memory_short(); }

/* The answer to an operation that has changed the session is written. If it finds no memory now, the process ends, since
 * an error would say that nothing has changed. */
static void session_told(FILE *out) { if (session_lost(out)) tc_out_of_memory(); }

bool tc_session_show_selected(TcJudgmentSession *session, bool enabled) {
    if (!session || session->host) return false;
    session->show_selected = enabled;
    return true;
}

static bool session_print_answer(TcJudgmentSession *session, JudgmentQuery query, const SessionAnswer *answer,
                                 uint64_t used, FILE *out) {
    TcJudgments *program = &session->view;
    TcTerms *terms = tc_program_terms(session->store);
    if (session_publishes(answer))
        judgment_print_published(program, terms, &answer->report, &answer->scopes, query.input_names, out);
    return judgment_print_result(program, terms, query, &answer->selected, session->sites.rules, answer->stale, used,
                                 out);
}

static int session_query(TcJudgmentSession *session, JudgmentQuery query, FILE *out, FILE *err) {
    TcJudgments *program = &session->view;
    TcTerms *terms = tc_program_terms(session->store);
    const TcJudgmentStore *host = session->host;
    JudgmentSites *sites = &session->sites;
    const ProgramView *formation = &session->formation;
    uint64_t budget = session->how.budget;
    const JudgmentMode *mode = judgment_interface(program, query.mode);
    const char *name = mode ? mode->name : "form-term";
    bool publish = mode && mode->command;
    /* A printed derivation shares one numbering of fresh names. A
     * query's local renamings live only in its in-memory scope table. */
    bool receipt = session->show_selected && query.expected && mode && !publish;
    query.own_names = !receipt && judgment_own_names(program, terms, &query);
    if (host && host->revision && !publish) {
        TcJudgmentRead read;
        judgment_read_init(&read, program, session->store, &session->how, host, query);
        read.formation = *formation;
        /* A read batch can share validated imported terms and their
         * ordinal index. Requests, evidence and fuel are query-local. */
        if (session->retained.host && judgment_view_follow(&session->retained)) {
            read.borrow.view = session->retained;
            session->retained = (JudgmentReadView){0};
        } else judgment_view_release(&session->retained);
        bool done = judgment_read_start(&read, sites, session_region_overlay(session), &session->region_stats);
        if (done) {
            while (tc_judgment_read_advance(&read, SIZE_MAX, NULL) == TC_JUDGMENT_READ_PAUSED) {}
            done = tc_judgment_read_print(&read, out);
        }
        judgment_read_release(&read);
        if (host->stable_imports && read.status == TC_JUDGMENT_READ_FINISHED) {
            session->retained = read.borrow.view;
            session->retained.host = host;
        } else judgment_view_release(&read.borrow.view);
        return done ? 0 : 1;
    }
    uint64_t remaining = budget;
    tr_verdict formed = judgment_check_input_region(program, terms, session_region_overlay(session),
                                                    formation, query, &remaining, &session->region_stats);
    if (terms->failed) return 1;
    if (formed != TR_ADMITTED) {
        if (program->proof_question) judgment_proof_status(out, program, formed, false, false, budget - remaining);
        else judgment_write_refusal(out, publish, name, formed);
        return 0;
    }
    if (query.form_only) {
        judgment_write_formation(out, program, terms, query);
        return 0;
    }
    SessionAnswer answer;
    int status = session_search(session, query, &session->how, &remaining, &answer, err);
    /* Print the selected witness without asking search for all proofs. */
    if (receipt) query.derive = true;
    bool told = false;
    if (!status && session_publishes(&answer)) {
        char *text = NULL;
        size_t length = 0;
        FILE *reply = tc_text_open(&text, &length);
        bool written = reply && session_print_answer(session, query, &answer, budget - remaining, reply);
        if (reply && !tc_text_close(reply)) written = false;
        if (!written || tc_memory_short() || !session_publish(session, &answer)) status = 1;
        else if ((told = session_publishes(&answer))) {
            fwrite(text, 1, length, out);
            session_told(out);
        }
        free(text);
    }
    if (!status && !told && !session_print_answer(session, query, &answer, budget - remaining, out)) status = 1;
    session_free_answer(&answer);
    return status;
}

/* A question sees the declarations currently in its entry space. Hold
 * this view until selection (or replay) ends. No term in it may outlive
 * the session's next collection. */
static TcDecision session_rewrites(TcJudgmentSession *session, TcReflection *run, uint64_t *remaining) {
    TcTerms *terms = tc_program_terms(session->store);
    if (!terms->rewrite_label && !terms->rewrite_head) return TC_DECIDED_ADMITTED;
    if (!session_state(session))
        return terms->failed || tc_memory_short() ? TC_DECIDED_NO_MEMORY : TC_DECIDED_INTERRUPTED;
    tr_term atom;
    TcTerm *present = NULL;
    size_t count = 0, cap = 0;
    for (tr_occ at = 0; (at = tr_next_present(session->entry.frame, at, &atom));) {
        TcTerm value = tr_value_written(session->program->context, atom);
        if (!value || !tc_push_u32(tc_memory_bytes, &present, &count, &cap, value)) {
            free(present);
            return TC_DECIDED_NO_MEMORY;
        }
    }
    TcDecision status = tc_reflection_question(run, terms, &session->formation, present, count, &session->how, remaining);
    free(present);
    return status;
}

/* A worker may have replayed one or more commands that changed the
 * visible rewrites. Read the current declarations for each question,
 * including an individual question issued by the batch coordinator. */
static int session_answer_range(TcJudgmentSession *session, size_t first, size_t end,
                                FILE *out, FILE *err) {
    TcJudgments *program = session->program;
    TcTerms *terms = tc_program_terms(session->store);
    int status = 0;
    for (size_t i = first; !status && !terms->failed && i < end; ++i) {
        TcReflection run = {0};
        ProgramView base = session->formation;
        uint64_t budget = session->how.budget;
        TcDecision ready = session_rewrites(session, &run, &session->how.budget);
        /* A computed premise can read a stored declaration without
         * a tuple lookup. The private snapshot and the fixed program
         * therefore cannot share retained answers. */
        bool changed = session->formation.rules != base.rules;
        if (changed) ++session->sites.edition;
        if (ready == TC_DECIDED_NO_MEMORY) status = 1;
        else if (ready != TC_DECIDED_ADMITTED) {
            if (program->proof_question)
                judgment_proof_status(out, program, TR_BUDGET_EXHAUSTED, false, program->nreceipt != 0,
                                      budget - session->how.budget);
            else if (program->nreceipt) fputs("(judgment incomplete)\n", out);
            else {
                const JudgmentMode *mode = judgment_interface(program, program->queries[i].mode);
                judgment_write_refusal(out, mode && mode->command, mode ? mode->name : "form-term", TR_BUDGET_EXHAUSTED);
            }
        } else if (program->nreceipt) {
            if (session_state(session)) judgment_cite_first(&session->entry, program->receipt, program->nreceipt);
            else if (terms->failed || tc_memory_short()) status = 1;
            if (!status && !judgment_replay(&session->view, session->store, &session->formation, &session->sites, session->host,
                                         &session->entry, &session->how, session->definitions, out)) status = 1;
        } else status = session_query(session, program->queries[i], out, err);
        session->how.budget = budget;
        session->formation = base;
        if (changed) ++session->sites.edition;
        tc_reflection_free(&run);
    }
    if (terms->failed) return 1;
    return status ? status : ferror(out) ? 1 : 0;
}

static int session_answer(TcJudgmentSession *session, FILE *out, FILE *err) {
    session_look(session);
    TcJudgments *program = session->program;
    return session_answer_range(session, 0, program->nreceipt ? 1 : program->nqueries, out, err);
}

/* The exit status of the questions of a program, their answers written to
 * `out`. A failed table has no more. */
int tc_judgments_run_on(TcJudgments *program, TcProgram *store, const TcInterpretation *how,
                        const TcJudgmentStore *host, FILE *out, FILE *err) {
    int status;
    TcJudgmentSession *session = session_open(program, store, how, host, out, err, &status);
    if (session) {
        status = session_answer(session, out, err);
        if (getenv("CETTA_TCALC_POOL_STATS")) {
            const TcTerms *terms = tc_program_terms(store);
            if (session->region_stats.calls)
                fprintf(stderr, "(TransformPool live=%zu bytes=%zu collections=%" PRIu64
                        " region_calls=%zu region_resets=%zu region_nodes_dropped=%" PRIu64
                        " region_peak_nodes=%" PRIu64 " region_fallbacks=%zu)\n",
                        tc_terms_live(terms), tc_terms_size(terms), tc_terms_collections(terms),
                        session->region_stats.calls, session->region_stats.resets,
                        session->region_stats.nodes_dropped, session->region_stats.peak_nodes,
                        session->region_stats.fallbacks);
            else
                fprintf(stderr, "(TransformPool live=%zu bytes=%zu collections=%" PRIu64 ")\n",
                        tc_terms_live(terms), tc_terms_size(terms), tc_terms_collections(terms));
        }
    }
    tc_judgment_session_close(session);
    if (tc_program_terms(store)->failed) status = 1;
    else if (ferror(out)) return status;
    if (status == 1) fputs("error: out of memory\n", err);
    return status;
}

int tc_judgments_run(TcJudgments *program, TcProgram *store, const TcInterpretation *how, FILE *out, FILE *err) {
    return tc_judgments_run_on(program, store, how, NULL, out, err);
}

TcJudgmentSession *tc_judgments_open_queries(TcJudgments *program, TcProgram *store, const TcInterpretation *how,
                                             FILE *out, FILE *err, int *status) {
    return session_open(program, store, how, NULL, out, err, status);
}

size_t tc_judgments_query_count(const TcJudgments *program) {
    return program && !program->nreceipt ? program->nqueries : 0;
}

bool tc_judgments_query_is_command(const TcJudgments *program, size_t index) {
    if (!program || index >= program->nqueries) return true;
    const JudgmentMode *mode = judgment_interface(program, program->queries[index].mode);
    return mode && mode->command;
}

int tc_judgment_session_run_query(TcJudgmentSession *session, size_t index, FILE *out, FILE *err) {
    if (!session || index >= tc_judgments_query_count(session->program)) return 2;
    return session_answer_range(session, index, index + 1, out, err);
}

int tc_judgments_plans(TcJudgments *program, TcProgram *store, const TcInterpretation *how, FILE *out, FILE *err) {
    int status;
    TcJudgmentSession *session = session_open(program, store, how, NULL, out, err, &status);
    if (!session) return status;
    static const char *const sorts[] = {"checked", "kept"};
    if (session->view.check_formation) {
        for (size_t i = 0; i < program->nrules; ++i) {
            bool kept = program->rule_info[i].sorts != SORTS_CHECKED && judgment_text_keeps_sorts(&session->sites, i);
            fprintf(out, "(inference %s (sorts %s))\n", program->rule_info[i].label, sorts[kept]);
        }
        tc_contexts *contexts = tc_contexts_new(program->context);
        for (size_t i = 0; i < program->nqueries; ++i) {
            const JudgmentQuery *query = &program->queries[i];
            const JudgmentMode *mode = judgment_interface(program, query->mode);
            bool kept = program->first_order && tc_context_of(contexts, NULL, query->context, query->ncontext)->sorts_of_terms;
            fprintf(out, "(query %s (sorts %s))\n", mode ? mode->name : "form-term", sorts[kept]);
        }
        tc_contexts_free(contexts);
    }
    tc_judgment_session_close(session);
    return tc_program_terms(store)->failed || tc_memory_short() || ferror(out) ? 1 : 0;
}

/* ---- Terms that are not needed any more ------------------------------------ */

/* The table of terms keeps all that is made in it, and most of that is needed by one operation only. Between two operations
 * nobody holds a term but the session. So it drops then what it does not reach. A term that stays has the number that it
 * had, and the numbers of the others are given to new terms.
 *
 * What finds something by the number of a term may not find what was said of another one: `sorts` names terms that stay,
 * `shown` has the values of entries that are there, and what `line_places` and `entry.first` say is compared with the term.
 * The solver, the notes of formation and the index of the inferences hear of it themselves. */

static bool session_keeps(TcTerm term, void *kept) { return !term || tc_retain_term(kept, term); }

static bool session_keeps_judgment(tr_term input, tr_term output, TcRetainer *kept) {
    return session_keeps(input, kept) && session_keeps(output, kept);
}

/* A line and its inference, whose goals ask for its hypotheses. It has no outer names: only a hypothesis of a derivation
 * has them, and it has gone with the derivation. */
static bool session_keeps_line(const JudgmentLemma *line, const tc_call_rule *rule, TcRetainer *kept) {
    bool ok = session_keeps(line->label, kept) && session_keeps(line->telescope, kept) &&
              session_keeps_judgment(line->conclusion.input, line->conclusion.output, kept) &&
              (!rule || session_keeps_judgment(rule->input, rule->output, kept));
    for (size_t i = 0; ok && i < line->ncontext; ++i)
        ok = session_keeps_judgment(line->context[i].input, line->context[i].output, kept);
    for (size_t i = 0; ok && rule && i < rule->ngoals; ++i) {
        const tc_call_goal *goal = &rule->goals[i];
        ok = session_keeps_judgment(goal->as.call.input, goal->as.call.output, kept);
        for (size_t k = 0; ok && k < goal->as.call.nscope; ++k)
            ok = session_keeps_judgment(goal->as.call.scope[k].with.input, goal->as.call.scope[k].with.output, kept);
    }
    return ok;
}

static bool session_keeps_table(const SessionTable *table, bool include_name, uint32_t from, TcRetainer *kept) {
    TcRootColumn written = {0}, value = {0}, sort = {0};
    bool ok = !include_name || session_keeps(table->name, kept);
    for (uint32_t i = from; ok && i < table->entries.count; ++i) {
        EntryTerm entry = table->entries.cells[i].term;
        ok = tc_retain_next(kept, &written, entry.written) &&
             tc_retain_next(kept, &value, entry.value) && tc_retain_next(kept, &sort, entry.sort);
    }
    return ok;
}

/* What was not there when the session was opened, or since the active monotone
 * root prefix was committed. Asked only between operations when no search is open. */
static bool session_keeps_terms(TcRetainer *kept, const void *data) {
    const TcJudgmentSession *session = data;
    const JudgmentEntry *entry = &session->entry;
    ProgramView program = tc_program_view(session->store);
    bool full = session->prefix == NULL;
    bool ok = true;
    if (entry->frame && (full || session->frame_dirty || entry->frame != session->retained_frame))
        ok = tr_state_visit_terms(entry->frame, session_keeps, kept);
    if (ok && (full || entry->displays.used != session->retained_displays)) {
        for (size_t i = 0; ok && i < entry->displays.capacity; ++i)
            ok = session_keeps(entry->displays.slots[i].value, kept);
    }
    size_t c0 = full ? 0 : session->retained_constructors;
    for (size_t i = c0; ok && i < program.constructors; ++i)
        ok = session_keeps(program.constructor[i].head, kept) && session_keeps(program.constructor[i].type, kept);
    if (ok && (full || session->sorts.used != session->retained_sorts)) {
        for (size_t i = 0; ok && i < session->sorts.capacity; ++i)
            ok = !session->sorts.slots[i].value || session_keeps((TcTerm)session->sorts.slots[i].key, kept);
    }
    for (size_t i = 0; ok && i < session->ntables; ++i) {
        const SessionTable *table = &session->tables[i];
        bool include_name = full || i >= session->retained_tables;
        uint32_t from = full ? 0 : table->retained;
        if (include_name || from < table->entries.count)
            ok = session_keeps_table(table, include_name, from, kept);
    }
    size_t l0 = full ? 0 : session->retained_lines;
    for (size_t i = l0; ok && i < session->nlines; ++i)
        ok = session_keeps_line(&session->lines[i], session->executor ? NULL : &session->rules[session->first_line + i], kept);
    return ok;
}

/* When there is twice as much as now the next time has come. So a term is looked at a few times, however many come. */
static void session_make_room(TcJudgmentSession *session) {
    size_t size = tc_terms_size(tc_program_terms(session->store));
    session->room = !session->least ? 0 : size > session->least / 2 ? 2 * size : session->least;
}

static bool session_prefix_stale(const TcJudgmentSession *session, const TcTerms *terms, ProgramView program) {
    if (!session->prefix) return false;
    if (session->host || session->prefix_collection != tc_terms_collections(terms)) return true;
    if (session->retained_frame && session->entry.frame != session->retained_frame) return true;
    if (session->entry.displays.used < session->retained_displays) return true;
    if (program.constructors < session->retained_constructors) return true;
    if (session->sorts.used < session->retained_sorts) return true;
    if (session->ntables < session->retained_tables || session->nlines < session->retained_lines) return true;
    for (size_t i = 0; i < session->ntables; ++i)
        if (session->tables[i].entries.count < session->tables[i].retained) return true;
    return false;
}

static __attribute__((noinline)) void session_collect_terms(TcJudgmentSession *session, TcTerms *terms) {
    ProgramView program = tc_program_view(session->store);
    if (session_prefix_stale(session, terms, program)) session_reset_prefix(session);
    if (tc_terms_collect_append(terms, session->permanent, session_keeps_terms, session, &session->prefix)) {
        session->prefix_collection = tc_terms_collections(terms);
        session->retained_frame = session->entry.frame;
        session->frame_dirty = false;
        session->retained_displays = session->entry.displays.used;
        session->retained_constructors = program.constructors;
        session->retained_sorts = session->sorts.used;
        session->retained_tables = session->ntables;
        session->retained_lines = session->nlines;
        for (size_t i = 0; i < session->ntables; ++i)
            session->tables[i].retained = session->tables[i].entries.count;
    }
    session_make_room(session);   /* also where there was no memory for it, and nothing has changed */
}

static void session_drop_terms(TcJudgmentSession *session) {
    TcTerms *terms = tc_program_terms(session->store);
    session->inside = (TcTermRoom){.bytes = session->least > SIZE_MAX / 4 ? SIZE_MAX : 4 * session->least,
                                   .credit = session->how.budget < SIZE_MAX ? (size_t)session->how.budget : SIZE_MAX};
    if (session->permanent && tc_terms_size(terms) >= session->room) {
        session_collect_terms(session, terms);
    }
    tc_formation_repeats(terms);
}

void tc_session_drops_terms(TcJudgmentSession *session, size_t least) {
    session->permanent = tc_terms_extent(tc_program_terms(session->store));
    session->least = least;
    session->sites.room = &session->inside;
    session_make_room(session);
}

/* ---- What a text adds ------------------------------------------------------ */

static void session_reader(TcJudgmentSession *session, Reader *r, TcSyntaxError *error) {
    const TcJudgments *program = session->program;
    ProgramView signature = tc_program_view(session->store);
    tc_memory_reserve();   /* an earlier operation can have used it up */
    memset(error, 0, sizeof(*error));
    *r = (Reader){.error = error, .terms = tc_program_terms(session->store), .doubles = program->doubles,
                  .collections = program->collections, .binder = session->binder.text ? &session->binder : NULL,
                  .outside = &session->outside, .work = session->how.budget};
    r->value_laws.collection = signature.collection;
    r->value_laws.collections = signature.collections;
    session_look(session);
    session->view.check_formation = true;
    session_drop_terms(session);
}

/* The only form of this text. */
static bool session_form(Reader *r, TcText text, uint32_t *form) {
    r->text = text.bytes;
    r->length = text.length;
    r->at = 0;
    r->line = r->column = 1;
    if (!read_form(r, form, false)) return false;
    skip_space(r);
    return peek(r) == -1 || fail(r, r->line, r->column, "expected one form");
}

/* Later commands put a collection in canonical form when it is instantiated. */
static bool session_read(TcJudgmentSession *session, Reader *r, bool ok) {
    TcJudgments *program = session->program;
    program->collections = r->collections;
    program->open_collections |= r->open_collections;
    if (r->terms->failed) {
        r->error->message[0] = 0;
        ok = no_memory(r);
    }
    free(r->form); free(r->item); free(r->bytes); term_reading_free(&r->reading);
    return ok;
}

/* All entries or none. */
static bool session_terms(TcJudgmentSession *session, Reader *r, const Form *name, const Form *first,
                          const Form *entries, uint32_t from, uint64_t *next) {
    if (first->kind != F_INTEGER || first->value < 0)
        return fail(r, first->line, first->column, "expected the number of the first entry");
    SessionTable *table = session_open_table(session, r, name, (uint64_t)first->value);
    if (!table) return false;
    ReceiptTable *known = &table->entries;
    uint32_t before = known->count;
    bool ok = (uint64_t)first->value == known->first + before ||
              fail(r, first->line, first->column, "the next entry of this table has another number");
    ok = ok && session_reserve(r, table, entries->count - from);
    for (uint32_t i = from; ok && i < entries->count; ++i) {
        const Form *entry = item_of(r, entries, i);
        ReceiptCell cell;
        ok = receipt_cell(r, session->program->context, known, entry, &cell) ||
             fail(r, entry->line, entry->column, "expected a term made of earlier entries");
        if (ok) known->cells[known->count++] = cell;
    }
    if (!ok) known->count = before;
    table->held += known->count - before;
    *next = known->first + known->count;
    session_keep_table(session, ok);
    return ok;
}

static bool session_label_free(const TcJudgmentSession *session, Reader *r, const Form *form, TcTerm label) {
    return label && (!session_labeled(session, label) ||
                     fail(r, form->line, form->column, "this label is that of an earlier line"));
}

static TcTerm session_new_label(const TcJudgmentSession *session, Reader *r, const Form *form) {
    TcTerm label = receipt_label(r, form);
    return session_label_free(session, r, form, label) ? label : 0;
}

/* The judgment or the command of this form with its inputs alone. */
static bool session_inputs(TcJudgmentSession *session, Reader *r, const Form *form, bool open,
                           JudgmentConclusion *claim, JudgmentQuery *question) {
    JudgmentReader reader = {.reader = r, .terms = r->terms, .program = &session->view,
                             .variables.judgment = true, .variables.receipt_names = open};
    claim->input = judgment_arguments(&reader, form, 1, form->count - 1);
    bool ok = claim->input && (question && reader.variables.count ?
        judgment_unknowns(r, &session->view, form, &reader.variables, question) :
        judgment_expect_closed(r, form, session->program->context, &reader.variables, claim, open));
    scope_free(&reader.variables);
    return ok || fail(r, form->line, form->column, "the inputs of a question are closed terms");
}

static bool session_formed(Reader *r, const Form *form, tr_verdict formed) {
    return formed == TR_ADMITTED ||
        fail(r, form->line, form->column, formed == TR_REFUSED ? "the judgment is not formed" :
             formed == TR_BUDGET_EXHAUSTED ? "the budget is too small to see that the judgment is formed" :
             "it is not decided that the judgment is formed");
}

/* A statement in a context, whose names it can use. A question can leave the
 * outputs of its judgment open. */
static bool session_statement(TcJudgmentSession *session, Reader *r, const Form *context, const Form *form, JudgmentQuery *question,
                              JudgmentLemma *line) {
    TcJudgments *program = &session->view;
    const tr_ctx *ctx = program->context;
    if (context && (!receipt_context(r, r->terms, program, context, &line->context, &line->ncontext) ||
                    !judgment_open_context(ctx, line->context, line->ncontext, 0)))
        return fail(r, context->line, context->column, "expected (context (binding @N SORT) ... (given JUDGMENT) ...)");
    for (size_t i = 0; question && i < line->ncontext; ++i)
        if (line->context[i].judgment == JUDGMENT_SEQUENT)
            return fail(r, context->line, context->column, "a question has no hypothesis that is a sequent: no search uses one");
    JudgmentConclusion *claim = &line->conclusion;
    claim->mode = question ? judgment_call_mode(r, program, form) : UINT32_MAX;
    const JudgmentMode *mode = claim->mode < program->nmodes ? &program->modes[claim->mode] : NULL;
    if (mode && !mode->provider && !mode->command && mode->outputs && form->count - 1 == mode->inputs) {
        if (!session_inputs(session, r, form, context != NULL, claim, question)) return false;
    } else if (mode && question && !judgment_call_signature(mode, form->count - 1)) {
        return fail(r, form->line, form->column, mode->provider || mode->command ? "expected a declared judgment" :
                    "a question has the inputs of its judgment, or all its arguments");
    } else if (!judgment_full(r, r->terms, program, form, context != NULL, claim, NULL, question)) return false;
    if (claim->mode >= program->nmodes && !question) return fail(r, form->line, form->column, "expected a declared judgment");
    JudgmentContext names = {ctx, line->context, line->ncontext};
    if (!tr_term_visit_names(ctx, claim->input, 0, judgment_declared_name, &names) ||
        (claim->output && !tr_term_visit_names(ctx, claim->output, 0, judgment_declared_name, &names)))
        return fail(r, form->line, form->column, "the judgment has a name that no binding declares");
    session->formation.question_input = judgment_free_context(program, r->terms, claim->input, claim->output,
                                                              line->context, line->ncontext);
    session->formation.question_output = 0;
    session->formation.reading_witness = true;
    if (!session->formation.question_input) return no_memory(r);
    tc_assumption statement = {.judgment = claim->mode, .input = claim->input, .output = claim->output};
    uint64_t budget = session->how.budget;
    tr_verdict formed;
    bool hypotheses = false;
    bool open = question && question->unknowns;
    if (!open && program->check_formation && !line->ncontext && claim->mode < program->nmodes) {
        formed = judgment_check_input_region(program, r->terms, session_region_overlay(session),
                                             &session->formation, (JudgmentQuery){
                                                 .mode = claim->mode, .input = claim->input, .expected = claim->output
                                             }, &budget, &session->region_stats);
    } else {
        JudgmentSites asked = {.program = program, .formation = {r->terms, &session->formation, NULL}};
        formed = judgment_sequent_formed(&asked, line->context, line->ncontext, open ? NULL : &statement, &budget);
        hypotheses = formed == TR_REFUSED && context &&
                     judgment_sequent_formed(&asked, line->context, line->ncontext, NULL, &budget) == TR_REFUSED;
        judgment_asking_free(&asked.asking);
    }
    if (hypotheses) return fail(r, context->line, context->column, "the context is not formed");
    return session_formed(r, form, formed);
}

/* (sequent CONTEXT JUDGMENT), unless the program declares a judgment of this
 * name. */
static bool session_open_statement(const TcJudgmentSession *session, const Reader *r, const Form *form) {
    return form->count == 3 && form_head(r, form, "sequent") && judgment_call_mode(r, session->program, form) == UINT32_MAX;
}

static bool session_given(TcJudgmentSession *session, Reader *r, const Form *label, const Form *says) {
    TcTerm word = session_new_label(session, r, label);
    if (!word) return false;
    JudgmentLemma line = {0};
    bool open = session_open_statement(session, r, says);
    if (session_statement(session, r, open ? item_of(r, says, 1) : NULL, open ? item_of(r, says, 2) : says, NULL, &line))
        return session_add_line(session, r, word, &line);
    free((void *)line.context);
    return false;
}

/* ---- New constructors ------------------------------------------------------ */

/* A word or a text that nothing in the program and in the calculus is made
 * with. */
static bool session_new_constructor(const TcJudgmentSession *session, Reader *r, const Form *form, TcTerm head) {
    const TcTerms *terms = r->terms;
    const ProgramView *program = &session->formation;
    TcKind kind = tc_kind(terms, head);
    if (kind != TC_SYMBOL && kind != TC_STRING)
        return fail(r, form->line, form->column, "a new constructor is a word or a text");
    if (tc_constructor(program, head))
        return fail(r, form->line, form->column, "this constructor has a declaration");
    static const char *const own[] = {"Arrow", "Pi", "Multi", "HashBag", "HashSet", "Vec", "Free", "result", "sorts",
                                      "arguments", "bag", "set", "vec", "of"};
    bool taken = tc_collection_law(program->collection, program->collections, head) ||
                 (kind == TC_SYMBOL && (*word_text(r, form) == '@' || (session->binder.text && is_word(r, form, session->binder.text))));
    for (uint32_t i = tc_last_port(program, head); i && !taken; i = program->port_link[i - 1]) taken = program->port[i - 1].head == head;
    for (size_t i = 0; i < sizeof own / sizeof *own; ++i) taken |= is_word(r, form, own[i]);
    return !taken || fail(r, form->line, form->column, "this word has another meaning");
}

/* Notes what this declaration uses as sorts, if the ones before are noted. */
static void session_note_type(TcJudgmentSession *session, TcTerm type, TcTypeForm form, uint64_t *remaining,
                              TcDecision *status) {
    if (type && *status == TC_DECIDED_ADMITTED)
        *status = tc_note_sorts(tc_program_terms(session->store), &session->formation, &session->sorts, type, form, remaining);
}

/* What the declarations of the program use as sorts. Nothing that a session
 * adds is needed here: its sorts are formed at a universe of the program. */
static TcDecision session_note_sorts(TcJudgmentSession *session, uint64_t *remaining) {
    const TcTerms *terms = tc_program_terms(session->store);
    const ProgramView *program = &session->formation;
    const TcJudgments *judgments = session->program;
    TcDecision status = TC_DECIDED_ADMITTED;
    for (size_t i = 0; i < program->constructors; ++i)
        session_note_type(session, program->constructor[i].type,
                          program->constructor[i].dependent ? TC_TYPE_CONSTRUCTOR : TC_TYPE_SORT, remaining, &status);
    for (size_t i = 0; i < program->ports; ++i) {
        session_note_type(session, program->port[i].sort, TC_TYPE_SORT, remaining, &status);
        session_note_type(session, program->port[i].binder_sort, TC_TYPE_SORT, remaining, &status);
    }
    uint32_t literals = program->object_signature ? tc_length(terms, program->object_signature) : 0;
    for (uint32_t i = 1; i < literals; ++i)
        session_note_type(session, tc_item(terms, tc_item(terms, program->object_signature, i), 1), TC_TYPE_SORT, remaining, &status);
    for (size_t i = 0; i < judgments->nmodes; ++i) {
        const JudgmentMode *mode = &judgments->modes[i];
        for (uint32_t k = 1; mode->sorts && k < tc_length(terms, mode->sorts); ++k)
            session_note_type(session, tc_item(terms, mode->sorts, k), TC_TYPE_SORT, remaining, &status);
        session_note_type(session, mode->telescope, TC_TYPE_JUDGMENT, remaining, &status);
    }
    for (size_t i = 0; i < judgments->nrules; ++i)
        session_note_type(session, judgments->rule_info[i].telescope, TC_TYPE_JUDGMENT, remaining, &status);
    return status;
}

/* The program has to say of each sort of a new constructor that it is one. */
static bool session_sorts_formed(TcJudgmentSession *session, Reader *r, const Form *form, const TcConstructor *constructor) {
    TcTerm wrong;
    uint64_t work = session->how.budget;
    if (!session->sorts.used) {
        TcDecision noted = session_note_sorts(session, &work);
        if (noted != TC_DECIDED_ADMITTED) {
            free(session->sorts.slots);
            session->sorts = (TcTermMemo){0};
            return noted == TC_DECIDED_NO_MEMORY ? no_memory(r) :
                   fail(r, form->line, form->column, "the budget is too small to see what the sorts of this program are");
        }
        work = session->how.budget;
    }
    TcDecision status = tc_sorts_formed(r->terms, &session->formation, &session->sorts, constructor, &wrong, &work);
    if (status == TC_DECIDED_ADMITTED) return true;
    if (status == TC_DECIDED_NO_MEMORY) return no_memory(r);
    bool function = tc_form_head(r->terms, wrong, "Arrow") || tc_form_head(r->terms, wrong, "Pi");
    return receipt_fail_sort(r, form, wrong, status == TC_DECIDED_DECLINED ?
        function ? " is a sort of functions, and the program does not declare Arrow" : " is no sort of this program" :
        work ? " is not known to be a sort" : ": the budget is too small to see that this is a sort");
}

/* A constructor has its sort wherever it stands. A name has a sort only where a context binds it, and what stands under
 * this name elsewhere is another thing. */
static bool session_sort_closed(TcJudgmentSession *session, Reader *r, const Form *form, TcTerm type) {
    tr_term sort = tr_term_of(session->program->context, type);
    if (!sort) return no_memory(r);
    return !tr_term_names(session->program->context, sort) ||
        fail(r, form->line, form->column, "the sort of a constructor has no names but those that it binds");
}

/* What an application of the program is made with: the operation of (c X ...),
 * or the text of ("c" X ...). Zero for another tuple. */
static TcTerm session_operation(const TcJudgmentSession *session, tr_term application) {
    tr_ctx *context = session->program->context;
    const char *name = tr_symbol_name(context, tr_term_symbol(context, application));
    if (strcmp(name, TR_TUPLE)) return tc_symbol(tc_program_terms(session->store), name, strlen(name));
    tr_term first = tr_term_arity(context, application) ? tr_term_arg(context, application, 0) : TR_NONE;
    return first && tr_term_kind(context, first) == TR_STRING ? tr_value_written(context, first) : 0;
}

/* Whether the constructor stands in this term at all values of its unknowns.
 * The arguments of an unknown function can vanish. */
static bool session_has_constructor(const TcJudgmentSession *session, tr_term term, TcTerm head) {
    TcTerms *terms = tc_program_terms(session->store);
    const tr_ctx *context = session->program->context;
    TcTermMemo seen = {0};
    TcTerm *stack = NULL;
    size_t size = 0, capacity = 0;
    bool found = false, ok = tc_push_u32(tc_memory_bytes, &stack, &size, &capacity, term);
    while (ok && size && !found) {
        tr_term at = stack[--size];
        tr_kind kind = tr_term_kind(context, at);
        if ((kind != TR_APP && kind != TR_LAM) || tc_memo_get(&seen, at)) continue;
        ok = tc_memo_put(&seen, at, 1);
        if (kind == TR_APP) {
            found = session_operation(session, at) == head;
            tr_term function = at;
            while (tr_term_kind(context, function) == TR_APP && tr_term_arity(context, function) &&
                   !strcmp(tr_symbol_name(context, tr_term_symbol(context, function)), "@apply"))
                function = tr_term_arg(context, function, 0);
            if (tr_term_kind(context, function) == TR_LOCAL ||
                (session->executor && tr_term_kind(context, function) == TR_NAME)) continue;
        }
        for (uint32_t i = tr_term_arity(context, at); ok && i--;)
            ok = tc_push_u32(tc_memory_bytes, &stack, &size, &capacity, tr_term_arg(context, at, i));
    }
    free(stack);
    free(seen.slots);
    terms->failed |= !ok;
    return found;
}

/* A statement about the new constructor. No question of before can have asked
 * for what it says. */
static bool session_say(TcJudgmentSession *session, Reader *r, TcTerm head, uint32_t number, const Form *form) {
    TcTerm parts[] = {tc_symbol(r->terms, "said", 4), head, tc_integer(r->terms, number)};
    TcTerm label = tc_expression(r->terms, parts, 3);
    if (!label) return no_memory(r);
    if (!session_label_free(session, r, form, label)) return false;
    bool open = session_open_statement(session, r, form);
    JudgmentLemma line = {0};
    if (!session_statement(session, r, open ? item_of(r, form, 1) : NULL, open ? item_of(r, form, 2) : form, NULL, &line)) {
        free((void *)line.context);
        return false;
    }
    return session_add_line(session, r, label, &line) &&
           (session_has_constructor(session, session->executor ? line.conclusion.input :
                                    session->rules[session->sites.count - 1].input, head) ||
            fail(r, form->line, form->column, "the inputs of this judgment do not have the constructor at all values of its names"));
}

/* All of it or nothing. */
static bool session_extend(TcJudgmentSession *session, Reader *r, const Form *form, const Form *statements) {
    if (form->kind != F_LIST || (!form_head(r, form, "telescope") && !form_head(r, form, "result-sort")))
        return fail(r, form->line, form->column, "expected (telescope HEAD TYPE) or (result-sort HEAD SORT)");
    if (statements->kind != F_LIST)
        return fail(r, statements->line, statements->column, "expected a list of statements");
    TcConstructor constructor;
    if (!constructor_of(r, r->terms, form, &constructor) ||
        !session_new_constructor(session, r, item_of(r, form, 1), constructor.head) ||
        !session_sort_closed(session, r, item_of(r, form, 2), constructor.type) ||
        !session_sorts_formed(session, r, item_of(r, form, 2), &constructor)) return false;
    if (tc_program_extend(session->store, constructor) != TC_DECIDED_ADMITTED) return no_memory(r);
    bool first_order = session->program->first_order;
    session->program->first_order = first_order && tc_first_order_operation(r->terms, &constructor);
    session_look(session);
    session->view.check_formation = true;
    size_t lines = session->nlines;
    bool ok = true;
    for (uint32_t i = 0; ok && i < statements->count; ++i)
        ok = session_say(session, r, constructor.head, i + 1, item_of(r, statements, i));
    if (ok && !r->terms->failed) {
        ++session->sites.edition;   /* no question has been asked since the constructor came */
        return true;
    }
    session_drop_lines(session, lines);
    tc_program_withdraw(session->store);
    session->program->first_order = first_order;
    session_look(session);
    return ok ? no_memory(r) : false;
}

typedef struct {
    tc_call_evidence *nodes;
    const tc_context **contexts;
    size_t count;
    size_t lines;   /* those behind them stand for sequents that it assumes */
} SessionDerivation;

static bool session_derivation(TcJudgmentSession *session, Reader *r, const Form *form, SessionDerivation *derivation) {
    TcJudgments *program = &session->view;
    derivation->lines = session->nlines;
    program->contexts = tc_contexts_new(program->context);
    bool ok = receipt_derivation(r, r->terms, program, form, &derivation->nodes, &derivation->contexts, &derivation->count);
    program->open_collections |= r->open_collections;
    return ok;
}

/* The derivation is checked. What it assumes says nothing any more. */
static void session_drop_hypotheses(TcJudgmentSession *session, const SessionDerivation *derivation) {
    if (!session->hypotheses.slots) return;
    session_drop_lines(session, derivation->lines);
    free(session->hypotheses.slots);
    session->hypotheses = (TcTermMemo){0};
}

static void session_free_derivation(TcJudgmentSession *session, SessionDerivation *derivation) {
    session_drop_hypotheses(session, derivation);
    judgment_free_derivation(derivation->nodes, derivation->contexts, derivation->count);
    tc_contexts_free(session->view.contexts);
    session->view.contexts = session->declared;
}

/* A limit that no larger budget changes is no verdict but an error, so nobody asks again. */
static bool session_reaches(TcJudgmentSession *session, Reader *r, const Form *form, bool incomplete) {
    if (r->terms->failed) return no_memory(r);
    tr_reason limit = !incomplete ? TR_BUDGET : tc_memory_short() ? TR_MEMORY : tr_ctx_limit(session->program->context);
    return limit == TR_NESTING ? fail(r, form->line, form->column, "a term nests deeper than the stack that can be had") :
           limit == TR_SIZE ? fail(r, form->line, form->column, "one step goes through more terms than it may") :
           limit == TR_NUMBER ? fail(r, form->line, form->column, "a number has more digits than one can have here") :
           limit == TR_MEMORY ? fail(r, form->line, form->column, "memory ran out in this search") : true;
}

static TcVerdict session_verdict(tr_verdict status) {
    return status == TR_ADMITTED ? TC_CHECKED : status == TR_REFUSED ? TC_INVALID :
           status == TR_BUDGET_EXHAUSTED ? TC_INCOMPLETE : TC_UNDECIDED;
}

/* Whether the last sequent is derived, from the atoms of the store, or at all
 * values of its names, which no store can tell. */
static TcVerdict typed_derivation(TcJudgmentSession *session, SessionDerivation *proof);

static TcVerdict session_check(TcJudgmentSession *session, SessionDerivation *derivation, bool every_instance,
                               tc_call_evidence *checked) {
    if (session->executor) return typed_derivation(session, derivation);
    TcJudgments *program = &session->view;
    TcTerms *terms = tc_program_terms(session->store);
    size_t nrules = session->sites.count;
    const tc_call_evidence *root = &derivation->nodes[derivation->count - 1];
    const tc_context *scope = derivation->contexts[derivation->count - 1];
    JudgmentContext names = {program->context, scope->entries, scope->count};
    if (!judgment_open_context(program->context, scope->entries, scope->count, 0) ||
        !tr_term_visit_names(program->context, root->input, 0, judgment_declared_name, &names) ||
        !tr_term_visit_names(program->context, root->output, 0, judgment_declared_name, &names)) return TC_INVALID;
    if (every_instance) {
        tr_verdict structural = judgment_structural_body(program, terms, &session->formation, session->rules, nrules,
                                                         derivation->nodes, derivation->count, true, false);
        if (structural != TR_ADMITTED) return structural == TR_NO_VERDICT ? TC_NEEDS_OBLIGATIONS : TC_INVALID;
    } else if (!session_state(session)) return TC_UNDECIDED;
    session->formation.question_input = judgment_free_context(program, terms, root->input, root->output,
                                                              scope->entries, scope->count);
    session->formation.question_output = 0;
    session->formation.reading_witness = true;
    if (!session->formation.question_input) return TC_UNDECIDED;
    program->every_instance = every_instance;
    uint64_t budget = session->how.budget;
    if (!every_instance) judgment_cite_first(&session->entry, derivation->nodes, derivation->count);
    JudgmentReading report = {.checked = checked};
    return session_verdict(judgment_replay_typed(program, terms, &session->formation, &session->how, 0,
        every_instance ? session->nothing : session->entry.frame, &session->sites, derivation->nodes,
        program->contexts, derivation->contexts, NULL, derivation->count, scope->entries, scope->count, &budget,
        checked ? &report : NULL));
}

/* The last sequent of a derivation becomes a line. */
static bool session_lemma(TcJudgmentSession *session, Reader *r, const Form *label, const Form *form, TcVerdict *verdict) {
    TcTerm word = session_new_label(session, r, label);
    if (!word) return false;
    SessionDerivation derivation = {0};
    bool ok = session_derivation(session, r, form, &derivation);
    const tc_call_evidence *root = ok ? &derivation.nodes[derivation.count - 1] : NULL;
    if (ok && root->judgment >= session->view.nmodes)
        ok = fail(r, form->line, form->column, "a lemma ends with a declared judgment");
    if (ok) *verdict = session_check(session, &derivation, true, NULL);
    ok = ok && session_reaches(session, r, form, *verdict == TC_INCOMPLETE);
    if (ok && *verdict == TC_CHECKED) {
        const tc_context *scope = derivation.contexts[derivation.count - 1];
        tc_assumption *context = scope->count ? malloc(scope->count * sizeof(*context)) : NULL;
        if (scope->count && !context) ok = no_memory(r);
        else {
            if (context) memcpy(context, scope->entries, scope->count * sizeof(*context));
            JudgmentLemma line = {.context = context, .ncontext = scope->count, .only_cited = true, .conclusion = {
                root->judgment, receipt_claim_value(r, &session->view, form, root->input),
                receipt_claim_value(r, &session->view, form, root->output)}};
            ok = line.conclusion.input && line.conclusion.output &&
                 (session->executor || judgment_uses_deeper(&session->view, session->rules, derivation.nodes, derivation.count,
                                       context, scope->count, &line.deeper) || no_memory(r));
            session_drop_hypotheses(session, &derivation);
            if (ok) ok = session_add_line(session, r, word, &line);
            else free(context);
        }
    }
    session_free_derivation(session, &derivation);
    return ok;
}

/* Whether a derivation ends with exactly this judgment, without names and
 * hypotheses. */
static bool session_checked_report(TcJudgmentSession *session, Reader *r, const JudgmentConclusion *claim,
                                   const Form *form, TcVerdict *verdict, FILE *out) {
    SessionDerivation derivation = {0};
    bool ok = session_derivation(session, r, form, &derivation);
    if (ok) {
        const tc_call_evidence *root = &derivation.nodes[derivation.count - 1];
        uint64_t budget = session->how.budget;
        tr_verdict same = root->judgment == claim->mode && !derivation.contexts[derivation.count - 1]->count ?
                          judgment_agree(&session->view, root->output, claim->output, &budget) : TR_REFUSED;
        if (same == TR_ADMITTED) same = judgment_agree(&session->view, root->input, claim->input, &budget);
        tc_call_evidence *checked = NULL;
        if (out && same == TR_ADMITTED) {
            checked = tc_memory(NULL, derivation.count, sizeof(*checked));
            if (!checked) {
                session_free_derivation(session, &derivation);
                return no_memory(r);
            }
            memcpy(checked, derivation.nodes, derivation.count * sizeof(*checked));
            for (size_t i = 0; i < derivation.count; ++i) {
                checked[i].absences = NULL;
                checked[i].nabsences = 0;
            }
        }
        *verdict = same == TR_ADMITTED ? session_check(session, &derivation, false, checked) : session_verdict(same);
        ok = session_reaches(session, r, form, *verdict == TC_INCOMPLETE);
        if (ok && out && *verdict == TC_CHECKED) {
            /* Render the checked slice itself. A different valid proof
             * of the same requested answer needs no search for a proof
             * that happens to select the same rules. */
            size_t ordinal = derivation.count;
            JudgmentSelection view = {.view = {.verdict = TR_ADMITTED, .evidence = checked,
                                                .nevidence = ordinal, .answers = &ordinal, .nanswers = 1,
                                                .rules = session->sites.rules, .nrules = session->sites.count}};
            JudgmentQuery query = {.mode = claim->mode, .input = claim->input, .expected = claim->output,
                                   .derive = true};
            ok = judgment_print_result(&session->view, r->terms, query, &view, session->sites.rules, false, 0, out);
        }
        if (checked) {
            for (size_t i = 0; i < derivation.count; ++i) free(checked[i].absences);
            free(checked);
        }
    }
    session_free_derivation(session, &derivation);
    return ok;
}

static bool session_prove(TcJudgmentSession *session, Reader *r, const JudgmentConclusion *claim, const Form *form,
                          TcVerdict *verdict) {
    return session_checked_report(session, r, claim, form, verdict, NULL);
}

/* ---- Values as entries ----------------------------------------------------- */

static bool session_note(TcJudgmentSession *session, SessionPlace place) {
    if (session->shown.count >= UINT32_MAX) return false;
    SessionPlace *places = judgment_grow(session->places, session->shown.count, &session->place_capacity, sizeof(*places));
    if (!places) return false;
    session->places = places;
    places[session->shown.count] = place;
    return true;
}

/* The entry at a place, or NULL if it was released. */
static const ReceiptCell *session_cell(const TcJudgmentSession *session, SessionPlace place) {
    const ReceiptTable *entries = &session->tables[place.table].entries;
    const ReceiptCell *cell = place.number < entries->first ? NULL : &entries->cells[place.number - entries->first];
    return cell && cell->term.value ? cell : NULL;
}

/* The next question looks at all entries again. */
static void session_forget_entries(TcJudgmentSession *session) {
    receipt_free(&session->shown);
    session->shown = (ReceiptTerms){0};
    session->past = 0;
    for (size_t i = 0; i < session->ntables; ++i) session->tables[i].noted = 0;
}

/* This entry shows its value. Of several that do, the first one is told. */
static bool session_note_entry(TcJudgmentSession *session, uint32_t table, uint64_t number, tr_term value) {
    ReceiptTerms *shown = &session->shown;
    TcTerm first = tc_memo_get(&shown->number, value);
    uint32_t place = (uint32_t)shown->count + 1;
    if (!session_note(session, (SessionPlace){number, table, 0, place}) ||
        !receipt_push(&shown->terms, shown->count, &shown->terms_capacity, value) ||
        !(first || tc_memo_put(&shown->number, value, place))) return false;
    ++shown->count;
    if (!first) return true;
    SessionPlace *places = session->places;
    places[places[first - 1].last - 1].next = place;
    places[first - 1].last = place;
    return true;
}

/* The places without those of entries that were released. */
static bool session_close_up(TcJudgmentSession *session) {
    ReceiptTerms old = session->shown;
    SessionPlace *places = session->places;
    session->shown = (ReceiptTerms){.context = old.context};
    session->places = NULL;
    session->place_capacity = session->past = 0;
    bool ok = true;
    for (size_t i = 0; ok && i < old.count; ++i)
        if (session_cell(session, places[i]))
            ok = session_note_entry(session, places[i].table, places[i].number, old.terms[i]);
    receipt_free(&old);
    free(places);
    return ok;
}

/* What the entries of earlier operations show. */
static bool session_note_entries(TcJudgmentSession *session) {
    session->shown.context = session->program->context;
    if (session->past > session->shown.count / 2 && !session_close_up(session)) return false;
    for (uint32_t i = 0; i < session->ntables; ++i) {
        SessionTable *table = &session->tables[i];
        for (; table->noted < table->entries.count; ++table->noted) {
            const ReceiptCell *cell = &table->entries.cells[table->noted];
            if (cell->shows && cell->term.value &&
                !session_note_entry(session, i, table->entries.first + table->noted, cell->term.value)) return false;
        }
    }
    return true;
}

/* Every part of this value that no entry shows becomes an entry of the table,
 * after its own parts. */
static bool session_show(TcJudgmentSession *session, Reader *r, uint32_t place, tr_term value) {
    ReceiptTerms *shown = &session->shown;
    SessionTable *table = &session->tables[place];
    size_t before = shown->count;
    uint32_t names;
    if (!value || !tr_term_closed_scope(session->program->context, value, &names))
        return fail(r, 1, 1, "an answer has an unknown, which no table can hold");
    if (!receipt_cite(shown, value)) return no_memory(r);
    size_t count = shown->count;
    bool ok = session_reserve(r, table, count - before);
    for (shown->count = before; ok && shown->count < count; ++shown->count) {
        tr_term part = shown->terms[shown->count];
        ok = session_note(session, (SessionPlace){table->entries.first + table->entries.count, place, 0,
                                                  (uint32_t)shown->count + 1}) || no_memory(r);
        if (!ok) break;
        table->entries.cells[table->entries.count++] = (ReceiptCell){.term = {part, part, 0}, .shows = true};
        ++table->held;
    }
    table->noted = table->entries.count;
    return ok;
}

/* The value is told by the next entry that shows it if the first was released. */
static void session_untell(TcJudgmentSession *session, tr_term value) {
    SessionPlace *places = session->places;
    TcTerm first = tc_memo_get(&session->shown.number, value), place = first;
    while (place && !session_cell(session, places[place - 1])) place = places[place - 1].next;
    if (place == first) return;
    if (place) places[place - 1].last = places[first - 1].last;
    tc_memo_replace(&session->shown.number, value, place);
}

/* These entries stand for nothing from now on, all of them or none. Their
 * numbers stay taken. */
static bool session_release(TcJudgmentSession *session, Reader *r, const Form *name, const Form *numbers, uint32_t from) {
    TcTerm word = name->kind == F_SYMBOL ? tc_symbol(r->terms, name->text, name->length) : 0;
    SessionTable *table = word ? session_table(session, word) : NULL;
    if (!table) return fail(r, name->line, name->column, "expected the name of a table");
    ReceiptTable *entries = &table->entries;
    EntryTerm *released = calloc(numbers->count, sizeof *released);   /* `from` or more */
    if (!released && numbers->count) return no_memory(r);
    uint32_t end = from;
    bool ok = true;
    for (; ok && end < numbers->count; ++end) {
        const Form *number = item_of(r, numbers, end);
        ok = (number->kind == F_INTEGER && number->value >= 0 && receipt_known(entries, (uint64_t)number->value, &released[end])) ||
             fail(r, number->line, number->column, "expected the number of an entry of this table");
        ok = ok && (released[end].value || fail(r, number->line, number->column, "this entry was released"));
        if (!ok) break;
        entries->cells[(uint64_t)number->value - entries->first].term = (EntryTerm){0};
    }
    for (uint32_t i = from; i < end; ++i) {
        uint32_t at = (uint32_t)((uint64_t)item_of(r, numbers, i)->value - entries->first);
        if (!ok) { entries->cells[at].term = released[i]; continue; }
        --table->held;
        if (!entries->cells[at].shows || at >= table->noted) continue;
        ++session->past;
        session_untell(session, released[i].value);
    }
    free(released);
    if (ok && end > from) session_reset_prefix(session);
    if (ok && !table->held) {   /* a table that was released as a whole takes no room */
        free(entries->cells);
        entries->cells = NULL;
        entries->first += entries->count;
        entries->released += entries->count;
        entries->count = table->noted = 0;
        table->capacity = 0;
    }
    return ok;
}

typedef struct {
    const TcJudgmentSession *session;
    uint32_t table;
} SessionPrinter;

/* A search opens all names up to the largest one of its question. A question
 * whose names are far above their number is asked under others in the same
 * order, and its answers get the old ones back. */
typedef struct {
    TcNumbers *numbers;
    TcNames *names;
    TcNumberSet set; /* the names of the question, empty if they stay */
} SessionNames;

static void session_free_names(SessionNames *names) {
    tc_names_free(names->names);
    tc_numbers_free(names->numbers);
}

/* The term under the other names, or with the old ones back. */
static tr_term session_rename(const SessionNames *names, tr_ctx *context, tr_term term, bool back) {
    if (!names->set || !term) return term;
    TcTerm value = (back ? tc_names_placed : tc_names_ranked)(names->names, names->set, tr_term_written(context, term));
    return value ? tr_term_of(context, value) : TR_NONE;
}

static bool session_small_names(const TcJudgmentSession *session, JudgmentLemma *asked, SessionNames *names) {
    tr_ctx *context = session->view.context;
    tc_assumption *entries = (tc_assumption *)asked->context;
    uint64_t largest = 0, bindings = 0;
    for (size_t i = 0; i < asked->ncontext; ++i) {
        if (entries[i].family != JUDGMENT_BINDING) continue;
        uint32_t name = tr_term_index(context, entries[i].input);
        if (name > largest) largest = name;
        ++bindings;
    }
    if (largest <= 64 + 8 * bindings) return true;
    names->numbers = tc_numbers_new();
    names->names = tc_names_new(tc_program_terms(session->store), names->numbers);
    for (size_t i = 0; i < asked->ncontext; ++i)
        if (entries[i].family == JUDGMENT_BINDING)
            names->set = tc_numbers_add(names->numbers, names->set, tr_term_index(context, entries[i].input));
    tr_term *output = &asked->conclusion.output;
    bool expected = *output != TR_NONE;
    asked->conclusion.input = session_rename(names, context, asked->conclusion.input, false);
    *output = session_rename(names, context, *output, false);
    bool ok = asked->conclusion.input && (*output || !expected);
    for (size_t i = 0; ok && i < asked->ncontext; ++i) {
        entries[i].input = session_rename(names, context, entries[i].input, false);
        entries[i].output = session_rename(names, context, entries[i].output, false);
        ok = entries[i].input && entries[i].output;
    }
    return ok;
}

/* The number of an entry of this table, or (of TABLE NUMBER). */
static void session_print_part(FILE *out, const void *data, tr_term part) {
    const SessionPrinter *printer = data;
    const TcJudgmentSession *session = printer->session;
    SessionPlace place = session->places[tc_memo_get(&session->shown.number, part) - 1];
    if (place.table == printer->table) { fprintf(out, "%" PRIu64, place.number); return; }
    fputs("(of ", out);
    tc_print(tc_program_terms(session->store), session->tables[place.table].name, out);
    fprintf(out, " %" PRIu64 ")", place.number);
}

/* The entries that an operation has added behind these are gone again. */
static void session_take_back(TcJudgmentSession *session, uint32_t place, uint32_t before) {
    SessionTable *table = &session->tables[place];
    table->held -= table->entries.count - before;
    table->entries.count = before;
    if (before < table->retained) session_reset_prefix(session);
    session_forget_entries(session);
}

/* The arguments of a judgment, as entries of the table. */
static bool session_show_parts(TcJudgmentSession *session, Reader *r, uint32_t place, tr_term parts) {
    tr_ctx *context = session->program->context;
    for (uint32_t i = 0; parts && i < tr_term_arity(context, parts); ++i)
        if (!session_show(session, r, place, tr_term_arg(context, parts, i))) return false;
    return true;
}

static void session_print_parts(FILE *out, const SessionPrinter *printer, tr_term parts) {
    const tr_ctx *context = printer->session->program->context;
    for (uint32_t i = 0; parts && i < tr_term_arity(context, parts); ++i) {
        fputc(' ', out);
        session_print_part(out, printer, tr_term_arg(context, parts, i));
    }
}

/* A refused question, `(J PART ...)`, or `(sequent (context (binding NAME SORT) ... (given (J PART ...)) ...) (J PART ...))`
 * if it has names or assumptions. */
static bool session_show_refused(TcJudgmentSession *session, Reader *r, uint32_t place, const TcRefusedQuestion *q) {
    for (size_t i = 0; i < q->ncontext; ++i) {
        const tc_assumption *entry = &q->context[i];
        if (entry->family == JUDGMENT_BINDING ?
            !session_show(session, r, place, entry->input) || !session_show(session, r, place, entry->output) :
            !session_show_parts(session, r, place, entry->input) || !session_show_parts(session, r, place, entry->output)) return false;
    }
    return session_show_parts(session, r, place, q->input);
}

static void session_print_refused(FILE *out, const SessionPrinter *printer, const TcRefusedQuestion *q) {
    const TcJudgments *program = printer->session->program;
    if (q->ncontext) fputs("(sequent (context", out);
    for (size_t i = 0; i < q->ncontext; ++i) {
        const tc_assumption *entry = &q->context[i];
        if (entry->family == JUDGMENT_BINDING) {
            fputs(" (binding ", out);
            session_print_part(out, printer, entry->input);
            fputc(' ', out);
            session_print_part(out, printer, entry->output);
        } else {
            fprintf(out, " (given (%s", program->families[entry->family].name);
            session_print_parts(out, printer, entry->input);
            session_print_parts(out, printer, entry->output);
            fputc(')', out);
        }
        fputc(')', out);
    }
    fprintf(out, q->ncontext ? ") (%s" : "(%s", judgment_name(program, q->judgment));
    session_print_parts(out, printer, q->input);
    fputs(q->ncontext ? "))" : ")", out);
}

/* `(asked VERDICT (terms TABLE FIRST ENTRY ...) ANSWER ...)` for a question,
 * where an answer has a part for each output that the question leaves open,
 * `(fired VERDICT (terms TABLE FIRST ENTRY ...) PART ...)` for a command, with
 * a part for each atom that it has published, and `(refusals VERDICT (terms
 * TABLE FIRST ENTRY ...) QUESTION ...)` with the questions that are refused
 * when this one is asked. */
static bool typed_ask_form(TcJudgmentSession *, Reader *, const Form *, const Form *, uint64_t, bool, FILE *);

static bool session_ask(TcJudgmentSession *session, Reader *r, const Form *name, const Form *form, TcAsked wanted,
                        const Form *limit, FILE *out, FILE *err, int *status) {
    /* This attempt may borrow less search work than the session grants.
     * Keep formation, the stored permissions and later questions unchanged. */
    TcInterpretation how = session->how;
    bool in_order = false;
    if (limit) {
        in_order = wanted != TC_ASK_REFUSED && limit->count == 3 && is_word(r, item_of(r, limit, 2), "in-order");
        const Form *amount = form_head(r, limit, "budget") && (limit->count == 2 || in_order)
                               ? item_of(r, limit, 1) : NULL;
        if (!amount || amount->kind != F_INTEGER || amount->value < 0)
            return fail(r, limit->line, limit->column, "expected (budget N) with a nonnegative integer");
        uint64_t cap = (uint64_t)amount->value;
        if (cap < how.budget) how.budget = cap;
    }
    if (session->executor) {
        if (wanted != TC_ASK_ANSWERS)
            return fail(r, form->line, form->column, "a typed Transform session expects an ask");
        return typed_ask_form(session, r, name, form, how.budget, in_order, out);
    }
    TcJudgments *program = &session->view;
    bool command = wanted == TC_ASK_ATOMS;
    TcRefusedQuestions refused = {0};
    tr_ctx *context = program->context;
    JudgmentLemma asked = {0};
    JudgmentConclusion *claim = &asked.conclusion;
    JudgmentQuery unknown = {0};
    SessionNames names = {0};
    bool ok;
    if (command) {
        claim->mode = judgment_call_mode(r, program, form);
        ok = (claim->mode < program->nmodes && program->modes[claim->mode].command &&
              form->count - 1 == program->modes[claim->mode].inputs) ||
             fail(r, form->line, form->column, "expected a declared command with its arguments");
        ok = ok && session_inputs(session, r, form, false, claim, NULL);
        uint64_t budget = session->how.budget;
        ok = ok && session_formed(r, form, judgment_check_input_region(program, r->terms,
                                      session_region_overlay(session), &session->formation, (JudgmentQuery){
                                          .mode = claim->mode, .input = claim->input
                                      }, &budget, &session->region_stats));
    } else {
        bool open = session_open_statement(session, r, form);
        ok = session_statement(session, r, open ? item_of(r, form, 1) : NULL, open ? item_of(r, form, 2) : form, &unknown, &asked);
        asked.parameter = open;
        ok = ok && (unknown.unknowns || session_small_names(session, &asked, &names) || no_memory(r));
    }
    SessionTable *table = ok ? session_open_table(session, r, name, 1) : NULL;
    if (!table) {
        session_free_names(&names);
        free((void *)asked.context);
        return false;
    }
    uint32_t place = (uint32_t)(table - session->tables), before = table->entries.count;
    bool checks = program->check_formation && (asked.parameter || claim->mode == program->nmodes);
    session->program->open_collections |= r->open_collections;
    session_look(session);
    program->check_formation |= checks;
    program->proofs |= claim->mode == program->nmodes;
    JudgmentQuery query = {.mode = claim->mode, .input = claim->input, .expected = claim->output,
                           .unknowns = unknown.unknowns, .asked = unknown.asked,
                           .context = asked.context, .ncontext = asked.ncontext, .open = asked.parameter,
                           .only_answers = true, .in_order = in_order};
    query.own_names = judgment_own_names(program, tc_program_terms(session->store), &query);
    if (wanted == TC_ASK_REFUSED) query.refused = &refused;
    uint64_t remaining = how.budget;
    SessionAnswer answer;
    *status = session_search(session, query, &how, &remaining, &answer, err);
    const tc_call_report *found = &answer.selected.view;
    ok = !*status && session_reaches(session, r, form, found->verdict == TR_BUDGET_EXHAUSTED);
    if (ok && !session_note_entries(session)) ok = no_memory(r);
    /* What a command publishes are the parts of its answer. A set can have had some of them before. */
    size_t replies = command ? found->verdict == TR_ADMITTED : claim->output || query.unknowns || query.refused ? 0 : found->nanswers;
    for (size_t i = 0; ok && i < replies; ++i) {
        tr_term reply = found->evidence[found->answers[i] - 1].output;
        for (uint32_t k = 0; ok && k < tr_term_arity(context, reply); ++k)
            ok = session_show(session, r, place, session_rename(&names, context, tr_term_arg(context, reply, k), true));
    }
    for (size_t i = 0; ok && i < refused.count; ++i) ok = session_show_refused(session, r, place, &refused.question[i]);
    if (ok && session_publishes(&answer)) {
        ok = ((!tc_memory_short() && session_publish(session, &answer)) || no_memory(r)) &&
             session_reaches(session, r, form, found->verdict == TR_BUDGET_EXHAUSTED);
        if (ok && found->verdict != TR_ADMITTED) {
            session_take_back(session, place, before);
            replies = 0;
        }
    }
    if (ok) {
        table = &session->tables[place];
        SessionPrinter printer = {session, place};
        fprintf(out, "(%s %s (terms ", command ? "fired" : query.refused ? "refusals" : "asked", answer.stale ? "stale" :
                found->verdict == TR_ADMITTED ? (command ? "published" : "answered") :
                found->verdict == TR_REFUSED ? "refused" : found->verdict == TR_BUDGET_EXHAUSTED ? "incomplete" : "undecided");
        tc_print(r->terms, table->name, out);
        fprintf(out, " %" PRIu64, table->entries.first + before);
        for (uint32_t i = before; i < table->entries.count; ++i) {
            fputc(' ', out);
            receipt_print_entry(out, context, table->entries.cells[i].term.value, session_print_part, &printer);
        }
        fputc(')', out);
        /* Names introduced by an answer are local to it. Keep the
         * substitution and its context together, outside the table
         * of closed values shared by subsequent questions. */
        for (size_t i = 0; query.unknowns && i < found->nanswers; ++i) {
            const tc_call_evidence *reply = &found->evidence[found->answers[i] - 1];
            fputs(" (open ", out);
            judgment_print_value(r->terms, program, reply->output, 0, out);
            judgment_print_instance(out, program, r->terms, query, answer.selected.scopes, reply, i);
            fputc(')', out);
        }
        for (size_t i = 0; i < replies; ++i) {
            tr_term reply = found->evidence[found->answers[i] - 1].output;
            if (!command) fputs(" (", out);
            for (uint32_t k = 0; k < tr_term_arity(context, reply); ++k) {
                if (k || command) fputc(' ', out);
                session_print_part(out, &printer, session_rename(&names, context, tr_term_arg(context, reply, k), true));
            }
            if (!command) fputc(')', out);
        }
        for (size_t i = 0; i < refused.count; ++i) {
            fputc(' ', out);
            session_print_refused(out, &printer, &refused.question[i]);
        }
        fputs(")\n", out);
        if (command) session_told(out);
        else if (session_lost(out)) ok = no_memory(r);   /* nobody has heard of the new entries */
    }
    if (!ok) session_take_back(session, place, before);
    session_free_answer(&answer);
    session_free_names(&names);
    tc_refused_questions_free(&refused);
    free((void *)asked.context);
    session_keep_table(session, ok);
    return ok;
}

/* ---- Operations ------------------------------------------------------------ */

const char *tc_verdict_name(TcVerdict verdict) {
    static const char *const names[] = {"checked", "invalid", "undecided", "incomplete", "needs-obligations"};
    return names[verdict];
}

bool tc_session_terms(TcJudgmentSession *session, TcText table, TcText first, TcText entries, uint64_t *next,
                      TcSyntaxError *error) {
    Reader r;
    uint32_t forms[3];
    session_reader(session, &r, error);
    bool ok = session_form(&r, table, &forms[0]) && session_form(&r, first, &forms[1]) &&
              session_form(&r, entries, &forms[2]);
    const Form *list = ok ? form_at(&r, forms[2]) : NULL;
    if (ok && list->kind != F_LIST) ok = fail(&r, list->line, list->column, "expected a list of entries");
    if (ok) ok = session_terms(session, &r, form_at(&r, forms[0]), form_at(&r, forms[1]), list, 0, next);
    return session_read(session, &r, ok);
}

bool tc_session_release(TcJudgmentSession *session, TcText table, TcText numbers, TcSyntaxError *error) {
    Reader r;
    uint32_t forms[2];
    session_reader(session, &r, error);
    bool ok = session_form(&r, table, &forms[0]) && session_form(&r, numbers, &forms[1]);
    const Form *list = ok ? form_at(&r, forms[1]) : NULL;
    if (ok && list->kind != F_LIST) ok = fail(&r, list->line, list->column, "expected a list of numbers");
    if (ok) ok = session_release(session, &r, form_at(&r, forms[0]), list, 0);
    return session_read(session, &r, ok);
}

int tc_session_ask(TcJudgmentSession *session, TcText table, TcText question, TcAsked asked, FILE *out, FILE *err,
                   TcSyntaxError *error) {
    Reader r;
    uint32_t forms[2];
    session_reader(session, &r, error);
    int status = 0;
    bool ok = session_form(&r, table, &forms[0]) && session_form(&r, question, &forms[1]) &&
              session_ask(session, &r, form_at(&r, forms[0]), form_at(&r, forms[1]), asked, NULL, out, err, &status);
    if (!session_read(session, &r, ok) && !status) return error->line ? 2 : 1;
    return status ? status : ferror(out) ? 1 : 0;
}

bool tc_session_given(TcJudgmentSession *session, TcText label, TcText statement, TcSyntaxError *error) {
    Reader r;
    uint32_t forms[2];
    session_reader(session, &r, error);
    bool ok = session_form(&r, label, &forms[0]) && session_form(&r, statement, &forms[1]) &&
              session_given(session, &r, form_at(&r, forms[0]), form_at(&r, forms[1]));
    return session_read(session, &r, ok);
}

bool tc_session_extend(TcJudgmentSession *session, TcText constructor, TcText statements, TcSyntaxError *error) {
    Reader r;
    uint32_t forms[2];
    session_reader(session, &r, error);
    bool ok = session_form(&r, constructor, &forms[0]) && session_form(&r, statements, &forms[1]) &&
              session_extend(session, &r, form_at(&r, forms[0]), form_at(&r, forms[1]));
    return session_read(session, &r, ok);
}

bool tc_session_lemma(TcJudgmentSession *session, TcText label, TcText derivation, TcVerdict *verdict,
                      TcSyntaxError *error) {
    Reader r;
    uint32_t forms[2];
    session_reader(session, &r, error);
    bool ok = session_form(&r, label, &forms[0]) && session_form(&r, derivation, &forms[1]) &&
              session_lemma(session, &r, form_at(&r, forms[0]), form_at(&r, forms[1]), verdict);
    return session_read(session, &r, ok);
}

bool tc_session_prove_report(TcJudgmentSession *session, TcText judgment, TcText derivation, TcVerdict *verdict,
                             FILE *out, TcSyntaxError *error) {
    Reader r;
    uint32_t forms[2];
    session_reader(session, &r, error);
    JudgmentLemma claim = {0};
    bool ok = session_form(&r, judgment, &forms[0]) && session_form(&r, derivation, &forms[1]) &&
              session_statement(session, &r, NULL, form_at(&r, forms[0]), NULL, &claim) &&
              session_checked_report(session, &r, &claim.conclusion, form_at(&r, forms[1]), verdict, out);
    return session_read(session, &r, ok);
}

bool tc_session_prove(TcJudgmentSession *session, TcText judgment, TcText derivation, TcVerdict *verdict,
                      TcSyntaxError *error) {
    return tc_session_prove_report(session, judgment, derivation, verdict, NULL, error);
}

/* A label as it is written. */
static void session_print_label(FILE *out, const TcJudgmentSession *session, TcTerm label) {
    judgment_print_term(out, session->program->context, tr_term_of(session->program->context, label));
}

bool tc_session_submit(TcJudgmentSession *session, TcText table, TcText judgment, TcText text,
                       TcSubmission *answer, TcSyntaxError *error) {
    Reader r;
    uint32_t forms[3];
    session_reader(session, &r, error);
    *answer = (TcSubmission){0};
    JudgmentLemma claim = {0};
    bool ok = session_form(&r, table, &forms[0]) && session_form(&r, judgment, &forms[1]);
    const Form *says = ok ? form_at(&r, forms[1]) : NULL;
    bool expected = ok && !(says->kind == F_LIST && !says->count);
    if (expected) ok = session_statement(session, &r, NULL, says, NULL, &claim);
    answer->foreign = ok;
    ok = ok && session_form(&r, text, &forms[2]);
    if (ok) {
        const Form *own = form_at(&r, forms[0]), *form = form_at(&r, forms[2]);
        if (form_head(&r, form, "terms") && form->count >= 3) {
            const Form *name = item_of(&r, form, 1);
            answer->kind = TC_SUBMITTED_TERMS;
            ok = own->kind == F_SYMBOL && name->kind == F_SYMBOL && own->length == name->length &&
                 !memcmp(own->text, name->text, own->length);
            if (!ok) fail(&r, name->line, name->column, "this table is not that of the writer");
            ok = ok && session_terms(session, &r, name, item_of(&r, form, 2), form, 3, &answer->next);
        } else if (form_head(&r, form, "lemma") && form->count == 3) {
            answer->kind = TC_SUBMITTED_LEMMA;
            ok = session_lemma(session, &r, item_of(&r, form, 1), item_of(&r, form, 2), &answer->verdict);
            if (ok) answer->label = receipt_label(&r, item_of(&r, form, 1));
        } else if (form_head(&r, form, "derivation")) {
            answer->kind = TC_SUBMITTED_PROOF;
            ok = expected || fail(&r, form->line, form->column, "no proof is expected");
            ok = ok && session_prove(session, &r, &claim.conclusion, form, &answer->verdict);
        } else ok = fail(&r, form->line, form->column, "expected (terms TABLE FIRST ENTRY ...), (lemma LABEL DERIVATION) or a derivation");
    }
    return session_read(session, &r, ok);
}

void tc_session_print_label(const TcJudgmentSession *session, TcTerm label, FILE *out) {
    session_print_label(out, session, label);
}

/* A term that can be read back in place, a part counted each time it occurs. */
static bool session_print_term(FILE *out, const TcJudgmentSession *session, tr_term t, uint64_t *parts) {
    fputc(' ', out);
    return judgment_print_within(out, session->program->context, t, parts);
}

/* As it can be read again. An equation or a parameter of the program has no
 * mode: its arguments are its input as it stands. */
static bool session_print_judgment(FILE *out, const TcJudgmentSession *session, const char *name, uint32_t judgment,
                                   tr_term input, tr_term output, uint64_t *parts) {
    const TcJudgments *program = session->program;
    const JudgmentMode *mode = judgment < program->nmodes ? &program->modes[judgment] : NULL;
    uint32_t count = mode ? mode->inputs + mode->outputs : tr_term_arity(program->context, input);
    fprintf(out, strcmp(name, "prove") ? "(%s" : "(\"%s\"", name);
    for (uint32_t i = 0; i < count; ++i)
        if (!session_print_term(out, session, mode ? judgment_written_port(program->context,
                tc_program_terms(session->store), mode, input, output, i) : tr_term_arg(program->context, input, i), parts))
            return false;
    fputc(')', out);
    return true;
}

/* A hypothesis under the name of its family. */
static bool session_print_given(FILE *out, const TcJudgmentSession *session, const tc_assumption *entry, uint64_t *parts) {
    return session_print_judgment(out, session, session->program->families[entry->family].name, entry->judgment,
                                  entry->input, entry->output, parts);
}

/* (context (binding NAME SORT) ... (given HYPOTHESIS) ...). A hypothesis that is a sequent has names of its own: the
 * numbers from `names` on. */
static bool session_print_context(FILE *out, const TcJudgmentSession *session, const tc_assumption *entries, size_t count,
                                  uint64_t names, uint64_t *parts) {
    bool ok = true;
    fputs("(context", out);
    for (size_t i = 0; ok && i < count; ++i) {
        const tc_assumption *entry = &entries[i];
        fputs(entry->family == JUDGMENT_BINDING ? " (binding" : " (given ", out);
        if (entry->family == JUDGMENT_BINDING)
            ok = session_print_term(out, session, entry->input, parts) && session_print_term(out, session, entry->output, parts);
        else if (entry->judgment == JUDGMENT_SEQUENT) {
            JudgmentSequent says;
            ok = judgment_open_sequent(session->program, tc_program_terms(session->store), entry->input, names, &says);
            if (ok) {
                fputs("(sequent ", out);
                ok = session_print_context(out, session, says.entries, says.count - 1, names, parts);
                fputc(' ', out);
                ok = ok && session_print_given(out, session, &says.entries[says.count - 1], parts);
                fputc(')', out);
                free(says.entries);
            }
        } else ok = session_print_given(out, session, entry, parts);
        fputc(')', out);
    }
    fputc(')', out);
    return ok;
}

/* (sequent CONTEXT JUDGMENT). False for a line that is too large to be written out. */
static bool session_print_line(FILE *out, const TcJudgmentSession *session, const JudgmentLemma *line) {
    const TcJudgments *program = session->program;
    uint64_t parts = session->how.budget;
    fputs("(sequent ", out);
    bool ok = session_print_context(out, session, line->context, line->ncontext, judgment_line_names(program, line), &parts);
    fputc(' ', out);
    ok = ok && session_print_judgment(out, session, program->modes[line->conclusion.mode].name, line->conclusion.mode,
                                      line->conclusion.input, line->conclusion.output, &parts);
    fputc(')', out);
    return ok;
}

/* What the line says, or `none`. */
static bool session_line(const TcJudgmentSession *session, Reader *r, const Form *form, FILE *out) {
    TcTerm label = receipt_label(r, form);
    if (!label) return false;
    const JudgmentLemma *line = session_labeled(session, label);
    if (!line) fputs("none", out);
    else if (!session_print_line(out, session, line))
        return fail(r, form->line, form->column, "this line is too large to be written out");
    return true;
}

bool tc_session_line(TcJudgmentSession *session, TcText label, FILE *out, TcSyntaxError *error) {
    Reader r;
    uint32_t form;
    session_reader(session, &r, error);
    bool ok = session_form(&r, label, &form) && session_line(session, &r, form_at(&r, form), out);
    return session_read(session, &r, ok);
}

int tc_session_facts(TcJudgmentSession *session, FILE *out, FILE *err) {
    tc_memory_reserve();
    session_look(session);
    int status = session_ready(session, err);
    if (status) return status;
    tr_term atom;
    for (tr_occ at = 0; (at = tr_next_present(session->entry.frame, at, &atom));) {
        judgment_print_term(out, session->program->context, atom);
        fputc('\n', out);
    }
    return ferror(out) ? 1 : 0;
}

/* A question or a command, or a derivation to read again. */
static bool command_form(const Reader *r, const Form *form) {
    static const char *const words[] = {"query", "fire", "derive", "form-judgment", "derive-sequent", "form-sequent",
                                        "form-term", "read-judgment", "read-sequent"};
    for (size_t i = 0; i < sizeof words / sizeof *words; ++i) if (form_head(r, form, words[i])) return true;
    return false;
}

static bool read_command(Reader *r, TcTerms *t, TcJudgments *judgments, const Form *f) {
    const Form *head = item_of(r, f, 0);
    if (is_word(r, head, "read-judgment") || is_word(r, head, "read-sequent"))
        return judgment_read_derivation(r, t, judgments, f, is_word(r, head, "read-sequent"));
    return is_word(r, head, "form-term") ? judgment_form_term(r, t, judgments, f) :
           judgment_query(r, t, judgments, f, is_word(r, head, "fire"));
}

/* A question or a command waits in the program until it is answered. What it
 * needs is marked on the program and forgotten with it. */
static int session_command(TcJudgmentSession *session, Reader *r, const Form *form, FILE *out, FILE *err, bool *ok) {
    TcJudgments *program = session->program;
    r->outside = &session->command;
    bool derivation = form_head(r, form, "read-judgment") || form_head(r, form, "read-sequent");
    for (uint32_t i = 1; derivation && i < form->count; ++i)
        if (form_head(r, item_of(r, form, i), "with-lemmas")) {
            *ok = fail(r, form->line, form->column, "a derivation of a session cites lines instead of bringing its own lemmas");
            return 0;
        }
    if (derivation) program->contexts = tc_contexts_new(program->context);
    int status = 0;
    /* Reclaim only when the caller lets this session drop its terms.
     * A private query returns text, whose spellings belong to this call
     * through the printing of its answers and proofs. */
    TcTerms *terms = r->terms;
    bool local = session->permanent && !session->host && !program->returned_names &&
        !terms->question_spellings && form_head(r, form, "query");
    size_t labels = terms->labels_len;
    if (local) terms->question_spellings = &session->temporary;
    *ok = read_command(r, r->terms, program, form);
    program->open_collections |= r->open_collections;
    if (*ok && !r->terms->failed) status = session_answer(session, out, err);
    for (size_t i = 0; i < program->nqueries; ++i) free((void *)program->queries[i].context);
    program->nqueries = 0;
    session_forget_receipt(session);
    if (local) {
        terms->question_spellings = NULL;
        TcSpellingWrites *writes = &session->temporary;
        for (size_t i = 0; i < writes->used; ++i) {
            TcTerm id = writes->slots[i];
            if (id < terms->spelling_cap && terms->spelling[id] >= labels)
                terms->spelling[id] = 0;
        }
        writes->used = 0;
        session->returned = session->display.computations = 0;
        terms->labels_len = labels;
    }
    return status;
}

/* The exit status and the answer of one command, which is one form. */
int tc_session_command(TcJudgmentSession *session, TcText text, FILE *out, FILE *err, TcSyntaxError *error) {
    Reader r;
    uint32_t form;
    session_reader(session, &r, error);
    bool ok = session_form(&r, text, &form);
    int status = 0;
    if (ok) {
        const Form *f = form_at(&r, form);
        const Form *label = f->kind == F_LIST && f->count > 1 ? item_of(&r, f, 1) : NULL;
        if (form_head(&r, f, "terms") && f->count >= 3) {
            uint64_t next;
            ok = session_terms(session, &r, label, item_of(&r, f, 2), f, 3, &next);
            if (ok) {
                fprintf(out, "(terms %.*s %" PRIu64 ")\n", (int)label->length, label->text, next);
                session_told(out);
            }
        } else if (form_head(&r, f, "release") && f->count >= 2) {
            ok = session_release(session, &r, label, f, 2);
            if (ok) {
                fprintf(out, "(released %.*s)\n", (int)label->length, label->text);
                session_told(out);
            }
        } else if (form_head(&r, f, "given") && f->count == 3) {
            ok = session_given(session, &r, label, item_of(&r, f, 2));
            if (ok) {
                fputs("(given ", out);
                session_print_label(out, session, receipt_label(&r, label));
                fputs(")\n", out);
                session_told(out);
            }
        } else if (form_head(&r, f, "extend") && f->count == 3) {
            ok = session_extend(session, &r, label, item_of(&r, f, 2));
            if (ok) {
                fputs("(extended ", out);
                session_print_label(out, session, receipt_label(&r, item_of(&r, label, 1)));
                fputs(")\n", out);
                session_told(out);
            }
        } else if (form_head(&r, f, "lemma") && f->count == 3) {
            TcVerdict verdict;
            ok = session_lemma(session, &r, label, item_of(&r, f, 2), &verdict);
            if (ok) {
                fputs("(lemma ", out);
                session_print_label(out, session, receipt_label(&r, label));
                fprintf(out, " %s)\n", tc_verdict_name(verdict));
                session_told(out);
            }
        } else if (form_head(&r, f, "proof") && f->count == 3) {
            TcVerdict verdict;
            JudgmentLemma claim = {0};
            ok = session_statement(session, &r, NULL, label, NULL, &claim) &&
                 session_prove(session, &r, &claim.conclusion, item_of(&r, f, 2), &verdict);
            if (ok) fprintf(out, "(proof %s)\n", tc_verdict_name(verdict));
        } else if (form_head(&r, f, "line") && f->count == 2) {
            TcTerm word = receipt_label(&r, label);
            ok = word != 0;
            if (ok) {
                fputs("(line ", out);
                session_print_label(out, session, word);
                fputc(' ', out);
                ok = session_line(session, &r, label, out);
                fputs(")\n", out);
            }
        } else if ((form_head(&r, f, "ask") || form_head(&r, f, "ask-command") || form_head(&r, f, "refusals")) &&
                   (f->count == 3 || f->count == 4))
            ok = session_ask(session, &r, label, item_of(&r, f, 2), form_head(&r, f, "ask") ? TC_ASK_ANSWERS :
                             form_head(&r, f, "refusals") ? TC_ASK_REFUSED : TC_ASK_ATOMS,
                             f->count == 4 ? item_of(&r, f, 3) : NULL, out, err, &status);
        else if (command_form(&r, f)) status = session_command(session, &r, f, out, err, &ok);
        else ok = fail(&r, f->line, f->column, "expected a question or a command");
    }
    if (!session_read(session, &r, ok) && !status) return error->line ? 2 : 1;
    return status ? status : ferror(out) ? 1 : 0;
}
