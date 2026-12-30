/* A receiver runs an installed library in its own dialect and Space.
 * Symbol identities are shared. Each independent import owns its registry. */
typedef struct CettaLibraryReceiver {
    struct CettaLibraryReceiver *next;
    CettaRuntimeSession runtime;
    CettaRuntimeReader reader;
    CettaHeTypeTables *he_types;
    SymbolId member;
    Arena persistent;
} CettaLibraryReceiver;

static bool library_plain_member(const char *name);

static bool library_receiver_enabled(const CettaLibraryContext *ctx) {
    const CettaEvalSession *s = &ctx->session;
    return !ctx->receiving &&
        (s->language_id == CETTA_LANGUAGE_RELAY ||
         (s->profile && (s->profile->id == CETTA_PROFILE_PETTA_EXTENDED ||
                         s->profile->id == CETTA_PROFILE_HE_EXTENDED))) &&
        cetta_module_policy_allows(&s->module_policy, CETTA_MODULE_PROVIDER_STDLIB);
}

static void library_receivers_free(CettaLibraryReceiver *r) {
    while (r) {
        CettaLibraryReceiver *next = r->next;
        CettaHeTypeTables *previous = r->he_types ? he_type_tables_exchange(r->he_types) : NULL;
        cetta_runtime_session_dispose(&r->runtime);
        cetta_runtime_reader_free(&r->reader);
        if (r->he_types) {
            he_type_tables_exchange(previous);
            he_type_tables_free(r->he_types);
        }
        arena_free(&r->persistent);
        free(r);
        r = next;
    }
}

static CettaLibraryReceiver *receiver_new(CettaLibraryContext *host, CettaLanguageId language,
                                          SymbolId member) {
    CettaLibraryReceiver *r = calloc(1, sizeof *r);
    if (!r) return NULL;
    r->member = member;
    const CettaProfile *profile = language == CETTA_LANGUAGE_PETTA ? cetta_profile_petta_extended()
        : language == CETTA_LANGUAGE_HE ? cetta_profile_he_extended() : NULL;
    if (!arena_try_init_detached(&r->persistent) ||
        !cetta_runtime_session_init(&r->runtime, &r->persistent, language, profile) ||
        (language != CETTA_LANGUAGE_RELAY && !cetta_runtime_reader_init(&r->reader, language, profile)) ||
        (language == CETTA_LANGUAGE_HE && !(r->he_types = he_type_tables_new())) ||
        !cetta_runtime_session_open_root(&r->runtime, &r->persistent)) {
        library_receivers_free(r);
        return NULL;
    }
    CettaLibraryContext *ctx = &r->runtime.libraries;
    ctx->receiving = true;
    strcpy(ctx->root_dir, host->root_dir);
    return r;
}

/* Look up the public word in the installed module list. A client cannot
 * supply a file name or select another entry in the module. */
static Atom *relay_receiver_entry(CettaLibraryReceiver *receiver, Arena *a,
                                  const char *name) {
    CettaRuntimeSession *runtime = &receiver->runtime;
    CettaLibraryContext *ctx = &runtime->libraries;
    struct CettaRelayModules *all = relay_modules(ctx);
    Atom *error = NULL;
    if (!all) return NULL;
    if (!all->library) {
        char path[PATH_MAX];
        if (!build_library_path(ctx, "modules", path, sizeof path) ||
            !(all->library = relay_module_list(ctx, path, a, &error))) return NULL;
        copy_parent_dir(ctx->working_dir, sizeof ctx->working_dir, path);
    }
    RelayModule *module = relay_listed_module(all, all->library, name);
    SymbolId key = symbol_intern_cstr(g_symbols, "receive");
    if (!module || !relay_words_find(&module->exports, key)) return NULL;
    if (!relay_load(ctx, module, a, &receiver->persistent, &runtime->registry, -1, &error) ||
        !relay_link(ctx, &runtime->space, module, a, &error)) return NULL;
    const RelayWord *entry = relay_words_find(&module->local, key);
    return entry ? atom_symbol_id(a, entry->name) : NULL;
}

/* A dialect's receivers directory contains only opt-in adapters. An
 * adapter imports the libraries it uses and supplies a single receive
 * entry. It never inherits the caller's definitions or import directory. */
static bool receiver_load(CettaLibraryReceiver *r, Arena *a, const char *path) {
    CettaRuntimeSession *runtime = &r->runtime;
    CettaLibraryContext *ctx = &runtime->libraries;
    if (!cetta_runtime_load_prelude(&runtime->space, &r->persistent,
                                     ctx->session.language_id, ctx->session.profile)) return false;
    if (!path) return true;
    copy_parent_dir(ctx->working_dir, sizeof ctx->working_dir, path);
    Atom *error = NULL;
    return cetta_library_import_module(ctx, path, &runtime->space, false, a, &r->persistent,
                                        &runtime->registry, -1, NULL, &error);
}

/* Rebuild leaves with their destination spelling. Never transfer live
 * resources, logical variables, evaluation marks or caller bindings. */
typedef struct {
    CettaLanguageId from, to;
    bool refused;
} ReceiverTransfer;

static Atom *receiver_data_leaf(Arena *a, Atom *value, ReceiverTransfer *transfer) {
    if (value->kind == ATOM_SYMBOL) {
        bool truth;
        if (transfer->from == CETTA_LANGUAGE_PETTA && petta_semantics_truth_value(value, &truth))
            return atom_bool(a, truth);
        return atom_symbol_id(a, atom_symbol_current_id(value));
    }
    if (value->kind == ATOM_GROUNDED) {
        switch (value->ground.gkind) {
        case GV_INT:
            /* A native identifier prints as an integer. Rebuilding it as
             * plain data would silently drop the owner's reference. */
            if (atom_is_plain_integer(value)) return atom_int(a, value->ground.ival);
            break;
        case GV_BOOL: return transfer->to == CETTA_LANGUAGE_PETTA
            ? petta_semantics_boolean_value(a, value->ground.bval)
            : atom_bool(a, value->ground.bval);
        case GV_STRING: return atom_string_n(a, value->ground.sval, value->ground.slen);
        default: break;
        }
    }
    transfer->refused = true;
    return NULL;
}

static bool receiver_data_view(Arena *a, Atom *src, Atom **view, bool *complete, void *context) {
    if (src->kind == ATOM_EXPR) return true;
    *complete = true;
    *view = receiver_data_leaf(a, src, context);
    return *view != NULL;
}

static Atom *receiver_data_copy(Arena *a, Atom *value, ReceiverTransfer *transfer) {
    atom_deep_copy_strip_he_marks_enter();
    Atom *copy = atom_deep_copy_observed(a, value, receiver_data_view, transfer);
    atom_deep_copy_strip_he_marks_leave();
    return copy;
}

static CettaCallOutcome receiver_outside(Arena *a, const char *why) {
    return cetta_call_completed_value(atom_expr2(a, atom_symbol(a, "Outside"), atom_symbol(a, why)));
}

static CettaCallOutcome receiver_result(Arena *a, EvalOutcome *result, ReceiverTransfer *receive) {
    if (result->completion != CETTA_EVAL_COMPLETE) return cetta_call_interrupted();
    if (result->results.len != 1 || result->conditions) return receiver_outside(a, "response");
    Atom *value = result->results.items[0];
    if (atom_is_error(value)) return receiver_outside(a, "response");
    if (receive->from != CETTA_LANGUAGE_RELAY) {
        /* Unknown calls can evaluate to themselves. Only an explicit
         * delivery or refusal from the adapter is a finished response. */
        if (value->kind != ATOM_EXPR || value->expr.len != 2u)
            return receiver_outside(a, "response");
        if (atom_is_symbol(value->expr.elems[0], "Delivered"))
            value = value->expr.elems[1];
        else if (!atom_is_symbol(value->expr.elems[0], "Outside"))
            return receiver_outside(a, "response");
    }
    Atom *copy = receiver_data_copy(a, value, receive);
    if (copy) return cetta_call_completed_value(copy);
    return receive->refused ? receiver_outside(a, "response") : cetta_call_interrupted();
}

static CettaCallOutcome library_receive(CettaLibraryContext *host, Arena *a,
                                        Atom *target, Atom *topic, Atom *message) {
    CettaLanguageId language = CETTA_LANGUAGE_RELAY;
    Atom *name = target;
    if (target->kind == ATOM_EXPR && target->expr.len == 2u) {
        Atom *dialect = target->expr.elems[0];
        if (atom_is_symbol(dialect, "petta")) language = CETTA_LANGUAGE_PETTA;
        else if (atom_is_symbol(dialect, "he")) language = CETTA_LANGUAGE_HE;
        else if (!atom_is_symbol(dialect, "relay")) return receiver_outside(a, "receiver");
        name = target->expr.elems[1];
    }
    if (name->kind != ATOM_SYMBOL || !library_plain_member(atom_name_cstr(name)))
        return receiver_outside(a, "receiver");
    CETTA_SCOPED_WORLD(transition);
    /* Relay modules are isolated by their public word tables. Other
     * libraries may import bare words, so they get distinct roots. */
    SymbolId member = language == CETTA_LANGUAGE_RELAY ? SYMBOL_ID_NONE : atom_symbol_current_id(name);
    CettaLibraryReceiver **slot = &host->receivers;
    while (*slot && ((*slot)->runtime.libraries.session.language_id != language ||
                     (*slot)->member != member))
        slot = &(*slot)->next;
    CettaLibraryReceiver *r = *slot;
    char path[PATH_MAX];
    if (!r && language != CETTA_LANGUAGE_RELAY) {
        int n = snprintf(path, sizeof path, "%s/lib/%s/receivers/%s.metta", host->root_dir,
                         cetta_language_canonical_name(language), atom_name_cstr(name));
        if (!host->root_dir[0] || n < 0 || (size_t)n >= sizeof path || access(path, R_OK))
            return receiver_outside(a, "receiver");
    }
    Arena scratch;
    if (!arena_try_init_detached(&scratch)) return cetta_call_interrupted();
    ReceiverTransfer send = {host->session.language_id, language, false};
    ReceiverTransfer receive = {language, host->session.language_id, false};
    Atom *input[] = {receiver_data_copy(&scratch, topic, &send),
                     receiver_data_copy(&scratch, message, &send)};
    CettaCallOutcome answer = cetta_call_interrupted();
    if (!input[0] || !input[1]) {
        if (send.refused) answer = receiver_outside(a, "data");
        arena_free(&scratch);
        return answer;
    }
    if (!r) r = receiver_new(host, language, member);
    if (!r) {
        arena_free(&scratch);
        return answer;
    }
    CettaRuntimeSession *runtime = &r->runtime;
    CettaRuntimeScope scope;
    CettaHeTypeTables *previous = r->he_types ? he_type_tables_exchange(r->he_types) : NULL;
    bool relay = language == CETTA_LANGUAGE_RELAY;
    cetta_runtime_session_enter(runtime, &scope, relay ? NULL : &r->reader.backend);
    bool loaded = *slot || ((relay || cetta_runtime_reader_prepare(&r->reader)) &&
                            receiver_load(r, &scratch, relay ? NULL : path));
    Atom *entry = !loaded ? NULL : relay ? relay_receiver_entry(r, &scratch, atom_name_cstr(name))
                                         : atom_symbol(&scratch, "receive");
    EvalOutcome result;
    eval_outcome_init(&result);
    if (entry) {
        CettaInvocation call = {.head = binding_value_from_atom(entry),
                                .supplied = {.atoms = input, .count = 2}};
        eval_top_with_registry_invocation_outcome(&runtime->space, &scratch,
            &r->persistent, &runtime->registry, &call, &result);
    }
    cetta_runtime_session_leave(&scope);
    if (r->he_types) he_type_tables_exchange(previous);
    answer = entry ? receiver_result(a, &result, &receive) : receiver_outside(a, "receiver");
    bool discard = !loaded || result.frontier;
    eval_outcome_free(&result);
    arena_free(&scratch);
    if (discard) {
        *slot = r->next;
        r->next = NULL;
        library_receivers_free(r);
    } else {
        *slot = r;
    }
    return answer;
}
