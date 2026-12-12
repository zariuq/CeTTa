#define _GNU_SOURCE
#include "source_compiler_module_v1.h"
#include "source_compiler_provider_v1.h"
#include "source_execution_provider_v2.h"
#include "source_input_view_v1.h"
#include "src/native_handle.h"
#include "src/eval.h"
#include "src/utf8.h"
#include "src/lang.h"
#include "src/library.h"
#include "module_package_v1.h"
#include "source_parser_plan_v1.h"
#include <dlfcn.h>
#include <errno.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

#define KIND "cetta.source-compiler.v1"
#define LANGUAGE_KIND "cetta.language.v1"
#define CURSOR_KIND "cetta.source-cursor.v1"
#define EXECUTION_KIND "cetta.source-execution.v1"

typedef struct {
    _Atomic size_t references;
    void *library;
    const CettaSourceCompilerProviderV1 *provider;
    const CettaRankedComparisonProviderV1 *ranked;
    const CettaRankedComparisonProviderV2 *measured;
    const CettaRankedNamedProviderV1 *named;
    const CettaRankedStreamProviderV1 *streams;
    const CettaRankedHeadProviderV1 *head;
    const CettaRankedConversionProviderV1 *conversion;
    const CettaSourceExecutionV1 *execution;
    const CettaSourceCallExecutionV1 *call_execution;
    const CettaSourceExecutionV2 *resumable;
    void *execution_session;
} Resource;

typedef struct {
    _Atomic size_t references;
    pthread_mutex_t lock;
    CettaSourceExecutionStatusV1 (*advance)(void *, uint64_t, uint64_t *, char **, size_t *);
    void (*close)(void *);
    void (*release_reply)(void *);
    Resource *compiler;
    void *run, *capture;
    bool call_execution;
} Execution;

typedef struct { Arena storage;Atom *components; } Language;
typedef struct { Arena *storage;Atom *state; } Cursor;
static void release_cursor(void *raw) {
    Cursor *cursor=raw;
    if(cursor->storage){arena_free(cursor->storage);free(cursor->storage);}
    free(cursor);
}
static void release_language(void *raw) {
    Language *language=raw;
    arena_free(&language->storage);free(language);
}

static void release(void *value) {
    Resource *r = value;
    if (!r || atomic_fetch_sub_explicit(&r->references, 1u, memory_order_acq_rel) != 1u)
        return;
    if (r->execution_session) r->resumable->close_session(r->execution_session);
    dlclose(r->library);
    free(r);
}

static Atom *failure(Arena *a, Atom *head, const char *message) {
    return atom_error(a, head, atom_string(a, message));
}

static bool text(Atom *value) {
    return value && value->kind == ATOM_GROUNDED && value->ground.gkind == GV_STRING;
}
static bool utf8_reply(const char *bytes,size_t length) {
    if(!bytes&&length)return false;
    for(size_t i=0;i<length;) {
        uint32_t scalar,width;
        if(!cetta_utf8_decode_one((const uint8_t *)bytes,length,i,&scalar,&width))return false;
        i+=width;
    }
    return true;
}

static bool execution_valid(const CettaSourceExecutionV1 *provider) {
    return provider && provider->abi_version == 1u && provider->observation && provider->start &&
        provider->advance && provider->close && provider->release_reply;
}

static const CettaSourceExecutionV1 *execution_extension(void *library) {
    CettaSourceExecutionEntryV1 entry;
    void *symbol = dlsym(library, "cetta_source_execution_v1");
    memcpy(&entry, &symbol, sizeof(entry));
    const CettaSourceExecutionV1 *provider = entry ? entry() : NULL;
    return execution_valid(provider) ? provider : NULL;
}

static const CettaSourceExecutionV2 *resumable_execution(void *library) {
    CettaSourceExecutionEntryV2 entry;
    void *symbol = dlsym(library, "cetta_source_execution_v2");
    memcpy(&entry, &symbol, sizeof(entry));
    const CettaSourceExecutionV2 *provider = entry ? entry() : NULL;
    return provider && provider->abi_version == 2u && execution_valid(provider->base) &&
        provider->create_session && provider->close_session && provider->start ? provider : NULL;
}

static const CettaSourceCallExecutionV1 *call_execution_extension(void *library) {
    CettaSourceCallExecutionEntryV1 entry;
    void *symbol = dlsym(library, "cetta_source_call_execution_v1");
    memcpy(&entry, &symbol, sizeof(entry));
    const CettaSourceCallExecutionV1 *provider = entry ? entry() : NULL;
    return provider && provider->abi_version == 1u && provider->start && provider->advance &&
        provider->close && provider->release_reply ? provider : NULL;
}

static void retain_compiler(const void *resource, void *receiver) {
    Resource *compiler = (Resource *)resource;
    if (atomic_load_explicit(&compiler->references, memory_order_relaxed) == SIZE_MAX) return;
    atomic_fetch_add_explicit(&compiler->references, 1u, memory_order_relaxed);
    *(Resource **)receiver = compiler;
}

static void finish_execution(Execution *execution) {
    if (execution->run) execution->close(execution->run);
    execution->run = NULL;
    cetta_source_input_view_release_v1(execution->capture);
    execution->capture = NULL;
    release(execution->compiler);
    execution->compiler = NULL;
}

static void release_execution(void *raw) {
    Execution *execution = raw;
    if (atomic_fetch_sub_explicit(&execution->references, 1u, memory_order_acq_rel) != 1u)
        return;
    finish_execution(execution);
    pthread_mutex_destroy(&execution->lock);
    free(execution);
}

static void retain_execution(const void *resource, void *receiver) {
    Execution *execution = (Execution *)resource;
    if (atomic_load_explicit(&execution->references, memory_order_relaxed) == SIZE_MAX) return;
    atomic_fetch_add_explicit(&execution->references, 1u, memory_order_relaxed);
    *(Execution **)receiver = execution;
}

static Execution *new_execution(Resource *compiler, void *capture) {
    Execution *execution = calloc(1u, sizeof(*execution));
    if (!execution) return NULL;
    if (pthread_mutex_init(&execution->lock, NULL) != 0) {
        free(execution);
        return NULL;
    }
    atomic_init(&execution->references, 1u);
    execution->compiler = compiler;
    execution->capture = capture;
    return execution;
}

static Atom *publish_execution(CettaLibraryContext *ctx, Arena *a, Atom *head,
                               Execution *execution, CettaSourceExecutionStatusV1 status) {
    if (status != CETTA_SOURCE_PAUSED_V1 || !execution->run) {
        release_execution(execution);
        return status == CETTA_SOURCE_DECLINED_V1 ? atom_symbol(a, "SourceExecutionDeclinedV1")
            : failure(a, head, "source execution preparation failed");
    }
    uint64_t id;
    if (!cetta_native_handle_alloc(ctx, EXECUTION_KIND, execution, release_execution, &id)) {
        release_execution(execution);
        return failure(a, head, "source execution publication failed");
    }
    Atom *owner = cetta_native_handle_owned_atom(ctx, a, EXECUTION_KIND, id);
    if (!owner) {
        cetta_native_handle_close(ctx, EXECUTION_KIND, id);
        return failure(a, head, "source execution owner allocation failed");
    }
    Atom *fields[] = {atom_symbol(a, "SourceExecutionStartedV1"), owner};
    return atom_expr(a, fields, 2u);
}

static Atom *start_execution(CettaLibraryContext *ctx, Arena *a, Atom *head,
                             Atom **args, uint32_t nargs) {
    if (nargs != 5u || !text(args[1]) || !text(args[3]) || !text(args[4]) ||
        strlen(args[3]->ground.sval) != atom_string_len(args[3]) ||
        strlen(args[4]->ground.sval) != atom_string_len(args[4]))
        return failure(a, head, "source execution expects a compiler, program, capture, namespace and observation");
    Resource *compiler = NULL;
    if (!cetta_native_handle_read_owned(ctx, args[0], KIND, retain_compiler, &compiler) ||
        !compiler)
        return failure(a, head, "expected a live source compiler");
    const CettaSourceExecutionV1 *provider = compiler->execution;
    if (!provider || strcmp(provider->observation, args[4]->ground.sval)) {
        release(compiler);
        return atom_symbol(a, "SourceExecutionDeclinedV1");
    }
    void *capture = cetta_source_input_view_retain_v1(ctx, args[2]);
    if (!capture) {
        release(compiler);
        return atom_symbol(a, "SourceExecutionDeclinedV1");
    }
    Execution *execution = new_execution(compiler, capture);
    if (!execution) {
        cetta_source_input_view_release_v1(capture);
        release(compiler);
        return failure(a, head, "source execution allocation failed");
    }
    execution->advance = provider->advance;
    execution->close = provider->close;
    execution->release_reply = provider->release_reply;
    const char *wire = args[1]->ground.sval;
    size_t length = atom_string_len(args[1]);
    const char *separator = args[3]->ground.sval;
    CettaSourceExecutionStatusV1 status = compiler->execution_session
        ? compiler->resumable->start(compiler->execution_session, wire, length, separator,
            &cetta_source_input_port_v2, capture, &execution->run)
        : provider->start(wire, length, separator, &cetta_source_input_port_v1,
            capture, &execution->run);
    return publish_execution(ctx, a, head, execution, status);
}

typedef struct {
    const char **strings;
    size_t *lengths;
    size_t count;
} SourceArguments;

static bool argument_cons(Atom *list) {
    return list && list->kind == ATOM_EXPR && list->expr.len == 3u &&
        atom_is_symbol(list->expr.elems[0], "LCons");
}

static void release_arguments(SourceArguments args) {
    free(args.strings);
    free(args.lengths);
}

static bool read_arguments(Atom *list, SourceArguments *args) {
    Atom *cell = list;
    size_t count = 0;
    while (argument_cons(cell)) {
        if (!text(cell->expr.elems[1]) || count == SIZE_MAX / sizeof(*args->strings) ||
            count == SIZE_MAX / sizeof(*args->lengths)) return false;
        ++count;
        cell = cell->expr.elems[2];
    }
    if (!atom_is_symbol(cell, "LNil")) return false;
    *args = (SourceArguments){.count = count};
    if (!count) return true;
    args->strings = malloc(count * sizeof(*args->strings));
    args->lengths = malloc(count * sizeof(*args->lengths));
    if (!args->strings || !args->lengths) {
        release_arguments(*args);
        return false;
    }
    for (size_t i = 0; i < count; ++i) {
        Atom *arg = list->expr.elems[1];
        args->strings[i] = arg->ground.sval;
        args->lengths[i] = atom_string_len(arg);
        list = list->expr.elems[2];
    }
    return true;
}

static Atom *start_call_execution(CettaLibraryContext *ctx, Arena *a, Atom *head,
                                  Atom **args, uint32_t nargs) {
    if (nargs != 3u || !text(args[1]) || strlen(args[1]->ground.sval) != atom_string_len(args[1]))
        return failure(a, head, "source call execution expects a compiler, operation and argument list");
    Resource *compiler = NULL;
    if (!cetta_native_handle_read_owned(ctx, args[0], KIND, retain_compiler, &compiler) || !compiler)
        return failure(a, head, "expected a live source compiler");
    const CettaSourceCallExecutionV1 *provider = compiler->call_execution;
    if (!provider) {
        release(compiler);
        return atom_symbol(a, "SourceExecutionDeclinedV1");
    }
    SourceArguments input;
    if (!read_arguments(args[2], &input)) {
        release(compiler);
        return failure(a, head, "source call arguments must be an LCons/LNil list of strings");
    }
    Execution *execution = new_execution(compiler, NULL);
    if (!execution) {
        release_arguments(input);
        release(compiler);
        return failure(a, head, "source call execution allocation failed");
    }
    execution->advance = provider->advance;
    execution->close = provider->close;
    execution->release_reply = provider->release_reply;
    CettaSourceExecutionStatusV1 status = provider->start(args[1]->ground.sval, input.strings,
        input.lengths, input.count, &execution->run);
    execution->call_execution = true;
    release_arguments(input);
    return publish_execution(ctx, a, head, execution, status);
}

static bool execution_budget(Atom *value, uint64_t *budget) {
    if (!value || value->kind != ATOM_GROUNDED) return false;
    if (value->ground.gkind == GV_INT && value->ground.ival >= 0) {
        *budget = (uint64_t)value->ground.ival;
        return true;
    }
    if (value->ground.gkind != GV_BIGINT) return false;
    const char *digits = atom_bigint_cstr(value);
    if (*digits < '0' || *digits > '9') return false;
    char *end;
    errno = 0;
    uint64_t parsed = strtoull(digits, &end, 10);
    if (*end) return false;
    *budget = errno == ERANGE || parsed > INT64_MAX ? INT64_MAX : parsed;
    return true;
}

static Atom *execution_pending(Arena *arena, uint64_t used) {
    Atom *fields[] = {atom_symbol(arena, "SourceExecutionPendingV1"), atom_int(arena, (int64_t)used)};
    return atom_expr(arena, fields, 2u);
}

static Atom *advance_execution(CettaLibraryContext *ctx, Arena *a, Atom *head,
                               Atom **args, uint32_t nargs) {
    uint64_t budget, used = 0u;
    Execution *execution = NULL;
    if (nargs != 2u || !execution_budget(args[1], &budget) ||
        !cetta_native_handle_read_owned(ctx, args[0], EXECUTION_KIND, retain_execution, &execution) ||
        !execution) return failure(a, head, "source execution expects a live run and natural allowance");
    if (pthread_mutex_trylock(&execution->lock) != 0) {
        release_execution(execution);
        return execution_pending(a, 0u);
    }
    Atom *result;
    if (!execution->run) {
        result = failure(a, head, "source execution already finished");
    } else {
        char *reply = NULL;
        size_t length = 0u;
        CettaSourceExecutionStatusV1 status = budget || execution->call_execution
            ? execution->advance(execution->run, budget, &used, &reply, &length)
            : CETTA_SOURCE_PAUSED_V1;
        bool text_reply = reply && utf8_reply(reply, length);
        bool paused = status == CETTA_SOURCE_PAUSED_V1 && used == budget &&
            (!reply || (execution->call_execution && text_reply));
        if (paused && !reply) {
            result = execution_pending(a, used);
        } else if (paused || (status == CETTA_SOURCE_DONE_V1 && used <= budget && text_reply)) {
            const char *tag = paused ? "SourceExecutionPublicationV1" : "SourceExecutionDoneV1";
            Atom *fields[] = {atom_symbol(a, tag), atom_int(a, (int64_t)used), atom_string_n(a, reply, length)};
            result = atom_expr(a, fields, 3u);
        } else {
            result = failure(a, head, "source execution unavailable or invalid reply");
        }
        if (reply) execution->release_reply(reply);
        if (!paused) finish_execution(execution);
    }
    pthread_mutex_unlock(&execution->lock);
    release_execution(execution);
    return result;
}

static const CettaRankedComparisonProviderV1 *ranked_extension(void *library) {
    CettaRankedComparisonEntryV1 entry;
    void *symbol = dlsym(library, "cetta_ranked_comparison_v1");
    memcpy(&entry, &symbol, sizeof(entry));
    const CettaRankedComparisonProviderV1 *provider = entry ? entry() : NULL;
    return provider && provider->abi_version == 1u && provider->observe && provider->release
        ? provider : NULL;
}

static void copy_ranked(const void *resource, void *out) {
    *(const CettaRankedComparisonProviderV1 **)out = ((const Resource *)resource)->ranked;
}

static const CettaRankedComparisonProviderV2 *measured_extension(void *library) {
    CettaRankedComparisonEntryV2 entry;
    void *symbol = dlsym(library, "cetta_ranked_comparison_v2");
    memcpy(&entry, &symbol, sizeof(entry));
    const CettaRankedComparisonProviderV2 *provider = entry ? entry() : NULL;
    return provider && provider->abi_version == 2u && provider->observe && provider->release
        ? provider : NULL;
}

static void copy_measured(const void *resource, void *out) {
    *(const CettaRankedComparisonProviderV2 **)out = ((const Resource *)resource)->measured;
}

static bool named_extension(void *library, const CettaRankedNamedProviderV1 **out) {
    CettaRankedNamedEntryV1 entry;
    void *symbol = dlsym(library, "cetta_ranked_named_v1");
    *out = NULL;
    if (!symbol) return true;
    memcpy(&entry, &symbol, sizeof(entry));
    const CettaRankedNamedProviderV1 *provider = entry();
    if (!provider || provider->abi_version != 1u || !provider->compare || !provider->release) return false;
    *out = provider;
    return true;
}

static void copy_named(const void *resource, void *out) {
    *(const CettaRankedNamedProviderV1 **)out = ((const Resource *)resource)->named;
}

static bool stream_extension(void *library, const CettaRankedStreamProviderV1 **out) {
    CettaRankedStreamEntryV1 entry;
    void *symbol = dlsym(library, "cetta_ranked_stream_v1");
    *out = NULL;
    if (!symbol) return true;
    memcpy(&entry, &symbol, sizeof(entry));
    const CettaRankedStreamProviderV1 *provider = entry();
    if (!provider || provider->abi_version != 1u || (!provider->head && !provider->conversion)) return false;
    *out = provider;
    return true;
}

static void copy_streams(const void *resource, void *out) {
    *(const CettaRankedStreamProviderV1 **)out = ((const Resource *)resource)->streams;
}

static const CettaRankedHeadProviderV1 *head_extension(void *library) {
    CettaRankedHeadEntryV1 entry;
    void *symbol = dlsym(library, "cetta_ranked_head_v1");
    memcpy(&entry, &symbol, sizeof(entry));
    const CettaRankedHeadProviderV1 *provider = entry ? entry() : NULL;
    return provider && provider->abi_version == 1u && provider->observe ? provider : NULL;
}

static void copy_head(const void *resource, void *out) {
    *(const CettaRankedHeadProviderV1 **)out = ((const Resource *)resource)->head;
}

static const CettaRankedConversionProviderV1 *conversion_extension(void *library) {
    CettaRankedConversionEntryV1 entry;
    void *symbol = dlsym(library, "cetta_ranked_conversion_v1");
    memcpy(&entry, &symbol, sizeof(entry));
    const CettaRankedConversionProviderV1 *provider = entry ? entry() : NULL;
    return provider && provider->abi_version == 1u && provider->observe ? provider : NULL;
}

static void copy_conversion(const void *resource, void *out) {
    *(const CettaRankedConversionProviderV1 **)out = ((const Resource *)resource)->conversion;
}

const CettaRankedComparisonProviderV1 *cetta_source_compiler_ranked_comparison_v1(
        struct CettaLibraryContext *ctx, Atom *owner) {
    const CettaRankedComparisonProviderV1 *provider = NULL;
    /* A close retires the handle; RTLD_NODELETE retains the copied entry. */
    cetta_native_handle_read_owned(ctx, owner, KIND, copy_ranked, &provider);
    return provider;
}

const CettaRankedComparisonProviderV2 *cetta_source_compiler_ranked_comparison_v2(
        struct CettaLibraryContext *ctx, Atom *owner) {
    const CettaRankedComparisonProviderV2 *provider = NULL;
    cetta_native_handle_read_owned(ctx, owner, KIND, copy_measured, &provider);
    return provider;
}

const CettaRankedNamedProviderV1 *cetta_source_compiler_ranked_named_v1(
        struct CettaLibraryContext *ctx, Atom *owner) {
    const CettaRankedNamedProviderV1 *provider = NULL;
    cetta_native_handle_read_owned(ctx, owner, KIND, copy_named, &provider);
    return provider;
}

const CettaRankedStreamProviderV1 *cetta_source_compiler_ranked_stream_v1(
        struct CettaLibraryContext *ctx, Atom *owner) {
    const CettaRankedStreamProviderV1 *provider = NULL;
    cetta_native_handle_read_owned(ctx, owner, KIND, copy_streams, &provider);
    return provider;
}

const CettaRankedHeadProviderV1 *cetta_source_compiler_ranked_head_v1(
        struct CettaLibraryContext *ctx, Atom *owner) {
    const CettaRankedHeadProviderV1 *provider = NULL;
    cetta_native_handle_read_owned(ctx, owner, KIND, copy_head, &provider);
    return provider;
}

const CettaRankedConversionProviderV1 *cetta_source_compiler_ranked_conversion_v1(
        struct CettaLibraryContext *ctx, Atom *owner) {
    const CettaRankedConversionProviderV1 *provider = NULL;
    cetta_native_handle_read_owned(ctx, owner, KIND, copy_conversion, &provider);
    return provider;
}

Atom *cetta_source_compiler_dispatch_v1(struct CettaLibraryContext *ctx, Arena *a,
                                       Atom *head, Atom **args, uint32_t nargs) {
    if (atom_is_symbol(head, "__cetta_lib_source_execution_start_v1"))
        return start_execution(ctx, a, head, args, nargs);
    if (atom_is_symbol(head, "__cetta_lib_source_execution_call_v1"))
        return start_call_execution(ctx, a, head, args, nargs);
    if (atom_is_symbol(head, "__cetta_lib_source_execution_advance_v1"))
        return advance_execution(ctx, a, head, args, nargs);
    if(atom_is_symbol(head,"__cetta_lib_source_cursor_new_v1")) {
        if(nargs!=1u)return failure(a,head,"source cursor expects one state value");
        Cursor *cursor=calloc(1,sizeof(*cursor));
        if(!cursor)return failure(a,head,"source cursor allocation failed");
        cursor->storage=malloc(sizeof(*cursor->storage));
        if(!cursor->storage){free(cursor);return failure(a,head,"source cursor allocation failed");}
        arena_init(cursor->storage);
        cursor->state=atom_deep_copy(cursor->storage,args[0]);
        uint64_t id;
        if(!cursor->state||!cetta_native_handle_alloc(ctx,CURSOR_KIND,cursor,release_cursor,&id)) {
            release_cursor(cursor);return failure(a,head,"source cursor publication failed");
        }
        Atom *owner=cetta_native_handle_owned_atom(ctx,a,CURSOR_KIND,id);
        if(!owner){cetta_native_handle_close(ctx,CURSOR_KIND,id);return failure(a,head,"source cursor owner allocation failed");}
        return owner;
    }
    if(atom_is_symbol(head,"__cetta_lib_source_cursor_state_v1")) {
        Cursor *cursor=nargs==1u?cetta_native_handle_get_owned(ctx,args[0],CURSOR_KIND):NULL;
        if(!cursor)return failure(a,head,"expected a live source cursor");
        return atom_deep_copy(a,cursor->state);
    }
    if(atom_is_symbol(head,"__cetta_lib_source_cursor_replace_v1")) {
        Cursor *cursor=nargs==2u?cetta_native_handle_get_owned(ctx,args[0],CURSOR_KIND):NULL;
        if(!cursor)return failure(a,head,"expected a live source cursor and replacement value");
        Arena *next=malloc(sizeof(*next));
        if(!next)return failure(a,head,"source cursor replacement failed");
        arena_init(next);
        Atom *state=atom_deep_copy(next,args[1]);
        if(!state){arena_free(next);free(next);return failure(a,head,"source cursor replacement failed");}
        /* Copies handed to callers have their own arena. Install a complete
         * replacement before releasing the previous retained state. */
        Arena *previous=cursor->storage;cursor->storage=next;cursor->state=state;
        arena_free(previous);free(previous);
        return atom_bool(a,true);
    }
    if(atom_is_symbol(head,"__cetta_lib_source_execution_language_v1")&&nargs==1u)
        return atom_string(a,cetta_language_canonical_name(eval_current_language_id()));
    if(atom_is_symbol(head,"__cetta_lib_source_execution_profile_v1")&&nargs==1u)
        return atom_string(a,ctx->session.profile?ctx->session.profile->name:"default");
    if(atom_is_symbol(head,"__cetta_lib_source_language_components_v1")) {
        Language *language=nargs==1u?cetta_native_handle_get_owned(ctx,args[0],LANGUAGE_KIND):NULL;
        if(!language)return failure(a,head,"expected a live bound language value");
        return atom_deep_copy(a,language->components);
    }
    if(atom_is_symbol(head,"__cetta_lib_source_language_bind_v1")) {
        Resource *compiler=nargs==5u?cetta_native_handle_get_owned(ctx,args[2],KIND):NULL;
        if(!compiler)return failure(a,head,"language binding requires an owned compiler");
        static const char *keys[]={"syntax","core","parserPlan","execution","compiler"};
        Atom *specs[5];const char *texts[5];size_t lengths[5];
        for(size_t i=0;i<5u;i++) {
            Atom *export=cetta_module_package_export_v1(a,args[0],atom_string(a,keys[i]));
            if(!export||export->kind!=ATOM_EXPR||export->expr.len!=3u||
                !atom_is_symbol(export->expr.elems[0],"ModuleExportV1"))
                return failure(a,head,"language component is unavailable");
            specs[i]=export->expr.elems[2];
            texts[i]=atom_to_parseable_string(a,specs[i]);
            if(!texts[i])return failure(a,head,"language component has no data representation");
            lengths[i]=strlen(texts[i]);
        }
        if(!atom_eq(specs[3],args[4])||!atom_eq(specs[4],args[3])||
            !cetta_source_parser_plan_matches_v1(ctx,args[1],specs[2]))
            return failure(a,head,"language handles do not realize the declared components");
        char *receipt=NULL;size_t length=0;
        int ok=compiler->provider->call("admit",texts,lengths,5u,&receipt,&length);
        static const char accepted[]="SourceBindingAcceptedV1";
        bool admitted=ok&&receipt&&length==sizeof(accepted)-1u&&!memcmp(receipt,accepted,length);
        Atom *reason=receipt&&utf8_reply(receipt,length)?atom_string_n(a,receipt,length):
            atom_string(a,"compiler supplies no valid component binding");
        if(receipt)compiler->provider->release(receipt);
        if(!admitted) {
            Atom *fields[]={atom_symbol(a,"SourceBindingRefusedV1"),reason};
            return atom_expr(a,fields,2u);
        }
        Language *language=calloc(1,sizeof(*language));
        if(!language)return failure(a,head,"language binding allocation failed");
        arena_init(&language->storage);
        Atom *fields[]={atom_symbol(a,"LangComponentsV1"),args[0],args[1],args[2],args[3],args[4]};
        language->components=atom_deep_copy(&language->storage,atom_expr(a,fields,6u));
        uint64_t id;
        if(!language->components||!cetta_native_handle_alloc(ctx,LANGUAGE_KIND,language,release_language,&id)) {
            release_language(language);return failure(a,head,"language binding publication failed");
        }
        Atom *owner=cetta_native_handle_owned_atom(ctx,a,LANGUAGE_KIND,id);
        if(!owner){cetta_native_handle_close(ctx,LANGUAGE_KIND,id);return failure(a,head,"language owner allocation failed");}
        return owner;
    }
    if (atom_is_symbol(head, "__cetta_lib_source_host_value_v1")) {
        bool valid=false;
        if(nargs==2u&&text(args[0])&&args[1]&&args[1]->kind==ATOM_GROUNDED) {
            Atom *v=args[1];const char *kind=args[0]->ground.sval;
            if(!strcmp(kind,"string"))valid=v->ground.gkind==GV_STRING;
            if(!strcmp(kind,"number")||!strcmp(kind,"unsigned")) {
                valid=v->ground.gkind==GV_INT||v->ground.gkind==GV_BIGINT;
                if(valid&&!strcmp(kind,"unsigned"))
                    valid=v->ground.gkind==GV_INT?v->ground.ival>=0:atom_bigint_cstr(v)[0]!='-';
            }
        }
        return atom_bool(a,valid);
    }
    if (atom_is_symbol(head, "__cetta_lib_source_natural_v1")) {
        bool valid = nargs == 1u && args[0] && args[0]->kind == ATOM_GROUNDED &&
            ((args[0]->ground.gkind == GV_INT && args[0]->ground.ival >= 0) ||
             (args[0]->ground.gkind == GV_BIGINT && atom_bigint_cstr(args[0])[0] != '-'));
        return atom_bool(a, valid);
    }
    if (atom_is_symbol(head, "__cetta_lib_source_compiler_open_v1")) {
        if (nargs != 1u || !text(args[0]) || strlen(args[0]->ground.sval) != atom_string_len(args[0]))
            return failure(a, head, "source compiler load expects a file path");
        /* Compiled modules can retain process-global initialized constants.
         * Pin code until process exit; closing releases the owning handle,
         * without promising to unload those module globals. */
        void *library = dlopen(args[0]->ground.sval, RTLD_NOW | RTLD_LOCAL | RTLD_NODELETE);
        if (!library) return failure(a, head, dlerror());
        CettaSourceCompilerEntryV1 entry;
        void *symbol = dlsym(library, "cetta_source_compiler_v1");
        memcpy(&entry, &symbol, sizeof(entry));
        const CettaSourceCompilerProviderV1 *provider = entry ? entry() : NULL;
        if (!provider || provider->abi_version != 1u || !provider->name || !provider->call || !provider->release) {
            dlclose(library);
            return failure(a, head, "file does not supply a source compiler v1 provider");
        }
        const CettaRankedNamedProviderV1 *named;
        if (!named_extension(library, &named)) {
            dlclose(library);
            return failure(a, head, "file supplies an invalid named ranked provider");
        }
        const CettaRankedStreamProviderV1 *streams;
        if (!stream_extension(library, &streams) || (streams && !named)) {
            dlclose(library);
            return failure(a, head, "file supplies an invalid ranked stream provider");
        }
        Resource *resource = malloc(sizeof(*resource));
        if (!resource) { dlclose(library); return failure(a, head, "source compiler allocation failed"); }
        *resource = (Resource){.library = library, .provider = provider,
            .ranked = ranked_extension(library), .measured = measured_extension(library),
            .named = named, .streams = streams,
            .head = head_extension(library), .conversion = conversion_extension(library),
            .resumable = resumable_execution(library), .call_execution = call_execution_extension(library)};
        atomic_init(&resource->references, 1u);
        if (resource->resumable) {
            resource->execution = resource->resumable->base;
            resource->execution_session = resource->resumable->create_session();
        } else resource->execution = execution_extension(library);
        uint64_t id;
        if (!cetta_native_handle_alloc(ctx, KIND, resource, release, &id)) {
            release(resource); return failure(a, head, "source compiler handle allocation failed");
        }
        Atom *value = cetta_native_handle_owned_atom(ctx, a, KIND, id);
        if (!value) { cetta_native_handle_close(ctx, KIND, id); return failure(a, head, "source compiler owner allocation failed"); }
        return value;
    }
    if (atom_is_symbol(head, "__cetta_lib_source_compiler_close_v1")) {
        uint64_t id;
        if (nargs != 1u || !cetta_native_handle_get_owned(ctx, args[0], KIND) ||
            !cetta_native_handle_arg(args[0], KIND, &id))
            return failure(a, head, "source compiler close expects a live owning handle");
        return atom_bool(a, cetta_native_handle_close(ctx, KIND, id));
    }
    if (!atom_is_symbol(head, "__cetta_lib_source_compiler_call_v1")) return NULL;
    Resource *resource = nargs == 3u ? cetta_native_handle_get_owned(ctx, args[0], KIND) : NULL;
    if (!resource || !text(args[1]) || strlen(args[1]->ground.sval) != atom_string_len(args[1]))
        return failure(a, head, "source compiler call expects a live compiler, operation and argument list");
    SourceArguments arguments;
    if (!read_arguments(args[2], &arguments))
        return failure(a, head, "source compiler arguments must be an LCons/LNil list of strings");
    char *response = NULL;
    size_t length = 0;
    int completed = resource->provider->call(args[1]->ground.sval, arguments.strings, arguments.lengths,
                                             arguments.count, &response, &length);
    release_arguments(arguments);
    if (!completed || !response) {
        if(response)resource->provider->release(response);
        return failure(a, head, "source compiler operation did not return a value");
    }
    if(!utf8_reply(response,length)) {
        resource->provider->release(response);
        return failure(a,head,"source compiler returned malformed UTF-8");
    }
    Atom *value = atom_string_n(a, response, length);
    resource->provider->release(response);
    return value;
}
