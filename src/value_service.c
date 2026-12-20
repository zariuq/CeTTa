#define _GNU_SOURCE
#include "value_service.h"
#include "atom_wire.h"
#include "eval.h"
#include "ipc_client.h"
#include "native_handle.h"
#include "native_disk_store.h"
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/random.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

typedef struct { unsigned char *data;size_t size; } Buffer;
typedef struct {
    int fd;uid_t uid;bool readonly;size_t client_limit;
    unsigned char header[8];size_t header_read,input_read,sent;
    Buffer input,output,last_request,last_reply;
    Arena cache;Atom *last_id;uint64_t deadline;
} Connection;
typedef struct { bool live,value;size_t client;Arena arena;Atom *handle;char kind[128],token[64];uint64_t id; } Resource;
typedef struct { Atom *operation;const char *entry;bool write; } Route;
typedef struct {
    CettaLibraryContext *context;Space *program;Registry *registry;Arena *permanent;
    Arena configuration;Atom *data;const char *path;
    Route *routes;size_t route_count,client_count,resource_count,frame,owned_limit;
    uint64_t idle,session_idle,next_resource;int fuel;char boot[33];
    Connection *clients;Resource *resources;
    const char *evaluation_failure;
    Arena maintenance[2];unsigned maintenance_arena;
    Atom *maintenance_state,*maintenance_initial,*maintenance_status;
    const char *maintenance_entry,*maintenance_failure;
    uint64_t maintenance_work,maintenance_steps,closing_deadline;
    bool maintenance_dirty,maintenance_more,maintenance_cancelled,closing;
} Host;
static volatile sig_atomic_t stopping;
static void stop(int signal_number) { (void)signal_number;stopping=1; }
static uint64_t now_ms(void) { struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return (uint64_t)t.tv_sec*1000+t.tv_nsec/1000000; }
static uint64_t deadline_after(uint64_t milliseconds) {
    uint64_t now=now_ms();return milliseconds>UINT64_MAX-now ? UINT64_MAX : now+milliseconds;
}
static uint64_t session_deadline(const Host *host) {return host->session_idle ? deadline_after(host->session_idle) : UINT64_MAX;}
static void clear(Buffer *buffer) { free(buffer->data);*buffer=(Buffer){0}; }
static bool copy(Buffer *out,Buffer source) {
    out->data=malloc(source.size ? source.size : 1);
    if (!out->data) return false;
    memcpy(out->data,source.data,source.size);out->size=source.size;return true;
}
static bool tagged(Atom *a,const char *name,size_t count) { return a && a->kind==ATOM_EXPR && a->expr.len==count && atom_is_symbol(a->expr.elems[0],name); }
static const char *text(Atom *a) { return a && a->kind==ATOM_GROUNDED && a->ground.gkind==GV_STRING && !memchr(a->ground.sval,0,atom_string_len(a)) ? a->ground.sval : NULL; }
static bool natural(Atom *a,uint64_t *value) { if (!a || a->kind!=ATOM_GROUNDED || a->ground.gkind!=GV_INT || a->ground.ival<0) return false;*value=(uint64_t)a->ground.ival;return true; }
static Atom *failure(Arena *a,bool ran,const char *reason) { return atom_expr2(a,atom_symbol(a,ran ? "ServiceFailedV1" : "ServiceRefusedV1"),atom_symbol(a,reason)); }
static Atom *reply(Arena *a,Atom *id,bool ok,Atom *value) { return atom_expr(a,(Atom *[]){atom_symbol(a,"reply"),id,atom_symbol(a,ok ? "ok" : "error"),value},4); }
static bool encode(size_t limit,Atom *atom,Buffer *out) { return cetta_atom_wire_encode_bounded(atom,limit,&out->data,&out->size)==ATOM_WIRE_OK; }
static const char *incomplete_reason(CettaEvalCompletion completion) {
    switch (completion) {
    case CETTA_EVAL_INCOMPLETE_FUEL: return "handler-fuel";
    case CETTA_EVAL_INCOMPLETE_CANCELLED: return "handler-cancelled";
    case CETTA_EVAL_INCOMPLETE_STACK: return "handler-stack";
    case CETTA_EVAL_INCOMPLETE_CAPACITY: return "handler-capacity";
    case CETTA_EVAL_INCOMPLETE_INVALIDATED: return "handler-invalidated";
    case CETTA_EVAL_INCOMPLETE_HOST_FAILURE: return "handler-host-failure";
    case CETTA_EVAL_INCOMPLETE_EFFECT_DENIED: return "handler-effect-denied";
    case CETTA_EVAL_INCOMPLETE_PAUSED: return "handler-paused";
    default: return "handler-incomplete";
    }
}

static Atom *evaluate(Host *host,Arena *arena,const char *entry,Atom *input) {
    Atom *name=atom_symbol(arena,entry);
    Atom *call=input ? atom_expr2(arena,name,atom_expr2(arena,atom_symbol(arena,"quote"),input)) : atom_expr(arena,&name,1);
    EvalOutcome outcome;eval_outcome_init(&outcome);
    int previous=host->context->session.options.fuel_limit;
    host->context->session.options.fuel_limit=host->fuel;
    eval_top_with_registry_outcome(host->program,arena,host->permanent,host->registry,call,&outcome,NULL,NULL);
    host->context->session.options.fuel_limit=previous;
    Atom *result=outcome.completion==CETTA_EVAL_COMPLETE && !outcome.petta_raised_error && outcome.results.len==1 && !atom_is_error(outcome.results.items[0])
        ? atom_deep_copy(arena,outcome.results.items[0]) : NULL;
    host->evaluation_failure=outcome.completion!=CETTA_EVAL_COMPLETE ? incomplete_reason(outcome.completion)
        : outcome.petta_raised_error ? "handler-raised-error"
        : outcome.results.len!=1 ? "handler-nonsingle-result"
        : !result ? "handler-error" : NULL;
    eval_outcome_free(&outcome);eval_release_temporary_spaces();eval_reset_form_gc_survivor();return result;
}
static bool handle_info(Host *host,Atom *handle,char kind[128],uint64_t *id,CettaNativeHandleUse *use) {
    if (!tagged(handle,"NativeHandle",3)) return false;
    const char *name=text(handle->expr.elems[1]);
    if (!name || strlen(name)>=128 || !cetta_native_handle_arg(handle,name,id) ||
        !cetta_native_handle_acquire_owned(host->context,name,handle,CETTA_NATIVE_HANDLE_USE_EXCLUSIVE,use)) return false;
    strcpy(kind,name);return true;
}
static void resource_close(Host *host,Resource *resource) {
    if (!resource->live) return;
    /* Value states move their arena-backed holders into the successor. Their
     * retirement drops those holders rather than revoking a moved alias. */
    if (!resource->value) cetta_native_handle_close(host->context,resource->kind,resource->id);
    arena_free(&resource->arena);memset(resource,0,sizeof(*resource));
}
static Resource *resource_find(Host *host,size_t client,Atom *token) {
    const char *name=text(token);if (!name) return NULL;
    for (size_t i=0;i<host->resource_count;i++) if (host->resources[i].live && host->resources[i].client==client && !strcmp(host->resources[i].token,name)) return &host->resources[i];
    return NULL;
}
static bool owned_handle_leaf(Atom *value) {
    return tagged(value,"NativeHandle",3) &&
        (value->expr.elems[2]->structural_facts & ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID);
}
static bool contains_handle(Atom *value,const char *kind,uint64_t id,unsigned depth) {
    if (!value || depth>CETTA_ATOM_WIRE_DEPTH) return false;
    uint64_t present;
    if (owned_handle_leaf(value)) return cetta_native_handle_arg(value,kind,&present) && present==id;
    if (value->kind==ATOM_EXPR) for (size_t i=0;i<value->expr.len;i++)
        if (contains_handle(value->expr.elems[i],kind,id,depth+1)) return true;
    return false;
}
static Resource *handle_owner(Host *host,const char *kind,uint64_t id) {
    for (size_t i=0;i<host->resource_count;i++) {
        Resource *r=&host->resources[i];
        if (r->live && (r->value ? contains_handle(r->handle,kind,id,0)
                                : r->id==id && !strcmp(r->kind,kind))) return r;
    }
    return NULL;
}
/* State is portable syntax with owned native handles as opaque leaves. Check
 * those leaves in this registry, and reject untracked heap/evaluator values.
 * The portable shadow erases handles only for shape/size validation; it never
 * becomes an executable state or transferable capability. */
static Atom *state_shadow(Host *host,Arena *arena,Atom *value,unsigned depth,size_t *nodes,bool fresh,const char **failure) {
    if (!value) { *failure="state-format";return NULL; }
    if (depth>CETTA_ATOM_WIRE_DEPTH || ++*nodes>CETTA_ATOM_WIRE_NODES) { *failure="state-limit";return NULL; }
    if (owned_handle_leaf(value)) {
        char kind[128];uint64_t id;CettaNativeHandleUse use={0};
        if (!handle_info(host,value,kind,&id,&use)) { *failure="state-unowned-handle";return NULL; }
        bool valid=!fresh || !handle_owner(host,kind,id);
        cetta_native_handle_use_release(&use);
        if (!valid) { *failure="state-already-owned";return NULL; }
        return atom_symbol(arena,"ServiceOpaqueV1");
    }
    if (value->kind!=ATOM_EXPR) return value;
    if (value->expr.len>CETTA_ATOM_WIRE_NODES-*nodes) { *failure="state-limit";return NULL; }
    Atom **items=arena_alloc(arena,value->expr.len*sizeof(*items));
    if (value->expr.len && !items) return NULL;
    for (size_t i=0;i<value->expr.len;i++) {
        items[i]=state_shadow(host,arena,value->expr.elems[i],depth+1,nodes,fresh,failure);
        if (!items[i]) return NULL;
    }
    return atom_expr(arena,items,value->expr.len);
}
static const char *state_failure(Host *host,Atom *value,bool fresh) {
    Arena shape;arena_init_detached(&shape);size_t nodes=0;Buffer bytes={0};
    const char *failure=NULL;Atom *shadow=state_shadow(host,&shape,value,0,&nodes,fresh,&failure);
    CettaAtomWireStatus status=shadow ? cetta_atom_wire_encode_bounded(shadow,cetta_library_value_byte_limit(host->context),&bytes.data,&bytes.size) : ATOM_WIRE_NOMEM;
    if (!failure && status!=ATOM_WIRE_OK) failure=status==ATOM_WIRE_NOMEM ? "state-capacity"
        : status==ATOM_WIRE_LIMIT ? "state-limit" : "state-format";
    clear(&bytes);arena_free(&shape);return failure;
}
static bool resources_fit(Host *host) {
    CettaStorageCensus census={0};bool ready=true;
    if (host->maintenance_state) {
        ready=!state_failure(host,host->maintenance_state,false);
        if (ready) arena_storage_census(&host->maintenance[host->maintenance_arena],&census);
    }
    for (size_t i=0;ready && i<host->resource_count;i++) if (host->resources[i].live) {
        Resource *r=&host->resources[i];CettaNativeHandleUse use={0};
        if (r->value) {
            ready=!state_failure(host,r->handle,false);
            if (ready) arena_storage_census(&r->arena,&census);
        } else {
            ready=cetta_native_handle_acquire_owned(host->context,r->kind,r->handle,CETTA_NATIVE_HANDLE_USE_EXCLUSIVE,&use);
            if (ready) cetta_native_handle_use_storage(&use,&census);
            cetta_native_handle_use_release(&use);
        }
    }
    cetta_storage_finish(&census);ready=ready && !census.incomplete && !census.overflow && !census.invalidated && census.bytes<=host->owned_limit;
    cetta_storage_census_free(&census);return ready;
}
static Atom *maintenance_info(Host *host,Arena *a) {
    const char *phase=!host->maintenance_entry ? "unconfigured" : host->maintenance_cancelled ? "cancelled" : host->maintenance_failure ? "failed"
        : host->maintenance_more || host->maintenance_dirty ? "scheduled" : "idle";
    return atom_expr(a,(Atom *[]){atom_symbol(a,"ServiceMaintenanceInfoV1"),atom_symbol(a,phase),
        atom_int(a,host->maintenance_steps>INT64_MAX ? INT64_MAX : (int64_t)host->maintenance_steps),
        host->maintenance_status ? atom_deep_copy(a,host->maintenance_status)
            : host->maintenance_failure ? atom_symbol(a,host->maintenance_failure) : atom_symbol(a,"NoMaintenanceStatusV1")},4);
}
/* An owner whose last publication outcome is uncertain is write-poisoned
 * until the store is reopened. A service keeps its owners for its whole life
 * and its clients cannot recover them, so it fails closed: it reads nothing
 * more, sends the replies already queued (an uncertain answer among them),
 * and ends with EX_TEMPFAIL for its supervisor to start it on the store as
 * published on disk. Clients retry by request id, which a receipt answers. */
enum { UNCERTAIN_EXIT=75, CLOSING_MS=2000 };
static void check_publication(Host *host) {
    if (host->closing || !cetta_disk_store_uncertain_owners()) return;
    host->closing=true;host->closing_deadline=deadline_after(CLOSING_MS);
    fputs("value service: a store publication outcome is uncertain; stopping so the store reopens\n",stderr);
}
static bool closed(Host *host) {
    if (!host->closing) return false;
    if (now_ms()>=host->closing_deadline) return true;
    for (size_t i=0;i<host->client_count;i++) if (host->clients[i].fd>=0 && host->clients[i].output.data) return false;
    return true;
}
static void maintenance_step(Host *host) {
    if (!host->maintenance_entry || (!host->maintenance_dirty && !host->maintenance_more)) return;
    host->maintenance_dirty=false;
    unsigned selected=host->maintenance_arena^1u;
    Arena *next=&host->maintenance[selected];arena_free(next);arena_init_detached(next);
    Arena invocation;arena_init_detached(&invocation);
    Atom *state=host->maintenance_state ? host->maintenance_state : host->maintenance_initial;
    Atom *input=atom_expr(&invocation,(Atom *[]){atom_symbol(&invocation,"ServiceMaintenanceCallV1"),host->data,state,
        atom_int(&invocation,(int64_t)host->maintenance_work)},4);
    Atom *result=evaluate(host,&invocation,host->maintenance_entry,input);
    const char *failure=result ? NULL : host->evaluation_failure;
    bool more=tagged(result,"ServiceMaintenanceMoreV1",3);
    bool stopped=tagged(result,"ServiceMaintenanceStoppedV1",3);
    if (result && !more && !stopped && !tagged(result,"ServiceMaintenanceIdleV1",3)) failure="maintenance-result";
    if (!failure) failure=state_failure(host,result->expr.elems[1],false);
    if (!failure) {
        Buffer encoded={0};
        if (!encode(host->frame,result->expr.elems[2],&encoded)) failure="maintenance-status";
        clear(&encoded);
    }
    Atom *successor=NULL,*status=NULL;
    if (!failure) {
        successor=atom_deep_copy(next,result->expr.elems[1]);status=atom_deep_copy(next,result->expr.elems[2]);
        if (!successor || !status) failure="maintenance-capacity";
    }
    if (host->maintenance_steps<UINT64_MAX) ++host->maintenance_steps;
    /* Keep the new holders before retiring the predecessor. Maintenance is
     * outside request acknowledgement and never revises its saved reply. */
    if (!failure) {
        arena_free(&host->maintenance[host->maintenance_arena]);host->maintenance_arena=selected;
        host->maintenance_state=successor;host->maintenance_status=status;
        host->maintenance_more=more;host->maintenance_failure=stopped ? "maintenance-refused" : NULL;
        if (!resources_fit(host)) failure="maintenance-budget";
    }
    if (failure) {
        arena_free(&host->maintenance[host->maintenance_arena]);arena_init_detached(&host->maintenance[host->maintenance_arena]);
        host->maintenance_state=host->maintenance_status=NULL;host->maintenance_more=false;host->maintenance_failure=failure;
        fprintf(stderr,"value service: maintenance stopped: %s\n",failure);
    }
    if (failure) {arena_free(next);arena_init_detached(next);}
    arena_free(&invocation);
}
static void connection_close(Host *host,size_t index) {
    Connection *c=&host->clients[index];
    for (size_t i=0;host->resources && i<host->resource_count;i++) if (host->resources[i].live && host->resources[i].client==index) resource_close(host,&host->resources[i]);
    if (c->fd>=0) close(c->fd);
    clear(&c->input);clear(&c->output);clear(&c->last_request);clear(&c->last_reply);arena_free(&c->cache);
    *c=(Connection){.fd=-1};
}
static bool queue(Host *host,Connection *c,Buffer body) {
    if (body.size>host->frame || body.size>SIZE_MAX-8) return false;
    c->output.data=malloc(body.size+8);if (!c->output.data) return false;
    c->output.size=body.size+8;c->sent=0;
    if (!cetta_ipc_csp_header(c->output.data,body.size)) { clear(&c->output);return false; }
    memcpy(c->output.data+8,body.data,body.size);c->deadline=deadline_after(host->idle);return true;
}
static Route *route_find(Host *host,Atom *operation) {
    for (size_t i=0;i<host->route_count;i++) if (atom_eq(host->routes[i].operation,operation)) return &host->routes[i];
    return NULL;
}
static Atom *keep(Host *host,size_t client,Arena *arena,Atom *result,Resource **added) {
    Atom *handle=result->expr.elems[1],*metadata=result->expr.elems[2];char kind[128];uint64_t id;
    CettaNativeHandleUse use={0};
    if (!handle_info(host,handle,kind,&id,&use)) return failure(arena,true,"unowned-resource");
    Resource *available=NULL,*existing=handle_owner(host,kind,id);
    for (size_t i=0;i<host->resource_count;i++) {
        Resource *r=&host->resources[i];
        if (!r->live && !available) available=r;
    }
    cetta_native_handle_use_release(&use);
    if (existing && (existing->value || existing->client!=client)) return failure(arena,true,"resource-already-owned");
    if (existing) return atom_expr3(arena,atom_symbol(arena,"ServiceResourceV1"),atom_string(arena,existing->token),metadata);
    if (!available || host->next_resource==UINT64_MAX) {
        cetta_native_handle_close(host->context,kind,id);return failure(arena,true,"resource-limit");
    }
    Resource *r=available;arena_init_detached(&r->arena);
    r->handle=atom_deep_copy(&r->arena,handle);r->client=client;r->id=id;strcpy(r->kind,kind);
    snprintf(r->token,sizeof(r->token),"%s-%llx",host->boot,(unsigned long long)host->next_resource++);r->live=true;*added=r;
    if (!r->handle || !resources_fit(host)) { resource_close(host,r);*added=NULL;return failure(arena,true,"resource-budget"); }
    return atom_expr3(arena,atom_symbol(arena,"ServiceResourceV1"),atom_string(arena,r->token),metadata);
}
static Atom *keep_value(Host *host,size_t client,Arena *arena,Atom *result,Resource **added) {
    Atom *value=result->expr.elems[1],*metadata=result->expr.elems[2];
    const char *reason=state_failure(host,value,true);
    if (reason) return failure(arena,true,reason);
    Resource *available=NULL;
    for (size_t i=0;i<host->resource_count;i++) if (!host->resources[i].live) { available=&host->resources[i];break; }
    if (!available || host->next_resource==UINT64_MAX) return failure(arena,true,"resource-limit");
    Resource *r=available;arena_init_detached(&r->arena);r->value=true;r->client=client;
    r->handle=atom_deep_copy(&r->arena,value);
    snprintf(r->token,sizeof(r->token),"%s-%llx",host->boot,(unsigned long long)host->next_resource++);r->live=true;*added=r;
    if (!r->handle || !resources_fit(host)) { resource_close(host,r);*added=NULL;return failure(arena,true,"resource-budget"); }
    return atom_expr3(arena,atom_symbol(arena,"ServiceResourceV1"),atom_string(arena,r->token),metadata);
}
static Atom *dispatch(Host *host,size_t index,Arena *arena,Atom *body,Resource **added,bool *ran) {
    Connection *c=&host->clients[index];
    if (tagged(body,"ReadOnlyV1",1)) { c->readonly=true;return atom_symbol(arena,"ServiceReadOnlyV1"); }
    if (tagged(body,"RequestLimitV1",2)) {
        uint64_t requested=0;
        if (!natural(body->expr.elems[1],&requested) || !requested) return failure(arena,false,"request-shape");
        c->client_limit=requested<host->frame ? (size_t)requested : host->frame;
        return atom_expr2(arena,atom_symbol(arena,"ServiceRequestLimitV1"),atom_int(arena,(int64_t)c->client_limit));
    }
    if (tagged(body,"StatsV1",1)) {
        size_t clients=0,resources=0;
        for (size_t i=0;i<host->client_count;i++) clients+=host->clients[i].fd>=0;
        for (size_t i=0;i<host->resource_count;i++) resources+=host->resources[i].live;
        return atom_expr(arena,(Atom *[]){atom_symbol(arena,"ServiceStatsV1"),atom_int(arena,clients),atom_int(arena,resources),
            atom_int(arena,(int64_t)arena_accounted_live_bytes(host->permanent))},4);
    }
    if (tagged(body,"DropV1",2)) {
        Resource *r=resource_find(host,index,body->expr.elems[1]);if (!r) return failure(arena,false,"unknown-resource");
        resource_close(host,r);return atom_symbol(arena,"ServiceClosedV1");
    }
    if (tagged(body,"CallV1",3) && atom_is_symbol(body->expr.elems[1],"ServiceMaintenanceInfo")) return maintenance_info(host,arena);
    if (tagged(body,"CallV1",3) && (atom_is_symbol(body->expr.elems[1],"ServiceMaintenanceCancel") ||
            atom_is_symbol(body->expr.elems[1],"ServiceMaintenanceResume"))) {
        if (c->readonly) return failure(arena,false,"read-only");
        if (!host->maintenance_entry) return failure(arena,false,"maintenance-unconfigured");
        if (atom_is_symbol(body->expr.elems[1],"ServiceMaintenanceCancel")) {
            arena_free(&host->maintenance[0]);arena_init_detached(&host->maintenance[0]);
            arena_free(&host->maintenance[1]);arena_init_detached(&host->maintenance[1]);
            host->maintenance_state=host->maintenance_status=NULL;host->maintenance_failure=NULL;
            host->maintenance_more=host->maintenance_dirty=false;host->maintenance_cancelled=true;
        } else {host->maintenance_dirty=true;host->maintenance_cancelled=false;host->maintenance_failure=NULL;}
        return maintenance_info(host,arena);
    }
    Atom *operation=NULL,*argument=NULL,*resource=atom_symbol(arena,"ServiceNoResourceV1");
    Resource *consumed=NULL,*used=NULL;
    if (tagged(body,"CallV1",3)) { operation=body->expr.elems[1];argument=body->expr.elems[2]; }
    else if (tagged(body,"UseV1",4) || tagged(body,"UseValueV1",4)) {
        Resource *r=resource_find(host,index,body->expr.elems[1]);if (!r) return failure(arena,false,"unknown-resource");
        if (r->value!=atom_is_symbol(body->expr.elems[0],"UseValueV1")) return failure(arena,false,"resource-mode");
        if (r->value) consumed=r;
        used=r;
        operation=body->expr.elems[2];argument=body->expr.elems[3];resource=r->handle;
    } else return failure(arena,false,"request-shape");
    Route *route=route_find(host,operation);
    if (!route) return failure(arena,false,"unknown-operation");
    if (c->readonly && route->write) return failure(arena,false,"read-only");
    Atom *peer=atom_expr3(arena,atom_symbol(arena,"ServicePeerV1"),atom_int(arena,c->uid),atom_symbol(arena,c->readonly ? "ReadOnly" : "ReadWrite"));
    Atom *input=atom_expr(arena,(Atom *[]){atom_symbol(arena,"ServiceCallV1"),host->data,peer,resource,argument},5);
    *ran=route->write || consumed!=NULL;
    if (route->write && host->maintenance_entry) {host->maintenance_dirty=true;host->maintenance_cancelled=false;host->maintenance_failure=NULL;}
    Atom *result=evaluate(host,arena,route->entry,input);
    /* UseValue moves a linear continuation. Success transfers its owned
     * leaves through the copied result; failure retires it explicitly. The
     * exact request/reply cache handles wire retries before token lookup. */
    if (consumed) resource_close(host,consumed);
    if (!result) return failure(arena,true,host->evaluation_failure);
    /* A terminal resource operation retires its host entry before census.
     * Closing only the native handle inside a handler would leave a stale
     * entry and misreport it as a resource-budget failure. */
    if (tagged(result,"ServiceReleaseV1",2)) {
        if (!used) return failure(arena,true,"resource-required");
        result=result->expr.elems[1];
        if (used->live) { resource_close(host,used);*ran=true; }
    }
    if (tagged(result,"ServiceKeepV1",3)) return keep(host,index,arena,result,added);
    if (tagged(result,"ServiceKeepValueV1",3)) return keep_value(host,index,arena,result,added);
    if (!resources_fit(host)) {
        for (size_t i=0;i<host->resource_count;i++) if (host->resources[i].live && host->resources[i].client==index) resource_close(host,&host->resources[i]);
        return failure(arena,true,"resource-budget");
    }
    return result;
}
static bool respond(Host *host,size_t index) {
    Connection *c=&host->clients[index];Arena arena;arena_init_detached(&arena);Atom *request=NULL;Buffer encoded={0};bool valid=false;
    Resource *added=NULL;bool ran=false;
    if (cetta_atom_wire_decode_bounded(&arena,c->input.data,c->input.size,host->frame,&request)!=ATOM_WIRE_OK) goto done;
    bool has_limit=tagged(request,"request",4);
    if (!has_limit && !tagged(request,"request",3)) goto done;
    size_t limit=c->client_limit && c->client_limit<host->frame ? c->client_limit : host->frame;
    if (has_limit) {
        uint64_t requested=0;
        if (!natural(request->expr.elems[3],&requested) || !requested) goto done;
        if (requested<limit) limit=(size_t)requested;
    }
    Atom *id=request->expr.elems[1];
    if (!text(id) || !atom_string_len(id)) goto done;
    if (c->last_id && atom_string_equal(c->last_id,id)) {
        if (c->last_request.size==c->input.size && !memcmp(c->last_request.data,c->input.data,c->input.size)) { valid=queue(host,c,c->last_reply);goto done; }
        if (!encode(limit,reply(&arena,id,false,failure(&arena,false,"request-id-collision")),&encoded)) goto done;
        valid=queue(host,c,encoded);goto done;
    }
    Atom *body=dispatch(host,index,&arena,request->expr.elems[2],&added,&ran);
    check_publication(host);
    bool ok=!tagged(body,"ServiceFailedV1",2) && !tagged(body,"ServiceRefusedV1",2);
    if (!encode(limit,reply(&arena,id,ok,body),&encoded) || encoded.size>limit) {
        if (added) { resource_close(host,added);added=NULL; }
        clear(&encoded);
        if (!encode(limit,reply(&arena,id,false,failure(&arena,ran,"reply-limit")),&encoded)) goto done;
    }
    clear(&c->last_request);clear(&c->last_reply);arena_free(&c->cache);arena_init_detached(&c->cache);c->last_id=NULL;
    if (!copy(&c->last_request,c->input) || !copy(&c->last_reply,encoded)) goto done;
    c->last_id=atom_deep_copy(&c->cache,id);valid=c->last_id && queue(host,c,encoded);
done:
    if (!valid && added) resource_close(host,added);
    clear(&encoded);arena_free(&arena);return valid;
}
static bool read_client(Host *host,size_t index) {
    Connection *c=&host->clients[index];
    while (c->header_read<8) {
        ssize_t n=recv(c->fd,c->header+c->header_read,8-c->header_read,0);
        if (n>0) {if (!c->header_read)c->deadline=deadline_after(host->idle);c->header_read+=(size_t)n;}
        else if (n<0 && errno==EINTR) continue;
        else return n<0 && (errno==EAGAIN || errno==EWOULDBLOCK);
    }
    if (!c->input.data) {
        size_t bytes;
        if (!cetta_ipc_csp_size(c->header,host->frame,&bytes)) return false;
        c->input.data=malloc(bytes);c->input.size=bytes;if (!c->input.data) return false;
    }
    while (c->input_read<c->input.size) {
        ssize_t n=recv(c->fd,c->input.data+c->input_read,c->input.size-c->input_read,0);
        if (n>0) c->input_read+=(size_t)n;
        else if (n<0 && errno==EINTR) continue;
        else return n<0 && (errno==EAGAIN || errno==EWOULDBLOCK);
    }
    return respond(host,index);
}
static bool write_client(Host *host,Connection *c) {
    while (c->sent<c->output.size) {
        ssize_t n=send(c->fd,c->output.data+c->sent,c->output.size-c->sent,MSG_NOSIGNAL);
        if (n>0) c->sent+=(size_t)n;
        else if (n<0 && errno==EINTR) continue;
        else return n<0 && (errno==EAGAIN || errno==EWOULDBLOCK);
    }
    clear(&c->input);clear(&c->output);c->header_read=c->input_read=c->sent=0;c->deadline=session_deadline(host);return true;
}
static bool configure(Host *host,const char *entry) {
    Atom *config=evaluate(host,&host->configuration,entry,NULL);
    bool maintenance=tagged(config,"ValueServiceV2",6);
    if (!maintenance && !tagged(config,"ValueServiceV1",5)) return false;
    host->path=text(config->expr.elems[1]);host->data=config->expr.elems[2];Atom *routes=config->expr.elems[3],*limits=config->expr.elems[4];
    bool separate_idle=tagged(limits,"ServiceLimitsV2",8);
    if (!host->path || host->path[0]!='/' || !routes || routes->kind!=ATOM_EXPR || !routes->expr.len ||
        (!separate_idle && !tagged(limits,"ServiceLimitsV1",7))) return false;
    uint64_t values[6];for (size_t i=0;i<6;i++) if (!natural(limits->expr.elems[i+1],&values[i])) return false;
    if (!values[0] || values[0]>1024 || !values[1] || values[1]>4096 || values[2]<1024 || values[2]>UINT32_MAX || values[2]>cetta_library_value_byte_limit(host->context) ||
        !values[3] || !values[4] || values[4]>SIZE_MAX || !values[5] || values[5]>INT32_MAX) return false;
    host->client_count=(size_t)values[0];host->resource_count=(size_t)values[1];host->frame=(size_t)values[2];host->idle=values[3];host->owned_limit=(size_t)values[4];host->fuel=(int)values[5];
    host->session_idle=host->idle;
    if (separate_idle && !natural(limits->expr.elems[7],&host->session_idle)) return false;
    if (maintenance) {
        Atom *hook=config->expr.elems[5];uint64_t work;
        if (!tagged(hook,"ServiceMaintenanceV1",4) || hook->expr.elems[1]->kind!=ATOM_SYMBOL ||
            !natural(hook->expr.elems[3],&work) || !work || work>INT64_MAX) return false;
        host->maintenance_entry=atom_symbol_bytes(hook->expr.elems[1]);host->maintenance_initial=hook->expr.elems[2];
        if (memchr(host->maintenance_entry,0,atom_symbol_length(hook->expr.elems[1])) || state_failure(host,host->maintenance_initial,false)) return false;
        host->maintenance_work=work;host->maintenance_dirty=true;
    }
    host->route_count=routes->expr.len;host->routes=calloc(host->route_count,sizeof(*host->routes));
    if (!host->routes) return false;
    for (size_t i=0;i<host->route_count;i++) {
        Atom *r=routes->expr.elems[i];
        if (!tagged(r,"ServiceRouteV1",4) || r->expr.elems[1]->kind!=ATOM_SYMBOL || r->expr.elems[3]->kind!=ATOM_SYMBOL ||
            atom_is_symbol(r->expr.elems[1],"ServiceMaintenanceInfo") || atom_is_symbol(r->expr.elems[1],"ServiceMaintenanceCancel") ||
            atom_is_symbol(r->expr.elems[1],"ServiceMaintenanceResume") ||
            !(atom_is_symbol(r->expr.elems[2],"Read") || atom_is_symbol(r->expr.elems[2],"Write"))) return false;
        for (size_t j=0;j<i;j++) if (atom_eq(r->expr.elems[1],host->routes[j].operation)) return false;
        host->routes[i]=(Route){r->expr.elems[1],atom_symbol_bytes(r->expr.elems[3]),atom_is_symbol(r->expr.elems[2],"Write")};
    }
    unsigned char random[16];size_t offset=0;
    while (offset<sizeof(random)) { ssize_t n=getrandom(random+offset,sizeof(random)-offset,0);if (n<0 && errno==EINTR) continue;if (n<=0) return false;offset+=(size_t)n; }
    static const char hex[]="0123456789abcdef";for (size_t i=0;i<16;i++) { host->boot[2*i]=hex[random[i]>>4];host->boot[2*i+1]=hex[random[i]&15]; }
    return true;
}
static bool private_parent(const char *path) {
    char *parent=strdup(path);if (!parent) return false;
    char *slash=strrchr(parent,'/');
    if (!slash) { free(parent);return false; }
    if (slash==parent) slash[1]=0;else *slash=0;
    struct stat st;bool valid=!stat(parent,&st) && S_ISDIR(st.st_mode);
    free(parent);return valid;
}
int cetta_value_service_run(CettaLibraryContext *context,Space *program,Registry *registry,Arena *permanent,const char *configuration) {
    Host host={.context=context,.program=program,.registry=registry,.permanent=permanent,.fuel=1000000,.next_resource=1};
    arena_init_detached(&host.configuration);arena_init_detached(&host.maintenance[0]);arena_init_detached(&host.maintenance[1]);int listener=-1,lock=-1,rc=1;struct stat bound={0};
    /* Take stop requests before any start-up work: a stop while the
     * configuration is evaluated ends the service before it binds its socket,
     * never with the socket bound and unserved. The loop's poll still wakes. */
    struct sigaction prior_term,prior_int;bool signals=true;
    struct sigaction action={.sa_handler=stop,.sa_flags=SA_RESTART};sigemptyset(&action.sa_mask);stopping=0;
    sigaction(SIGTERM,&action,&prior_term);sigaction(SIGINT,&action,&prior_int);
    bool configured=configure(&host,configuration);
    if (stopping) { fputs("value service: stopped during start-up\n",stderr);rc=0;goto done; }
    if (!configured) { fputs("value service: invalid configuration\n",stderr);goto done; }
    if (!private_parent(host.path)) { fputs("value service: socket directory unavailable\n",stderr);goto done; }
    char *lock_path=malloc(strlen(host.path)+6);if (!lock_path) goto done;
    sprintf(lock_path,"%s.lock",host.path);lock=open(lock_path,O_RDWR|O_CREAT|O_CLOEXEC|O_NOFOLLOW,0600);free(lock_path);
    struct stat lock_stat;
    if (lock<0 || fstat(lock,&lock_stat) || !S_ISREG(lock_stat.st_mode) || flock(lock,LOCK_EX|LOCK_NB)) {
        int failure=lock>=0 && errno==EWOULDBLOCK ? EADDRINUSE : errno;
        fprintf(stderr,"value service: socket lock unavailable: %s\n",strerror(failure));goto done;
    }
    listener=cetta_ipc_listen(host.path,0600,(gid_t)-1,(int)host.client_count);
    if (listener<0 || lstat(host.path,&bound)) {
        int failure=errno;
        fprintf(stderr,"value service: listener unavailable: %s (socket path of %zu bytes)\n",strerror(failure),strlen(host.path));
        goto done;
    }
    host.clients=calloc(host.client_count,sizeof(*host.clients));
    if (host.clients) for (size_t i=0;i<host.client_count;i++) host.clients[i].fd=-1;
    host.resources=calloc(host.resource_count,sizeof(*host.resources));
    struct pollfd *fds=calloc(host.client_count+1,sizeof(*fds));if (!host.clients || !host.resources || !fds) { free(fds);goto done; }
    while (!stopping && !closed(&host)) {
        bool reading=!host.closing;
        fds[0]=(struct pollfd){reading ? listener : -1,POLLIN,0};
        uint64_t now=now_ms(),due=now+(reading && (host.maintenance_dirty || host.maintenance_more) ? 0u : 1000u);
        if (!reading && host.closing_deadline<due) due=host.closing_deadline>now ? host.closing_deadline : now;
        for (size_t i=0;i<host.client_count;i++) {
            Connection *c=&host.clients[i];
            if (c->fd>=0 && now>=c->deadline) connection_close(&host,i);
            fds[i+1]=(struct pollfd){c->fd,c->output.data ? POLLOUT : reading ? POLLIN : 0,0};
            if (c->fd>=0 && c->deadline<due) due=c->deadline;
        }
        int result=poll(fds,host.client_count+1,(int)(due-now));if (result<0) { if (errno==EINTR) continue;rc=2;break; }
        if (fds[0].revents&POLLIN) {
            int fd=accept4(listener,NULL,NULL,SOCK_CLOEXEC|SOCK_NONBLOCK);struct ucred peer;socklen_t length=sizeof(peer);size_t slot=host.client_count;
            for (size_t i=0;i<host.client_count;i++) if (host.clients[i].fd<0) { slot=i;break; }
            if (fd>=0) {
                if (slot==host.client_count || getsockopt(fd,SOL_SOCKET,SO_PEERCRED,&peer,&length) || length!=sizeof(peer) || peer.uid!=geteuid()) close(fd);
                else { host.clients[slot]=(Connection){.fd=fd,.uid=peer.uid,.client_limit=host.frame,.deadline=session_deadline(&host)};arena_init_detached(&host.clients[slot].cache); }
            }
        }
        for (size_t i=0;i<host.client_count;i++) {
            Connection *c=&host.clients[i];short events=fds[i+1].revents;if (c->fd<0 || !events) continue;
            if ((events&(POLLERR|POLLNVAL)) || ((events&POLLHUP) && !(events&POLLIN)) ||
                ((events&POLLIN) && !c->output.data && !host.closing && !read_client(&host,i)) ||
                ((events&POLLOUT) && c->output.data && !write_client(&host,c))) connection_close(&host,i);
        }
        if (!host.closing) { maintenance_step(&host);check_publication(&host); }
    }
    free(fds);if (rc!=2) rc=host.closing ? UNCERTAIN_EXIT : 0;
done:
    if (host.clients) for (size_t i=0;i<host.client_count;i++) connection_close(&host,i);
    free(host.clients);free(host.resources);free(host.routes);
    if (listener>=0) { close(listener);struct stat current;if (!lstat(host.path,&current) && current.st_dev==bound.st_dev && current.st_ino==bound.st_ino) unlink(host.path); }
    if (lock>=0) close(lock);
    if (signals) { sigaction(SIGTERM,&prior_term,NULL);sigaction(SIGINT,&prior_int,NULL); }
    arena_free(&host.maintenance[0]);arena_free(&host.maintenance[1]);arena_free(&host.configuration);return rc;
}
