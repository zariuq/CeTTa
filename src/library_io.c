#define _GNU_SOURCE

#include "shared_transition.h"
#include "eval.h"
#include "library_io.h"
#include "library.h"
#include "http_worker.h"
#include "atom_fragment.h"
#include "library_proc_run.h"
#include "proc_owner.h"
#include "ipc_client.h"
#include "library_cwp.h"
#include "atom_wire.h"
#include "host_notice.h"
#include "siwc.h"
#include "env_overlay.h"
#include "tensor.h"
#include "utf8.h"
#include "waiting_rules.h"
#include "ws.h"

#include "symbol.h"

#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <errno.h>
#include <math.h>
#include <time.h>
#ifndef __EMSCRIPTEN__
#include "library_host_io.h"
#include <inttypes.h>
#include <arpa/inet.h>
#include <fcntl.h>
#include <inttypes.h>
#include <netdb.h>
#include <poll.h>
#include <sys/socket.h>
#include <unistd.h>
#include <sys/stat.h>
#include <sys/wait.h>
#ifdef __linux__
#include <sys/inotify.h>
#endif
#ifndef MSG_NOSIGNAL
#define MSG_NOSIGNAL 0
#endif
#ifndef MSG_DONTWAIT
#define MSG_DONTWAIT 0
#endif
#ifndef POLLRDHUP
#define POLLRDHUP 0
#endif
#endif

#ifndef CETTA_BUILD_HTTP_PROVIDER_CURL
#define CETTA_BUILD_HTTP_PROVIDER_CURL 0
#endif
#ifndef CETTA_BUILD_HTTP_PROVIDER_EMSCRIPTEN
#define CETTA_BUILD_HTTP_PROVIDER_EMSCRIPTEN 0
#endif

#if CETTA_BUILD_HTTP_PROVIDER_CURL
#include <curl/curl.h>
#include <time.h>
#elif CETTA_BUILD_HTTP_PROVIDER_EMSCRIPTEN
#include <emscripten/fetch.h>
#include <emscripten/eventloop.h>
#endif

typedef struct CettaIoHeader {
    char *key;
    char *value;
    char *credential_secret; /* host bytes only; never an evaluator Atom */
    struct CettaIoHeader *next;
} CettaIoHeader;

typedef struct CettaIoWatchItem {
    uint64_t handle_id;
    short events;
    short revents;
} CettaIoWatchItem;

typedef struct CettaIoDirectSocket {
    uint64_t id;
    int fd;
    bool is_listener;
    bool structured_errors;
    bool read_eof;
    bool shut_rd;
    bool shut_wr;
    unsigned bound_port;
    struct CettaIoDirectSocket *next;
} CettaIoDirectSocket;

/* A readiness observation owns only numbers. No borrowed request or
 * evaluator atom can outlive its owner. The first half of ids is the
 * sorted interest set, the second the answer in completion order. */
typedef struct CettaIoInterest {
    struct CettaIoRequest *next;  /* during one pump only */
    size_t count, found;
    uint64_t ids[];
} CettaIoInterest;

typedef struct CettaIoRequest {
    enum { IO_HTTP, IO_PROCESS, IO_TIMER, IO_CWP, IO_SPACE, IO_NOTICE, IO_FILE, IO_SIWC, IO_WS, IO_TCP_DIRECT, IO_REFUSED, IO_WHEN_READY } provider;
    /* The space to which (io:event ID ANSWER) goes; NULL: the answer waits to be read. */
    Space *to;
    void *to_pin;
    uint32_t deciding;       /* transactions that may change TO: until they are over the
                              * answer stays here, where only those get it who ask for ID */
    uint32_t ending;         /* transactions that have ended it, and may fail: it rests until
                              * they are over, and nobody gets its answer */
    uint64_t begun_in, begun_around;    /* eval_transaction_number */
    char *refusal;           /* why nothing was begun */
    Atom *event;             /* the answer that TO has refused: it can be made but once */
    Arena kept;
    CettaSiwcOperation *siwc;
    size_t value_byte_limit; /* Captured for an asynchronous CSP1 exchange. */
    /* A WebSocket operation on the connection that the ws:connect or
     * ws:accept request with ID ws_id opened, or on the listener that the
     * ws:listen request with that ID opened.  A received message is assigned
     * to one receive, an accepted connection to one accept.  The tcp:
     * operations are the same on a raw TCP connection (ws_tcp), received in
     * lines, pieces, 4-byte big-endian frames, or raw bytes (ws_tcp_framing). */
    enum { WS_CONNECT, WS_RECEIVE, WS_SEND, WS_PING, WS_SHUTDOWN, WS_CLOSE, WS_LISTEN, WS_ACCEPT, WS_STOP } ws_operation;
    bool ws_tcp;
    bool ws_no_proxy;
    bool ws_structured_errors;
    bool ws_transport_posix;
    bool ws_transport_posix_direct;
    bool ws_direct_connected;
    bool ws_connect_host_port;
    bool ws_host_is_none;
    CettaTcpFamily ws_tcp_family;
    CettaTcpFraming ws_tcp_framing;
    CettaTcpShutdownHow ws_shutdown_how;
    uint64_t ws_id, ws_position;
    /* Direct evaluator-owned non-blocking raw TCP sockets & listeners: kernel
     * send/recv(MSG_DONTWAIT), poll(2) readiness watch, distinct read-EOF and
     * write-half shutdown states, and zero userspace send/recv queues. */
    enum { DIRECT_LISTEN, DIRECT_ACCEPT, DIRECT_STOP, DIRECT_SEND, DIRECT_RECEIVE, DIRECT_RECEIVE_INTO, DIRECT_SEND_FROM, DIRECT_SHUTDOWN, DIRECT_CLOSE, DIRECT_WATCH } direct_op;
    uint64_t direct_id;
    bool direct_nowait;
    bool direct_would_block;
    bool direct_eof;
    bool direct_timed_out;
    bool direct_listen_closed;
    bool direct_reuse_addr;
    int direct_family;
    int direct_backlog;
    int direct_errno;
    int direct_gai_errno;
    char direct_err_detail[160];
    uint8_t *direct_buf;
    size_t direct_len;
    size_t direct_offset;
    uint64_t direct_deadline_ms;
    int direct_accepted_fd;
    char direct_peer_host[128];
    unsigned direct_peer_port;
    CettaIoWatchItem *direct_watch;
    size_t direct_watch_count;
    char *ws_text;
    size_t ws_text_len;
    bool ws_has_text;
    bool ws_is_binary;
    CettaWsOptions ws_options;
    CettaWsConnection *ws_accepted;
    unsigned ws_port, ws_max_connections;
    char *ws_listen_error;
    int file_fd;
    char *file_directory, *file_name;
    char **file_names;
    size_t file_name_count;
    bool file_except; /* file_names are the entries ignored, not those selected */
    uint32_t file_mask;
    uint64_t notice_generation;
    CettaIpcClient *ipc;
    char *space_request_id;
    size_t space_request_id_size;
    CettaProcChild *process;
    CettaProcSnapshot process_status;
    char *process_out, *process_err;
    uint64_t timer_started, timer_due;
    CettaIoInterest *interest;
    uint64_t id;
    char *method;
    char *url;
    char *url_credential_secret; /* host bytes only; never an evaluator Atom */
    char *ca_file;          /* a TLS connection's trust anchors, else the default store */
    CettaIoHeader *headers;
    CettaByteFragment *body;  /* shared with the string it came from, never copied */
    /* (http:multipart PART ...): the parts, owned, sent in place of body. */
    CettaHttpPart *parts;
    size_t part_count;
    /* (http:save PATH), absolute: a 2xx body goes to this file. */
    char *save_path;
    char **response_headers;  /* a saving request's response header fields */
    size_t response_header_count;
    bool saved, save_refused;
    uint64_t saved_bytes;
    int save_errno;
    int64_t timeout_ms;
    uint32_t connect_timeout_ms, first_byte_timeout_ms, idle_timeout_ms;
    size_t max_bytes;
    bool follow_redirects;
    char *response;
    size_t response_len;
    size_t response_cap;
    long status;
    int64_t retry_after;
    bool response_metadata;
    bool binary_response;
    int transport_code;
    char transport_message[256];
    bool response_too_large;
    bool response_budget_exceeded;
    bool response_has_nul;
    /* Evaluator-thread inspection state for the opt-in text view. Raw bytes
     * remain owned by the worker until ordinary completion is consumed. */
    size_t response_inspected, response_utf8_prefix;
    uint32_t response_utf8_value, response_utf8_min;
    unsigned response_utf8_remaining;
    bool response_utf8_invalid;
    bool response_credential_reflected;
    bool ready;
    struct CettaIoRuntime *runtime;
#if CETTA_BUILD_HTTP_PROVIDER_EMSCRIPTEN
    emscripten_fetch_t *fetch;
    const char **fetch_headers;
    bool provider_closing;
    bool abort_scheduled;
    int abort_immediate;
#endif
    struct CettaIoRequest *next;
    struct CettaIoRequest *ready_next;
} CettaIoRequest;

typedef struct CettaIoWs {
    uint64_t id;
    CettaWsConnection *connection;
    struct CettaIoWs *next;
    bool tcp;
    bool structured_errors;
    CettaTcpFraming tcp_framing;
    size_t max_bytes;
} CettaIoWs;

typedef struct CettaIoWsListener {
    uint64_t id;
    CettaWsListener *listener;
    struct CettaIoWsListener *next;
} CettaIoWsListener;

/* A branch asleep in io:wait.  One of them, the watcher, polls every request
 * for all.  The others sleep until a request they wait for is ready or gone,
 * or until the watch falls to them. */
typedef struct CettaIoSleeper {
    struct CettaIoSleeper *next;
    CettaIoRuntime *runtime;
    bool mail;                 /* waits for what goes to a space, */
    bool selected;             /* or for request ID, or for one of IDS */
    uint64_t id;
    Atom *ids;
    _Atomic uint32_t bell;
} CettaIoSleeper;

struct CettaIoRuntime {
    struct CettaLibraryContext *library_ctx;
    size_t value_byte_limit;
    uint64_t next_id;
    CettaIoWs *ws;
    CettaIoWsListener *listeners;
    CettaIoDirectSocket *direct_sockets;
    CettaIoRequest *requests;
    CettaIoRequest *ready_head;  /* the answers that wait to be read, */
    CettaIoRequest *ready_tail;
    CettaIoRequest *mail_head;   /* and those that go to a space: written there in */
    CettaIoRequest *mail_tail;
    WaitingWork post;            /* ... a turn of the program's rules, for which */
    _Atomic bool posted;         /* ... this stands in their line */
    _Atomic uint32_t addressed;  /* requests whose answer goes, or will go, there */
#ifndef __EMSCRIPTEN__
    int wakeup[2];
    CettaProcOwner *process_owner;
    CettaHostNoticeRegistration *notice_registration;
    uint64_t observation_sequence;
    CettaTurn turn;            /* one operation at a time */
    CettaIoSleeper *sleepers, *watcher;
    _Atomic uint32_t polling;  /* the watcher is in poll(2) */
#endif
#if CETTA_BUILD_HTTP_PROVIDER_CURL
    CettaHttpWorker *worker;
    uint64_t generation;
#endif
};

static char *io_strdup(const char *text) {
    size_t len = strlen(text);
    char *copy = cetta_malloc(len + 1u);
    memcpy(copy, text, len + 1u);
    return copy;
}

static const char *io_text_arg(Atom *arg) {
    if (!arg) return NULL;
    if (arg->kind == ATOM_SYMBOL) return atom_name_cstr(arg);
    if (arg->kind == ATOM_GROUNDED && arg->ground.gkind == GV_STRING)
        return memchr(arg->ground.sval, '\0', arg->ground.slen)
            ? NULL : arg->ground.sval;
    return NULL;
}

static bool io_raw_bytes_arg(Atom *arg, const char **out_data, size_t *out_len) {
    if (!arg || !out_data || !out_len) return false;
    if (arg->kind == ATOM_GROUNDED && arg->ground.gkind == GV_STRING) {
        *out_data = arg->ground.sval ? arg->ground.sval : "";
        *out_len = arg->ground.slen;
        return true;
    }
    if (arg->kind == ATOM_SYMBOL) {
        const char *s = atom_name_cstr(arg);
        if (!s) return false;
        *out_data = s;
        *out_len = strlen(s);
        return true;
    }
    return false;
}

static bool io_bytes_arg(Atom *arg, uint8_t **out, size_t *out_len) {
    CettaTensor *tensor = cetta_tensor_from_atom(arg);
    if (!tensor || cetta_tensor_dtype(tensor) != CETTA_TENSOR_U8 ||
        cetta_tensor_rank(tensor) != 1 ||
        cetta_tensor_stored(tensor) != cetta_tensor_count(tensor))
        return false;
    size_t size = cetta_tensor_count(tensor);
    uint8_t *buf = size ? malloc(size) : NULL;
    if (size && !buf) return false;
    CettaTensorStatus status = size ? cetta_tensor_copy_values(tensor, buf, size) : CETTA_TENSOR_OK;
    if (status == CETTA_TENSOR_ENCODING) {
        for (size_t i = 0; i < size; i++) {
            bool present = false;
            CettaTensorScalar value;
            status = cetta_tensor_get(tensor, i, &present, &value);
            if (status != CETTA_TENSOR_OK || !present) { status = CETTA_TENSOR_VALUE; break; }
            buf[i] = value.u8;
        }
    }
    if (status != CETTA_TENSOR_OK) {
        free(buf);
        return false;
    }
    *out = buf;
    *out_len = size;
    return true;
}

static bool io_nonnegative_int_arg(Atom *arg, int64_t *out) {
    if (!arg || !out || arg->kind != ATOM_GROUNDED) return false;
    if (arg->ground.gkind == GV_INT) {
        if (arg->ground.ival < 0) return false;
        *out = arg->ground.ival;
    } else if (arg->ground.gkind == GV_FLOAT) {
        double value = arg->ground.fval;
        if (!isfinite(value) || value < 0 || value >= 0x1p63 || trunc(value) != value) return false;
        *out = (int64_t)value;
    } else return false;
    return true;
}

#ifndef __EMSCRIPTEN__
static bool io_size_arg(Atom *arg, size_t *out) {
    if (!arg || !out || arg->kind != ATOM_GROUNDED) return false;
    if (arg->ground.gkind == GV_INT) {
        if (arg->ground.ival < 0 || (uint64_t)arg->ground.ival > (uint64_t)SIZE_MAX) return false;
        *out = (size_t)arg->ground.ival;
        return true;
    }
    if (arg->ground.gkind != GV_BIGINT) return false;
    const char *s = atom_bigint_cstr(arg);
    if (!s || !*s) return false;
    for (const char *p = s; *p; ++p)
        if (*p < '0' || *p > '9') return false;
    errno = 0;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 10);
    if (errno || !end || *end || v > (unsigned long long)SIZE_MAX) return false;
    *out = (size_t)v;
    return true;
}

static Atom *io_size_atom(Arena *arena, size_t n) {
    if (n <= (size_t)INT64_MAX) return atom_int(arena, (int64_t)n);
    char buf[32];
    snprintf(buf, sizeof(buf), "%" PRIu64, (uint64_t)n);
    return atom_bigint(arena, buf);
}
#endif

static bool io_zero_arg_ok(Atom **args, uint32_t nargs) {
    return nargs == 0u ||
           (nargs == 1u && args[0] && args[0]->kind == ATOM_EXPR &&
            args[0]->expr.len == 0u);
}

static Atom *io_public_head(Arena *arena, Atom *head) {
    if (!head || head->kind != ATOM_SYMBOL) return head;
    SymbolId id = atom_symbol_current_id(head);
    if (id == g_builtin_syms.lib_io_capabilities)
        return atom_symbol(arena, "io:capabilities");
    if (id == g_builtin_syms.lib_io_submit)
        return atom_symbol(arena, "io:submit");
    if (id == g_builtin_syms.lib_io_poll)
        return atom_symbol(arena, "io:poll");
    if (id == g_builtin_syms.lib_io_status)
        return atom_symbol(arena, "io:status");
    if (id == g_builtin_syms.lib_io_http_read)
        return atom_symbol(arena, "io:http-read");
    if (id == g_builtin_syms.lib_io_wait)
        return atom_symbol(arena, "io:wait");
    if (id == g_builtin_syms.lib_io_wait_ready)
        return atom_symbol(arena, "io:wait-ready");
    if (id == g_builtin_syms.lib_io_cancel)
        return atom_symbol(arena, "io:cancel");
    if (id == g_builtin_syms.lib_io_signal)
        return atom_symbol(arena, "io:signal");
    return head;
}

static Atom *io_error(Arena *arena, Atom *head, Atom **args,
                      uint32_t nargs, const char *message) {
    /* Arguments can contain credentials, including tokens embedded in URLs. */
    (void)args; (void)nargs;
    Atom *operation = io_public_head(arena, head);
    return atom_error(arena, atom_expr(arena, &operation, 1u),
                      atom_string(arena, message));
}

static void io_header_list_free(CettaIoHeader *header) {
    while (header) {
        CettaIoHeader *next = header->next;
        free(header->key);
        if (header->value) {
            volatile char *p = header->value;
            size_t n = strlen(header->value);
            while (n--) *p++ = 0;
        }
        free(header->value);
        if (header->credential_secret) {
            volatile char *p = header->credential_secret;
            size_t n = strlen(header->credential_secret);
            while (n--) *p++ = 0;
            free(header->credential_secret);
        }
        free(header);
        header = next;
    }
}

static CettaIoWs *io_ws_find(CettaIoRuntime *runtime, uint64_t id);
static CettaIoWsListener *io_ws_listener_find(CettaIoRuntime *runtime, uint64_t id);
static void io_direct_detach_and_close(CettaIoRuntime *runtime, uint64_t id);

/* The answer of REQUEST goes to the space TO, or waits to be read for NULL. */
static void io_request_address(CettaIoRuntime *runtime, CettaIoRequest *request, Space *to) {
    if (request->to != to && eval_outside_changed) eval_outside_changed(runtime, request->id);
    if (request->to) {
        atomic_fetch_sub_explicit(&runtime->addressed, 1u, memory_order_relaxed);
        if (space_lifetime_unpin) space_lifetime_unpin(request->to_pin);
    }
    request->to = to;
    request->to_pin = to && space_lifetime_pin ? space_lifetime_pin(to) : NULL;
    if (to) atomic_fetch_add_explicit(&runtime->addressed, 1u, memory_order_relaxed);
}

static void io_request_free(CettaIoRuntime *runtime, CettaIoRequest *request) {
    if (!request) return;
    io_request_address(runtime, request, NULL);
    if (request->event) arena_free(&request->kept);
    free(request->refusal);
    cetta_siwc_free(request->siwc);
#if CETTA_BUILD_HTTP_PROVIDER_CURL
    if (runtime && runtime->worker && request->id && request->provider == IO_HTTP)
        cetta_http_worker_abandon(runtime->worker, request->id);
#elif CETTA_BUILD_HTTP_PROVIDER_EMSCRIPTEN
    if (request->abort_scheduled) {
        emscripten_clear_immediate(request->abort_immediate);
        request->abort_scheduled = false;
    }
    if (request->fetch) {
        request->provider_closing = true;
        (void)emscripten_fetch_close(request->fetch);
        request->fetch = NULL;
    }
    free(request->fetch_headers);
#else
    (void)runtime;
#endif
    free(request->method);
    if (request->url) {
        volatile char *p = request->url;
        size_t n = strlen(request->url);
        while (n--) *p++ = 0;
        free(request->url);
    }
    if (request->url_credential_secret) {
        volatile char *p = request->url_credential_secret;
        size_t n = strlen(request->url_credential_secret);
        while (n--) *p++ = 0;
        free(request->url_credential_secret);
    }
    free(request->ca_file);
    io_header_list_free(request->headers);
    cetta_fragment_release(request->body);
    for (size_t i = 0; i < request->part_count; i++) {
        CettaHttpPart *part = &request->parts[i];
        free((char *)part->name); free((void *)part->value); free((char *)part->path);
        free((char *)part->filename); free((char *)part->content_type);
    }
    free(request->parts);
    free(request->save_path);
    for (size_t i = 0; i < request->response_header_count; i++)
        free(request->response_headers[i]);
    free(request->response_headers);
    free(request->response);
#ifndef __EMSCRIPTEN__
    cetta_proc_free(request->process);
    cetta_ipc_client_free(request->ipc);
    if (runtime && request->provider == IO_PROCESS && request->id)
        cetta_proc_owner_abandon(runtime->process_owner, request->id);
#endif
    free(request->process_out); free(request->process_err);
    free(request->space_request_id);
    /* A message assigned to a receive that is cancelled unconsumed goes back
     * to its connection, ahead of later ones. */
    CettaIoWs *ws = request->provider == IO_WS && request->ws_has_text ? io_ws_find(runtime, request->ws_id) : NULL;
    if (ws) cetta_ws_untake_ex(ws->connection, request->ws_text, request->ws_text_len, request->ws_is_binary);
    else free(request->ws_text);
    /* A pending raw TCP send that is cancelled drops its unsent tail
     * synchronously before io:cancel returns, so no later bytes can leak. */
    if (request->provider == IO_WS && request->ws_tcp &&
        request->ws_operation == WS_SEND && request->ws_position) {
        CettaIoWs *ws_send = io_ws_find(runtime, request->ws_id);
        if (ws_send) cetta_tcp_cancel_send(ws_send->connection, request->ws_position);
    }
    /* So does a connection assigned to an accept, or it is released when its
     * listener has stopped. */
    if (request->ws_accepted) {
        CettaIoWsListener *listener = io_ws_listener_find(runtime, request->ws_id);
        if (listener) cetta_ws_listener_untake(listener->listener, request->ws_accepted);
        else cetta_ws_release(request->ws_accepted);
    }
    if (request->provider == IO_WS && request->ws_operation == WS_CONNECT &&
        request->ws_direct_connected && runtime) {
        io_direct_detach_and_close(runtime, request->ws_id);
    }
    free(request->ws_listen_error);
    free(request->direct_buf);
    free(request->direct_watch);
    free(request->interest);
#ifndef __EMSCRIPTEN__
    if (request->provider == IO_TCP_DIRECT && request->direct_accepted_fd >= 0)
        close(request->direct_accepted_fd);
    if (request->provider == IO_FILE && request->file_fd >= 0) close(request->file_fd);
#endif
    free(request->file_directory); free(request->file_name);
    for (size_t i = 0; i < request->file_name_count; ++i) free(request->file_names[i]);
    free(request->file_names);
    free(request);
}

static bool io_selected(const CettaIoSleeper *sleeper, const CettaIoRequest *request);

/* Whoever sleeps until REQUEST is ready or gone looks again. */
static void io_sleepers_tell(CettaIoRuntime *runtime, CettaIoRequest *request) {
#ifndef __EMSCRIPTEN__
    for (CettaIoSleeper *s = runtime->sleepers; s; s = s->next) {
        if (!io_selected(s, request)) continue;
        if (s == runtime->watcher) (void)!write(runtime->wakeup[1], "", 1u);
        else cetta_outside_ring(&s->bell);
    }
#else
    (void)runtime; (void)request;
#endif
}

/* Answers are to be written to their spaces: whoever is free does it, before any
 * rule has its turn. */
static void io_post(CettaIoRuntime *runtime) {
#ifndef __EMSCRIPTEN__
    if (runtime->mail_head &&
        !atomic_exchange_explicit(&runtime->posted, true, memory_order_acq_rel))
        waiting_work_stand(&runtime->post,
                           cetta_library_context_universe(runtime->library_ctx));
#else
    (void)runtime;
#endif
}

static void io_ready_append(CettaIoRuntime *runtime, CettaIoRequest *request) {
    CettaIoRequest **head = request->to ? &runtime->mail_head : &runtime->ready_head;
    CettaIoRequest **tail = request->to ? &runtime->mail_tail : &runtime->ready_tail;
    request->ready = true;
    io_sleepers_tell(runtime, request);
    request->ready_next = NULL;
    if (request->deciding || request->ending)
        return;
    if (*tail)
        (*tail)->ready_next = request;
    else
        *head = request;
    *tail = request;
    if (request->to)
        io_post(runtime);
}

static void io_ready_remove(CettaIoRuntime *runtime,
                            CettaIoRequest *request) {
    CettaIoRequest **head = request->to ? &runtime->mail_head : &runtime->ready_head;
    CettaIoRequest **tail = request->to ? &runtime->mail_tail : &runtime->ready_tail;
    CettaIoRequest *previous = NULL;
    CettaIoRequest *cursor = *head;
    while (cursor && cursor != request) {
        previous = cursor;
        cursor = cursor->ready_next;
    }
    if (!cursor) return;
    if (previous)
        previous->ready_next = cursor->ready_next;
    else
        *head = cursor->ready_next;
    if (*tail == cursor) *tail = previous;
    cursor->ready_next = NULL;
    cursor->ready = false;
}

/* The watcher polls REQUEST too from now on.  A timer whose answer waits to be read
 * concerns only who waits for it, and who does counts its time itself. */
static void io_watch_also(CettaIoRuntime *runtime, const CettaIoRequest *request) {
    if (runtime->watcher && (request->provider != IO_TIMER || request->to ||
                             !runtime->watcher->selected))
        (void)!write(runtime->wakeup[1], "", 1u);
}

/* Descriptors may be closed: poll(2) keeps those it was given open until it
 * returns, a listener's port with them. */
static void io_watch_pause(CettaIoRuntime *runtime) {
    if (!atomic_load_explicit(&runtime->polling, memory_order_acquire)) return;
    (void)!write(runtime->wakeup[1], "", 1u);
    uint32_t polling;
    while ((polling = atomic_load_explicit(&runtime->polling, memory_order_acquire)))
        cetta_outside_rest(&runtime->polling, polling);
}

static void io_request_unlink(CettaIoRuntime *runtime,
                              CettaIoRequest *request) {
    CettaIoRequest **cursor = &runtime->requests;
    while (*cursor && *cursor != request) cursor = &(*cursor)->next;
    if (*cursor == request) *cursor = request->next;
    request->next = NULL;
    if (eval_outside_changed) eval_outside_changed(runtime, request->id);
    io_sleepers_tell(runtime, request);
}

static CettaIoRequest *io_request_find(CettaIoRuntime *runtime, uint64_t id) {
    for (CettaIoRequest *request = runtime ? runtime->requests : NULL;
         request; request = request->next) {
        if (request->id == id) return request;
    }
    return NULL;
}

static void io_end_now(void *context, uint64_t id, Space *none, bool stands);
static uint64_t io_request_since(const CettaIoRequest *request, uint64_t *here);

/* The program is told of the request ID, which is REQUEST or none.  A transaction rests on
 * that, but not where it has begun the request itself: nobody else knows that one yet. */
static void io_request_told(CettaIoRuntime *runtime, uint64_t id, const CettaIoRequest *request) {
    uint64_t here;
    if (eval_outside_asked && !(request && io_request_since(request, &here)))
        eval_outside_asked(runtime, id);
}

/* The request ID as the program knows it here: what its transaction has ended it does not
 * know any more. */
static CettaIoRequest *io_request_known(CettaIoRuntime *runtime, uint64_t id) {
    CettaIoRequest *request = io_request_find(runtime, id);
    io_request_told(runtime, id, request);
    return request && request->ending && eval_put_off &&
        eval_put_off(io_end_now, runtime, id, NULL) ? NULL : request;
}

static CettaIoWs *io_ws_find(CettaIoRuntime *runtime, uint64_t id) {
    for (CettaIoWs *entry = runtime ? runtime->ws : NULL; entry; entry = entry->next)
        if (entry->id == id) return entry;
    return NULL;
}

static CettaIoWsListener *io_ws_listener_find(CettaIoRuntime *runtime, uint64_t id) {
    for (CettaIoWsListener *entry = runtime ? runtime->listeners : NULL; entry; entry = entry->next)
        if (entry->id == id) return entry;
    return NULL;
}

/* Stops a listener; connections it accepted and nobody took are released. */
static void io_ws_listener_drop(CettaIoRuntime *runtime, uint64_t id) {
    for (CettaIoWsListener **cursor = &runtime->listeners; *cursor; cursor = &(*cursor)->next) {
        if ((*cursor)->id != id) continue;
        CettaIoWsListener *entry = *cursor;
        *cursor = entry->next;
        cetta_ws_listener_free(entry->listener);
        free(entry);
        return;
    }
}

/* Releases a connection: an open one is closed with 1001. */
static void io_ws_drop(CettaIoRuntime *runtime, uint64_t id) {
    for (CettaIoWs **cursor = &runtime->ws; *cursor; cursor = &(*cursor)->next) {
        if ((*cursor)->id != id) continue;
        CettaIoWs *entry = *cursor;
        *cursor = entry->next;
        cetta_ws_release(entry->connection);
        free(entry);
        return;
    }
}

static CettaIoDirectSocket *io_direct_find(CettaIoRuntime *runtime, uint64_t id) {
    for (CettaIoDirectSocket *s = runtime ? runtime->direct_sockets : NULL; s; s = s->next)
        if (s->id == id) return s;
    return NULL;
}

#ifndef __EMSCRIPTEN__
static const char *io_direct_errno_text(int code, char *buf, size_t size) {
    if (!buf || !size) return "";
    buf[0] = '\0';
#if defined(__GLIBC__)
    const char *msg = strerror_r(code, buf, size);
    return msg ? msg : "";
#else
    return strerror_r(code, buf, size) == 0 ? buf : "unknown error";
#endif
}

/* Detaches every pending direct-fd request referencing `id` BEFORE closing the
 * OS descriptor, so no pending poll() or I/O op can ever observe a closed or
 * kernel-reused fd. */
static void io_direct_detach_and_close(CettaIoRuntime *runtime, uint64_t id) {
    CettaIoDirectSocket *found = NULL;
    for (CettaIoDirectSocket **cursor = &runtime->direct_sockets; *cursor; cursor = &(*cursor)->next) {
        if ((*cursor)->id == id) {
            found = *cursor;
            *cursor = found->next;
            break;
        }
    }
    if (!found) return;
    for (CettaIoRequest *r = runtime->requests; r; r = r->next) {
        if (r->ready || r->provider != IO_TCP_DIRECT) continue;
        if (r->direct_op == DIRECT_ACCEPT && r->direct_id == id) {
            r->direct_listen_closed = true;
            io_ready_append(runtime, r);
        } else if ((r->direct_op == DIRECT_RECEIVE || r->direct_op == DIRECT_SEND) && r->direct_id == id) {
            r->direct_errno = EBADF;
            snprintf(r->direct_err_detail, sizeof(r->direct_err_detail), "Bad file descriptor");
            io_ready_append(runtime, r);
        } else if (r->direct_op == DIRECT_WATCH) {
            bool touched = false;
            for (size_t i = 0; i < r->direct_watch_count; ++i) {
                if (r->direct_watch[i].handle_id == id) {
                    r->direct_watch[i].revents = POLLNVAL;
                    touched = true;
                }
            }
            if (touched) io_ready_append(runtime, r);
        }
    }
    if (found->fd >= 0) close(found->fd);
    free(found);
}
#else
static void io_direct_detach_and_close(CettaIoRuntime *runtime, uint64_t id) {
    (void)runtime; (void)id;
}
#endif

static bool io_valid_http_method(const char *method) {
    if (!method || !method[0] || strlen(method) >= 32u) return false;
    for (const unsigned char *p = (const unsigned char *)method; *p; p++) {
        if (*p <= 32u || *p >= 127u || strchr("()<>@,;:\\\"/[]?={}", *p))
            return false;
    }
    return true;
}

static bool io_valid_header_key(const char *key) {
    return io_valid_http_method(key);
}

static bool io_valid_header_value(const char *value) {
    return value && !strchr(value, '\r') && !strchr(value, '\n');
}

static bool io_http_url(const char *url) {
    return url &&
           (strncasecmp(url, "http://", 7u) == 0 ||
            strncasecmp(url, "https://", 8u) == 0);
}

static bool io_url_path_part_safe_ex(const char *s, size_t len, bool allow_at) {
    if (!s) return false;
    for (size_t i = 0u; i < len; ++i) {
        unsigned char c = (unsigned char)s[i];
        if (c <= 0x20u || c >= 0x7fu || c == '?' || c == '#' || c == '\\' ||
            (!allow_at && c == '@'))
            return false;
        if (c == '/' && i + 1u < len && s[i + 1u] == '/')
            return false;
        if (c == '%' && i + 2u < len) {
            char a = s[i + 1u], b = s[i + 2u];
            if ((a == '2' && (b == 'e' || b == 'E' || b == 'f' || b == 'F')) ||
                (a == '5' && (b == 'c' || b == 'C')))
                return false;
        }
    }
    size_t seg_start = 0u;
    for (size_t i = 0u; i <= len; ++i) {
        if (i == len || s[i] == '/') {
            size_t seg_len = i - seg_start;
            if ((seg_len == 1u && s[seg_start] == '.') ||
                (seg_len == 2u && s[seg_start] == '.' && s[seg_start + 1u] == '.'))
                return false;
            seg_start = i + 1u;
        }
    }
    return true;
}

static bool io_url_path_part_safe(const char *s, size_t len) {
    return io_url_path_part_safe_ex(s, len, false);
}

static bool io_url_query_part_safe(const char *s) {
    if (!s) return false;
    for (const unsigned char *p = (const unsigned char *)s; *p; ++p) {
        if (*p <= 0x20u || *p >= 0x7fu || *p == '#' || *p == '\\')
            return false;
    }
    return true;
}

/* Unicode 15 Python str.isspace set (identical to crypto:env-trimmed-nonempty?
 * and str:strip-python). */
static bool io_python_space(uint32_t c) {
    return (c >= 9u && c <= 13u) || (c >= 0x1cu && c <= 0x20u) ||
        c == 0x85u || c == 0xa0u || c == 0x1680u ||
        (c >= 0x2000u && c <= 0x200au) || c == 0x2028u ||
        c == 0x2029u || c == 0x202fu || c == 0x205fu || c == 0x3000u;
}

static char *io_trim_python_dup(const char *raw, size_t len) {
    if (!raw || !len) return NULL;
    size_t first = len, last = len;
    for (size_t at = 0u; at < len;) {
        uint32_t c = 0u, width = 1u;
        bool valid = cetta_utf8_decode_one((const uint8_t *)raw, len, at, &c, &width);
        bool space = valid && io_python_space(c);
        if (!valid) width = 1u;
        if (!space) {
            if (first == len) first = at;
            last = at + width;
        }
        at += width;
    }
    if (first >= len || last <= first) return NULL;
    size_t trimmed_len = last - first;
    char *copy = cetta_malloc(trimmed_len + 1u);
    memcpy(copy, raw + first, trimmed_len);
    copy[trimmed_len] = '\0';
    return copy;
}

static bool io_ascii_space(unsigned char c) {
    return c == ' ' || c == '\t' || c == '\r' || c == '\n';
}

typedef enum {
    IO_SCHEME_NONE = 0,
    IO_SCHEME_HTTP = 1,
    IO_SCHEME_HTTPS = 2,
    IO_SCHEME_WS = 3,
    IO_SCHEME_WSS = 4
} IoUrlScheme;

static IoUrlScheme io_url_scheme_n(const char *s, size_t len, size_t *scheme_len_out) {
    if (!s) return IO_SCHEME_NONE;
    if (len >= 8u && memcmp(s, "https://", 8u) == 0) {
        if (scheme_len_out) *scheme_len_out = 8u;
        return IO_SCHEME_HTTPS;
    }
    if (len >= 7u && memcmp(s, "http://", 7u) == 0) {
        if (scheme_len_out) *scheme_len_out = 7u;
        return IO_SCHEME_HTTP;
    }
    if (len >= 6u && memcmp(s, "wss://", 6u) == 0) {
        if (scheme_len_out) *scheme_len_out = 6u;
        return IO_SCHEME_WSS;
    }
    if (len >= 5u && memcmp(s, "ws://", 5u) == 0) {
        if (scheme_len_out) *scheme_len_out = 5u;
        return IO_SCHEME_WS;
    }
    return IO_SCHEME_NONE;
}

static bool io_header_schemes_compatible(IoUrlScheme url_scheme, IoUrlScheme scope_scheme) {
    switch (url_scheme) {
    case IO_SCHEME_HTTP:
        return scope_scheme == IO_SCHEME_HTTP;
    case IO_SCHEME_HTTPS:
        return scope_scheme == IO_SCHEME_HTTPS;
    case IO_SCHEME_WS:
        return scope_scheme == IO_SCHEME_WS || scope_scheme == IO_SCHEME_HTTP;
    case IO_SCHEME_WSS:
        return scope_scheme == IO_SCHEME_WSS || scope_scheme == IO_SCHEME_HTTPS;
    default:
        return false;
    }
}

static bool io_header_scope_valid(const char *scope, size_t len) {
    if (!scope || len == 0u || len > 4096u) return false;
    size_t scheme_len = 0u;
    if (io_url_scheme_n(scope, len, &scheme_len) == IO_SCHEME_NONE) return false;
    const char *auth_start = scope + scheme_len;
    const char *path_start = memchr(auth_start, '/', len - scheme_len);
    if (!path_start || path_start == auth_start || scope[len - 1u] != '/')
        return false;
    for (const char *p = auth_start; p < path_start; ++p) {
        unsigned char c = (unsigned char)*p;
        if (c <= 0x20u || c >= 0x7fu || c == '@' || c == '?' || c == '#' || c == '\\')
            return false;
    }
    return io_url_path_part_safe_ex(path_start, (size_t)((scope + len) - path_start), false);
}

static bool io_header_url_matches_scope(const char *url, const char *scope, size_t scope_len) {
    if (!url || !scope || !scope_len) return false;
    size_t url_len = strlen(url);
    size_t url_scheme_len = 0u, scope_scheme_len = 0u;
    IoUrlScheme url_scheme = io_url_scheme_n(url, url_len, &url_scheme_len);
    IoUrlScheme scope_scheme = io_url_scheme_n(scope, scope_len, &scope_scheme_len);
    if (!io_header_schemes_compatible(url_scheme, scope_scheme))
        return false;
    const char *url_rest = url + url_scheme_len;
    size_t url_rest_len = url_len - url_scheme_len;
    const char *scope_rest = scope + scope_scheme_len;
    size_t scope_rest_len = scope_len - scope_scheme_len;
    if (url_rest_len <= scope_rest_len || memcmp(url_rest, scope_rest, scope_rest_len) != 0)
        return false;
    const char *path_start = strchr(url_rest, '/');
    if (!path_start) return false;
    const char *q = strchr(path_start, '?');
    size_t path_len = q ? (size_t)(q - path_start) : strlen(path_start);
    /* Do not let URL normalization escape a path-scoped credential. Encoded
     * dot/slash/backslash components in the path have the same ambiguity at a
     * server; query parameters are validated separately so percent-encoded
     * query cursors remain legal without permitting fragments or controls. */
    if (!io_url_path_part_safe_ex(path_start, path_len, true))
        return false;
    if (q && !io_url_query_part_safe(q + 1))
        return false;
    return true;
}

static bool io_header_scopes_match(const char *alias, const char *url) {
    char name[128];
    snprintf(name, sizeof(name), "CETTA_IO_AUTH_%s_URL_PREFIX", alias);
    const char *single = getenv(name);
    snprintf(name, sizeof(name), "CETTA_IO_AUTH_%s_URL_PREFIXES", alias);
    const char *multi = getenv(name);

    size_t scope_count = 0u;
    bool matched = false;

    if (single && *single) {
        size_t len = strlen(single);
        if (!io_header_scope_valid(single, len)) return false;
        scope_count++;
        if (io_header_url_matches_scope(url, single, len)) matched = true;
    }
    if (multi && *multi) {
        size_t multi_count = 0u;
        const char *p = multi;
        while (*p) {
            while (*p && io_ascii_space((unsigned char)*p)) ++p;
            if (!*p) break;
            const char *start = p;
            while (*p && !io_ascii_space((unsigned char)*p)) ++p;
            size_t len = (size_t)(p - start);
            if (scope_count >= 32u || !io_header_scope_valid(start, len))
                return false;
            scope_count++;
            multi_count++;
            if (!matched && io_header_url_matches_scope(url, start, len))
                matched = true;
        }
        if (multi_count == 0u) return false;
    }
    return scope_count > 0u && matched;
}

static bool io_valid_trimmed_header_secret(const char *secret) {
    if (!secret || !*secret) return false;
    for (const unsigned char *p = (const unsigned char *)secret; *p; ++p) {
        if (*p < 0x20u || *p >= 0x7fu) return false;
    }
    return true;
}

/* Host configuration authorizes a credential reference for one or more explicit
 * URL prefixes (CETTA_IO_AUTH_<ALIAS>_URL_PREFIX and/or whitespace-separated
 * CETTA_IO_AUTH_<ALIAS>_URL_PREFIXES). Guest code selects an alias — optionally
 * verifying the authored header name and public prefix via
 * (http:credential ALIAS HEADER PUBLIC-PREFIX) — never an environment variable
 * or a token. Optional CETTA_IO_AUTH_<ALIAS>_TRIM (none|python, default none)
 * trims ASCII and Unicode Python whitespace before validating and guarding the
 * retained secret. Prefixes include the complete authority and a trailing '/';
 * requests with credentials never follow redirects. No secret reaches an Atom
 * or error. */
static bool io_credential_header(const char *alias, const char *authored_key,
                                 const char *authored_prefix, const char *url,
                                 bool follow, CettaIoHeader *copy) {
    if (alias && !strncmp(alias, "SIWC:", 5)) {
        if (follow) return false;
        if (authored_key && (!io_valid_header_key(authored_key) ||
                             strcasecmp(authored_key, "Authorization") != 0))
            return false;
        if (authored_prefix && strcmp(authored_prefix, "Bearer ") != 0)
            return false;
        char *secret = cetta_siwc_bearer(alias, url);
        if (!secret || !*secret || !io_valid_header_value(secret) || strlen(secret) > 8000u) {
            free(secret); return false;
        }
        copy->key = io_strdup("Authorization"); copy->credential_secret = secret;
        copy->value = cetta_malloc(strlen(secret) + 8u);
        strcpy(copy->value, "Bearer "); strcat(copy->value, secret); return true;
    }
    if (!alias || !*alias || strlen(alias) > 48u || follow) return false;
    for (const unsigned char *p = (const unsigned char *)alias; *p; ++p)
        if (!((*p >= 'A' && *p <= 'Z') || (*p >= '0' && *p <= '9') || *p == '_')) return false;
    if (!io_header_scopes_match(alias, url)) return false;
    char name[128];
    snprintf(name, sizeof(name), "CETTA_IO_AUTH_%s_TRIM", alias);
    const char *trim_mode = getenv(name);
    bool trim_python = false;
    if (trim_mode && *trim_mode) {
        if (strcmp(trim_mode, "python") == 0) trim_python = true;
        else if (strcmp(trim_mode, "none") != 0) return false;
    }
    snprintf(name, sizeof(name), "CETTA_IO_AUTH_%s_HEADER", alias);
    const char *key = getenv(name);
    snprintf(name, sizeof(name), "CETTA_IO_AUTH_%s_ENV", alias);
    const char *variable = getenv(name);
    if (!key || !io_valid_header_key(key) || !variable || !*variable) return false;
    snprintf(name, sizeof(name), "CETTA_IO_AUTH_%s_PREFIX", alias);
    const char *prefix = getenv(name);
    if (!prefix) prefix = "";
    if (!io_valid_header_value(prefix)) return false;
    if (authored_key && (!io_valid_header_key(authored_key) ||
                         strcasecmp(authored_key, key) != 0))
        return false;
    if (authored_prefix && strcmp(authored_prefix, prefix) != 0)
        return false;
    char *secret = NULL;
    size_t secret_raw_len = 0u;
    if (!cetta_env_lookup_host_dup(variable, &secret, &secret_raw_len)) return false;
    if (trim_python) {
        char *trimmed = io_trim_python_dup(secret, secret_raw_len);
        cetta_env_wipe_free(secret);
        secret = trimmed;
        if (!secret) return false;
    }
    bool secret_ok = trim_python
        ? io_valid_trimmed_header_secret(secret)
        : (secret && *secret && io_valid_header_value(secret));
    if (!secret_ok || strlen(key) + strlen(prefix) + strlen(secret) + 2u > 8192u) {
        cetta_env_wipe_free(secret);
        return false;
    }
    copy->key = io_strdup(key);
    copy->credential_secret = secret;
    copy->value = cetta_malloc(strlen(prefix) + strlen(secret) + 1u);
    strcpy(copy->value, prefix);
    strcat(copy->value, secret);
    return true;
}

static bool io_url_credential_secret_safe(const char *secret) {
    if (!secret || !*secret) return false;
    size_t len = strlen(secret);
    if (len > 4096u) return false;
    for (size_t i = 0u; i < len; ++i) {
        unsigned char c = (unsigned char)secret[i];
        if (c <= 0x20u || c >= 0x7fu || c == '/' || c == '?' || c == '#' ||
            c == '@' || c == '\\' || c == '%')
            return false;
    }
    return true;
}

static bool io_credential_url_scope_valid(const char *scope) {
    if (!scope || !*scope) return false;
    size_t scheme_len = 0u;
    if (strncmp(scope, "https://", 8u) == 0) scheme_len = 8u;
    else if (strncmp(scope, "http://", 7u) == 0) scheme_len = 7u;
    else return false;
    const char *auth_start = scope + scheme_len;
    const char *path_start = strchr(auth_start, '/');
    if (!path_start || path_start == auth_start) return false;
    for (const char *p = auth_start; p < path_start; ++p) {
        unsigned char c = (unsigned char)*p;
        if (c <= 0x20u || c >= 0x7fu || c == '@' || c == '?' || c == '#' || c == '\\')
            return false;
    }
    return io_url_path_part_safe(path_start, strlen(path_start));
}

static const char *io_url_secret_suffix(const char *secret) {
    if (!secret) return NULL;
    const char *colon = strchr(secret, ':');
    if (!colon) return NULL;
    const char *tail = colon + 1;
    return strlen(tail) >= 16u ? tail : NULL;
}

/* Host-authorized scoped credential URL for path-segment tokens:
 *   (http:credential-url ALIAS PUBLIC-SUFFIX)
 *   (http:credential-url ALIAS PUBLIC-PREFIX PUBLIC-SUFFIX)
 * Requires explicit host opt-in CETTA_IO_AUTH_<ALIAS>_URL_CREDENTIAL=path-segment,
 * CETTA_IO_AUTH_<ALIAS>_URL_PREFIX (scheme://authority/path-before-secret),
 * CETTA_IO_AUTH_<ALIAS>_ENV (host secret variable), optional
 * CETTA_IO_AUTH_<ALIAS>_URL_SUFFIX_PREFIX (default "/"), and optional
 * CETTA_IO_AUTH_<ALIAS>_URL_TRIM (none|python, default none). Never follows
 * redirects and never exposes secret bytes to evaluator Atoms or diagnostics. */
static bool io_credential_url(Atom *url_atom, bool follow,
                              char **url_out, char **sanitized_out, char **secret_out) {
    *url_out = NULL;
    *sanitized_out = NULL;
    *secret_out = NULL;
    url_atom = atom_prime_held_payload(url_atom);
    if (follow || !url_atom || url_atom->kind != ATOM_EXPR ||
        (url_atom->expr.len != 3u && url_atom->expr.len != 4u) ||
        !atom_is_symbol(url_atom->expr.elems[0], "http:credential-url"))
        return false;
    const char *alias = io_text_arg(atom_prime_held_payload(url_atom->expr.elems[1]));
    const char *req_prefix = url_atom->expr.len == 4u
        ? io_text_arg(atom_prime_held_payload(url_atom->expr.elems[2])) : NULL;
    const char *suffix = io_text_arg(atom_prime_held_payload(
        url_atom->expr.elems[url_atom->expr.len == 4u ? 3u : 2u]));
    if (!alias || !*alias || strlen(alias) > 48u || !suffix ||
        (url_atom->expr.len == 4u && (!req_prefix || !*req_prefix)))
        return false;
    for (const unsigned char *p = (const unsigned char *)alias; *p; ++p)
        if (!((*p >= 'A' && *p <= 'Z') || (*p >= '0' && *p <= '9') || *p == '_')) return false;

    char name[128];
    snprintf(name, sizeof(name), "CETTA_IO_AUTH_%s_URL_CREDENTIAL", alias);
    const char *url_mode = getenv(name);
    if (!url_mode || strcmp(url_mode, "path-segment") != 0) return false;

    snprintf(name, sizeof(name), "CETTA_IO_AUTH_%s_URL_TRIM", alias);
    const char *trim_mode = getenv(name);
    bool trim_python = false;
    if (trim_mode && *trim_mode) {
        if (strcmp(trim_mode, "python") == 0) trim_python = true;
        else if (strcmp(trim_mode, "none") != 0) return false;
    }

    snprintf(name, sizeof(name), "CETTA_IO_AUTH_%s_URL_PREFIX", alias);
    const char *scope = getenv(name);
    if (!io_credential_url_scope_valid(scope)) return false;

    snprintf(name, sizeof(name), "CETTA_IO_AUTH_%s_ENV", alias);
    const char *variable = getenv(name);
    if (!variable || !*variable) return false;

    snprintf(name, sizeof(name), "CETTA_IO_AUTH_%s_URL_SUFFIX_PREFIX", alias);
    const char *suffix_prefix = getenv(name);
    if (!suffix_prefix || !*suffix_prefix) suffix_prefix = "/";
    size_t sp_len = strlen(suffix_prefix);
    if (suffix_prefix[0] != '/' || !io_url_path_part_safe(suffix_prefix, sp_len))
        return false;

    size_t scope_len = strlen(scope);
    const char *chosen_prefix = scope;
    if (req_prefix) {
        if (strcmp(req_prefix, scope) == 0) {
            chosen_prefix = req_prefix;
        } else if (scope[scope_len - 1u] == '/' &&
                   strncmp(req_prefix, scope, scope_len) == 0) {
            const char *extra = req_prefix + scope_len;
            if (!*extra || extra[0] == '/' || !io_url_path_part_safe(extra, strlen(extra)))
                return false;
            chosen_prefix = req_prefix;
        } else {
            return false;
        }
    }

    const char *q = strchr(suffix, '?');
    size_t path_len = q ? (size_t)(q - suffix) : strlen(suffix);
    if (path_len < sp_len || strncmp(suffix, suffix_prefix, sp_len) != 0 ||
        (path_len >= 2u && suffix[0] == '/' && suffix[1] == '/') ||
        !io_url_path_part_safe(suffix, path_len))
        return false;
    if (q && !io_url_query_part_safe(q + 1))
        return false;

    char *secret = NULL;
    size_t secret_raw_len = 0u;
    if (!cetta_env_lookup_host_dup(variable, &secret, &secret_raw_len)) return false;
    if (trim_python) {
        char *trimmed = io_trim_python_dup(secret, secret_raw_len);
        cetta_env_wipe_free(secret);
        secret = trimmed;
        if (!secret) return false;
    }
    if (!io_url_credential_secret_safe(secret)) {
        cetta_env_wipe_free(secret);
        return false;
    }

    size_t prefix_len = strlen(chosen_prefix);
    size_t secret_len = strlen(secret);
    size_t suffix_len = strlen(suffix);
    if (prefix_len > 8192u || secret_len > 8192u - prefix_len ||
        suffix_len > 8192u - prefix_len - secret_len) {
        cetta_env_wipe_free(secret);
        return false;
    }
    char *assembled = cetta_malloc(prefix_len + secret_len + suffix_len + 1u);
    memcpy(assembled, chosen_prefix, prefix_len);
    memcpy(assembled + prefix_len, secret, secret_len);
    memcpy(assembled + prefix_len + secret_len, suffix, suffix_len + 1u);

    static const char placeholder[] = "redacted";
    size_t ph_len = sizeof(placeholder) - 1u;
    char *sanitized = cetta_malloc(prefix_len + ph_len + suffix_len + 1u);
    memcpy(sanitized, chosen_prefix, prefix_len);
    memcpy(sanitized + prefix_len, placeholder, ph_len);
    memcpy(sanitized + prefix_len + ph_len, suffix, suffix_len + 1u);

    *url_out = assembled;
    *sanitized_out = sanitized;
    *secret_out = secret;
    return true;
}

static bool io_parse_headers(Atom *atom, const char *url, bool follow,
                             CettaIoHeader **headers_out, char *error, size_t error_size) {
    CettaIoHeader *head = NULL;
    CettaIoHeader *tail = NULL;
    if (!atom || atom->kind != ATOM_EXPR || atom->expr.len > 256u) {
        snprintf(error, error_size, "expected at most 256 http:header values");
        return false;
    }
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++) {
        Atom *item = atom_prime_held_payload(atom->expr.elems[i]);
        if (item && item->kind == ATOM_EXPR &&
            (item->expr.len == 2u || item->expr.len == 4u) &&
            atom_is_symbol(item->expr.elems[0], "http:credential")) {
            bool verify_authored = (item->expr.len == 4u);
            const char *alias = io_text_arg(item->expr.elems[1]);
            const char *authored_key = verify_authored ? io_text_arg(item->expr.elems[2]) : NULL;
            const char *authored_prefix = verify_authored ? io_text_arg(item->expr.elems[3]) : NULL;
            CettaIoHeader *copy = cetta_malloc(sizeof(*copy));
            memset(copy, 0, sizeof(*copy));
            if ((verify_authored && (!authored_key || !authored_prefix)) ||
                !io_credential_header(alias, authored_key, authored_prefix, url, follow, copy)) {
                io_header_list_free(copy);
                io_header_list_free(head);
                snprintf(error, error_size, "credential reference is unavailable or outside its host scope");
                return false;
            }
            if (tail) tail->next = copy;
            else head = copy;
            tail = copy;
            continue;
        }
        const char *key;
        const char *value;
        if (!item || item->kind != ATOM_EXPR || item->expr.len != 3u ||
            !atom_is_symbol(item->expr.elems[0], "http:header") ||
            !(key = io_text_arg(item->expr.elems[1])) ||
            !(value = io_text_arg(item->expr.elems[2])) ||
            !io_valid_header_key(key) || !io_valid_header_value(value) ||
            strlen(key) + strlen(value) + 2u > 8192u) {
            io_header_list_free(head);
            snprintf(error, error_size,
                     "expected (http:header key value) entries without control characters");
            return false;
        }
        CettaIoHeader *copy = cetta_malloc(sizeof(*copy));
        memset(copy, 0, sizeof(*copy));
        copy->key = io_strdup(key);
        copy->value = io_strdup(value);
        copy->next = NULL;
        if (tail) tail->next = copy;
        else head = copy;
        tail = copy;
    }
    for (CettaIoHeader *a = head; a; a = a->next) {
        for (CettaIoHeader *b = a->next; b; b = b->next) {
            if ((a->credential_secret || b->credential_secret) &&
                strcasecmp(a->key, b->key) == 0) {
                io_header_list_free(head);
                snprintf(error, error_size, "credential headers must not be overridden or duplicated");
                return false;
            }
        }
    }
    *headers_out = head;
    return true;
}

#if CETTA_BUILD_HTTP_PROVIDER_CURL
/* PATH, made absolute against the working directory. */
static char *io_absolute_path(const char *path) {
    if (path[0] == '/') return io_strdup(path);
    char directory[PATH_MAX];
    if (!getcwd(directory, sizeof(directory))) return NULL;
    size_t size = strlen(directory) + strlen(path) + 2u;
    char *absolute = cetta_malloc(size);
    snprintf(absolute, size, "%s/%s", directory, path);
    return absolute;
}

/* A part's name or file name (printable, no double quote) or media type
 * (printable ASCII), at most 1024 bytes. */
static bool io_part_text_ok(const char *text, bool media_type) {
    if (!text || !*text || strlen(text) > 1024u) return false;
    for (const unsigned char *p = (const unsigned char *)text; *p; p++)
        if (*p < 0x20u || *p == 0x7fu || (media_type ? *p >= 0x80u : *p == '"'))
            return false;
    return true;
}

/* (http:multipart PART ...), each PART (http:field NAME VALUE), VALUE text
 * or an integer, or (http:file NAME PATH [FILENAME [TYPE]]), PATH a readable
 * regular file now; libcurl reads it as it sends the body. */
static bool io_parse_multipart(Atom *form, CettaIoRequest *request,
                               char *error, size_t error_size) {
    size_t count = form->expr.len - 1u;
    if (!count || count > CETTA_HTTP_PARTS_MAX) {
        snprintf(error, error_size, "expected (http:multipart PART ...) with 1 to %u parts",
                 CETTA_HTTP_PARTS_MAX);
        return false;
    }
    request->parts = cetta_malloc(count * sizeof(*request->parts));
    memset(request->parts, 0, count * sizeof(*request->parts));
    size_t field_bytes = 0u;
    for (size_t i = 0; i < count; i++) {
        Atom *item = form->expr.elems[i + 1u];
        CettaHttpPart *part = &request->parts[i];
        request->part_count = i + 1u;
        bool field = item && item->kind == ATOM_EXPR && item->expr.len == 3u &&
                     atom_is_symbol(item->expr.elems[0], "http:field");
        bool file = item && item->kind == ATOM_EXPR && item->expr.len >= 3u &&
                    item->expr.len <= 5u && atom_is_symbol(item->expr.elems[0], "http:file");
        const char *name = field || file ? io_text_arg(item->expr.elems[1]) : NULL;
        if (!io_part_text_ok(name, false)) {
            snprintf(error, error_size,
                     "expected (http:field NAME VALUE) or (http:file NAME PATH [FILENAME [TYPE]]) parts, names printable without double quotes");
            return false;
        }
        part->name = io_strdup(name);
        if (field) {
            Atom *value = item->expr.elems[2];
            char digits[32];
            const char *bytes = NULL;
            size_t size = 0u;
            if (value && value->kind == ATOM_GROUNDED && value->ground.gkind == GV_STRING) {
                bytes = value->ground.sval; size = value->ground.slen;
            } else if (value && value->kind == ATOM_GROUNDED && value->ground.gkind == GV_INT) {
                snprintf(digits, sizeof(digits), "%" PRId64, value->ground.ival);
                bytes = digits; size = strlen(digits);
            } else if (value && value->kind == ATOM_SYMBOL) {
                bytes = atom_name_cstr(value); size = bytes ? strlen(bytes) : 0u;
            }
            if (!bytes) {
                snprintf(error, error_size, "an http:field value is text or an integer");
                return false;
            }
            if (size > 8u * 1024u * 1024u - field_bytes) {
                snprintf(error, error_size, "HTTP request exceeds admission limits");
                return false;
            }
            field_bytes += size;
            part->value_size = size;
            if (size) {
                void *copy = cetta_malloc(size);
                memcpy(copy, bytes, size);
                part->value = copy;
            }
            continue;
        }
        const char *path = io_text_arg(item->expr.elems[2]);
        const char *filename = item->expr.len >= 4u ? io_text_arg(item->expr.elems[3]) : NULL;
        const char *type = item->expr.len == 5u ? io_text_arg(item->expr.elems[4]) : NULL;
        char *absolute = path && *path && strlen(path) <= 4096u ? io_absolute_path(path) : NULL;
        struct stat info;
        if (!absolute || stat(absolute, &info) || !S_ISREG(info.st_mode) ||
            access(absolute, R_OK)) {
            free(absolute);
            snprintf(error, error_size, "an http:file part names a readable regular file");
            return false;
        }
        part->path = absolute;
        if ((item->expr.len >= 4u && !io_part_text_ok(filename, false)) ||
            (item->expr.len == 5u && !io_part_text_ok(type, true))) {
            snprintf(error, error_size,
                     "an http:file part's file name is printable without double quotes, its type printable ASCII");
            return false;
        }
        if (filename) part->filename = io_strdup(filename);
        if (type) part->content_type = io_strdup(type);
    }
    return true;
}

/* (http:save PATH): an absolute file path in an existing directory. */
static char *io_parse_save_path(Atom *option) {
    const char *path = io_text_arg(option->expr.elems[1]);
    size_t length = path ? strlen(path) : 0u;
    if (!length || length > 4096u || path[length - 1u] == '/') return NULL;
    char *absolute = io_absolute_path(path);
    char *slash = absolute ? strrchr(absolute, '/') : NULL;
    if (!slash) { free(absolute); return NULL; }
    *slash = '\0';
    struct stat info;
    bool directory = !stat(absolute[0] ? absolute : "/", &info) && S_ISDIR(info.st_mode);
    *slash = '/';
    if (!directory) { free(absolute); return NULL; }
    return absolute;
}
#endif

static CettaIoRequest *io_parse_http_request(Atom *atom, char *error,
                                             size_t error_size) {
    const char *method;
    const char *url = NULL;
    const char *body = NULL;
    int64_t timeout_ms;
    int64_t max_bytes;
    Atom *url_atom = atom && atom->kind == ATOM_EXPR && atom->expr.len > 2u
        ? atom_prime_held_payload(atom->expr.elems[2]) : NULL;
    bool is_cred_url = url_atom && url_atom->kind == ATOM_EXPR && url_atom->expr.len >= 1u &&
                       atom_is_symbol(url_atom->expr.elems[0], "http:credential-url");
    Atom *body_atom = atom && atom->kind == ATOM_EXPR && atom->expr.len > 4u
        ? atom->expr.elems[4] : NULL;
    bool multipart = body_atom && body_atom->kind == ATOM_EXPR && body_atom->expr.len &&
                     atom_is_symbol(body_atom->expr.elems[0], "http:multipart");
    if (!atom || atom->kind != ATOM_EXPR || (atom->expr.len < 7u || atom->expr.len > 10u) ||
        !atom_is_symbol(atom->expr.elems[0], "http:request") ||
        !(method = io_text_arg(atom->expr.elems[1])) ||
        (!is_cred_url && !(url = io_text_arg(url_atom))) ||
        (!multipart && !(body = io_text_arg(body_atom))) ||
        !io_nonnegative_int_arg(atom->expr.elems[5], &timeout_ms) ||
        !io_nonnegative_int_arg(atom->expr.elems[6], &max_bytes) ||
        (uint64_t)timeout_ms > UINT32_MAX ||
        (uint64_t)max_bytes > SIZE_MAX - 1u) {
        snprintf(error, error_size,
                 "expected (http:request method url headers body nonnegative-timeout-ms nonnegative-max-bytes), the body text or (http:multipart PART ...)");
        return NULL;
    }
    bool follow_redirects=false;
    if (atom->expr.len>=8u) {
        Atom *follow=atom->expr.elems[7];
        if (follow && follow->kind==ATOM_GROUNDED && follow->ground.gkind==GV_BOOL)
            follow_redirects=follow->ground.bval;
        else if (atom_is_symbol(follow,"True") || atom_is_symbol(follow,"true"))
            follow_redirects=true;
        else if (atom_is_symbol(follow,"False") || atom_is_symbol(follow,"false"))
            follow_redirects=false;
        else {
            snprintf(error, error_size, "follow-redirects must be Bool");
            return NULL;
        }
    }
    if (!io_valid_http_method(method)) {
        snprintf(error, error_size, "invalid HTTP method");
        return NULL;
    }
    if (!is_cred_url && !io_http_url(url)) {
        snprintf(error, error_size, "only http and https URLs are supported");
        return NULL;
    }
    size_t body_size = multipart ? 0u
        : body_atom->kind == ATOM_GROUNDED ? body_atom->ground.slen : strlen(body);
    if ((!is_cred_url && strlen(url) > 8192u) || body_size > 8u * 1024u * 1024u ||
        timeout_ms > INT_MAX || max_bytes >= INT_MAX) {
        snprintf(error, error_size, "HTTP request exceeds admission limits");
        return NULL;
    }
    if (multipart && (!strcmp(method, "GET") || !strcmp(method, "HEAD"))) {
        snprintf(error, error_size, "a multipart body needs a method that sends one, not GET or HEAD");
        return NULL;
    }
    char *cred_url = NULL;
    char *sanitized_url = NULL;
    char *cred_secret = NULL;
    if (is_cred_url && !io_credential_url(url_atom, follow_redirects,
                                          &cred_url, &sanitized_url, &cred_secret)) {
        snprintf(error, error_size, "credential URL reference is unavailable or outside its host scope");
        return NULL;
    }
    CettaIoRequest *request = cetta_malloc(sizeof(*request));
    memset(request, 0, sizeof(*request));
    request->retry_after = -1;
    request->method = io_strdup(method);
    request->url = is_cred_url ? cred_url : io_strdup(url);
    request->url_credential_secret = cred_secret;
    request->body = multipart ? cetta_fragment_copy("", 0u)
        : body_atom->kind == ATOM_GROUNDED ? atom_string_fragment(body_atom)
                                           : cetta_fragment_copy(body, body_size);
    if (!request->body) {
        free(sanitized_url);
        snprintf(error, error_size, "cannot allocate the HTTP request body");
        io_request_free(NULL, request);
        return NULL;
    }
    request->timeout_ms = timeout_ms;
    request->max_bytes = (size_t)max_bytes;
    request->follow_redirects = follow_redirects;
#if CETTA_BUILD_HTTP_PROVIDER_CURL
    if (multipart && !io_parse_multipart(body_atom, request, error, error_size)) {
        free(sanitized_url);
        io_request_free(NULL, request);
        return NULL;
    }
#else
    if (multipart) {
        free(sanitized_url);
        snprintf(error, error_size, "multipart bodies require the native HTTP provider");
        io_request_free(NULL, request);
        return NULL;
    }
#endif
    /* After follow-redirects, each of (http:timeouts ...) and either
     * (http:save PATH) or (http:binary) at most once, in either order. */
    bool timeouts = false;
    for (CettaExprIndex index = 8u; index < atom->expr.len; index++) {
        Atom *options = atom->expr.elems[index];
        if (options && options->kind == ATOM_EXPR && options->expr.len == 1u &&
            atom_is_symbol(options->expr.elems[0], "http:binary") &&
            !request->binary_response && !request->save_path) {
            request->binary_response = true;
            continue;
        }
        if (options && options->kind == ATOM_EXPR && options->expr.len == 2u &&
            atom_is_symbol(options->expr.elems[0], "http:save") &&
            !request->save_path && !request->binary_response) {
#if CETTA_BUILD_HTTP_PROVIDER_CURL
            if (!(request->save_path = io_parse_save_path(options))) {
                free(sanitized_url);
                snprintf(error, error_size,
                         "expected (http:save PATH), PATH a file in an existing directory");
                io_request_free(NULL, request); return NULL;
            }
            continue;
#else
            free(sanitized_url);
            snprintf(error, error_size, "saving a response requires the native HTTP provider");
            io_request_free(NULL, request); return NULL;
#endif
        }
        int64_t connect, first, idle;
        if (timeouts || !options || options->kind!=ATOM_EXPR ||
            (options->expr.len!=4u && options->expr.len!=5u) ||
            !atom_is_symbol(options->expr.elems[0],"http:timeouts") ||
            !io_nonnegative_int_arg(options->expr.elems[1],&connect) ||
            !io_nonnegative_int_arg(options->expr.elems[2],&first) ||
            !io_nonnegative_int_arg(options->expr.elems[3],&idle) ||
            connect>INT_MAX || first>INT_MAX || idle>INT_MAX) {
            free(sanitized_url);
            snprintf(error,error_size,
                     "expected (http:timeouts connect-ms first-byte-ms idle-ms) and (http:save PATH) or (http:binary), each at most once");
            io_request_free(NULL,request); return NULL;
        }
        timeouts = true;
#if CETTA_BUILD_HTTP_PROVIDER_EMSCRIPTEN
        if (connect || first || idle) {
            free(sanitized_url);
            snprintf(error,error_size,"independent HTTP timeouts require the native provider");
            io_request_free(NULL,request); return NULL;
        }
#endif
        if (options->expr.len==5u) {
            Atom *metadata=options->expr.elems[4];
            if (!atom_is_symbol(metadata,"retry-after")) {
                free(sanitized_url);
                snprintf(error,error_size,"expected retry-after response metadata option");
                io_request_free(NULL,request); return NULL;
            }
            request->response_metadata=true;
        }
        request->connect_timeout_ms=(uint32_t)connect;
        request->first_byte_timeout_ms=(uint32_t)first;
        request->idle_timeout_ms=(uint32_t)idle;
    }
    bool headers_ok = io_parse_headers(atom->expr.elems[3],
                                       is_cred_url ? sanitized_url : url,
                                       follow_redirects, &request->headers,
                                       error, error_size);
    free(sanitized_url);
    if (!headers_ok) {
        io_request_free(NULL, request);
        return NULL;
    }
    if (multipart) {
        for (CettaIoHeader *header = request->headers; header; header = header->next)
            if (!strcasecmp(header->key, "Content-Type")) {
                snprintf(error, error_size,
                         "a multipart body sets its own Content-Type, with its boundary");
                io_request_free(NULL, request);
                return NULL;
            }
    }
    return request;
}

static Atom *io_http_source(Arena *arena, const CettaIoRequest *request) {
    return atom_expr2(arena, atom_symbol(arena, "io:request"),
                      atom_int(arena, (int64_t)request->id));
}

static bool io_bytes_contain(const unsigned char *bytes, size_t size,
                             const char *pattern) {
    size_t pattern_size = pattern ? strlen(pattern) : 0u;
    if (!pattern_size || pattern_size > size || !bytes) return false;
    const unsigned char *cursor = bytes;
    size_t remaining = size;
    while (remaining >= pattern_size) {
        const unsigned char *candidate = memchr(
            cursor, (unsigned char)pattern[0], remaining - pattern_size + 1u);
        if (!candidate) return false;
        if (!memcmp(candidate, pattern, pattern_size)) return true;
        size_t consumed = (size_t)(candidate - cursor) + 1u;
        cursor += consumed;
        remaining -= consumed;
    }
    return false;
}

static bool io_response_has_credential(const CettaIoRequest *request,
                                       const unsigned char *bytes,
                                       size_t size) {
    if (request->response_credential_reflected) return true;
    if (request->url_credential_secret) {
        if (io_bytes_contain(bytes, size, request->url_credential_secret))
            return true;
        const char *suffix = io_url_secret_suffix(request->url_credential_secret);
        if (suffix && io_bytes_contain(bytes, size, suffix))
            return true;
    }
    for (CettaIoHeader *header = request->headers; header; header = header->next)
        if (header->credential_secret &&
            io_bytes_contain(bytes, size, header->credential_secret))
            return true;
    return false;
}

#if CETTA_BUILD_HTTP_PROVIDER_EMSCRIPTEN
static bool io_response_append(CettaIoRequest *request,
                               const char *data, size_t total) {
    if (!request->binary_response && total > 0u && memchr(data, '\0', total)) {
        request->response_has_nul = true;
        return false;
    }
    if (request->response_len > request->max_bytes ||
        total > request->max_bytes - request->response_len) {
        request->response_too_large = true;
        return false;
    }
    size_t needed = request->response_len + total + 1u;
    if (needed > request->response_cap) {
        size_t capacity = request->response_cap ? request->response_cap : 256u;
        while (capacity < needed) {
            if (capacity > SIZE_MAX / 2u) {
                capacity = needed;
                break;
            }
            capacity *= 2u;
        }
        request->response = cetta_realloc(request->response, capacity);
        request->response_cap = capacity;
    }
    if (total > 0u)
        memcpy(request->response + request->response_len, data, total);
    request->response_len += total;
    request->response[request->response_len] = '\0';
    return true;
}
#endif

/* Used by every build: an HTTP head can report a reflected credential. */
static Atom *io_http_text_error(Arena *arena, CettaIoRequest *request,
                                const char *reason) {
    return atom_error(arena, io_http_source(arena, request),
        atom_expr2(arena, atom_symbol(arena, "http:error"),
                   atom_symbol(arena, reason)));
}

#if CETTA_BUILD_HTTP_PROVIDER_CURL

static bool io_http_start(CettaIoRuntime *runtime, CettaIoRequest *request,
                          char *error, size_t error_size) {
    if (!runtime || !runtime->worker) {
        snprintf(error, error_size, "HTTP provider is unavailable");
        return false;
    }
    size_t count = 0;
    for (CettaIoHeader *h = request->headers; h; h = h->next) ++count;
    char **headers = cetta_malloc((count + 1) * sizeof(*headers));
    size_t i = 0;
    for (CettaIoHeader *h = request->headers; h; h = h->next) {
        size_t n = strlen(h->key) + strlen(h->value) + 3;
        headers[i] = cetta_malloc(n);
        /* libcurl sends an empty value only as "Name;": "Name:" takes the header out. */
        if (*h->value) snprintf(headers[i++], n, "%s: %s", h->key, h->value);
        else snprintf(headers[i++], n, "%s;", h->key);
    }
    /* A saved body must not hold a credential the request sends. */
    const char *guards[16];
    size_t guard_count = 0;
    if (request->url_credential_secret) {
        guards[guard_count++] = request->url_credential_secret;
        const char *suffix = io_url_secret_suffix(request->url_credential_secret);
        if (suffix && guard_count < 16u) guards[guard_count++] = suffix;
    }
    for (CettaIoHeader *h = request->headers; h && guard_count < 16u; h = h->next)
        if (h->credential_secret) guards[guard_count++] = h->credential_secret;
    CettaHttpRequest input = {
        .id=request->id, .method=request->method, .url=request->url,
        .headers=(const char *const *)headers, .header_count=count,
        .body_fragments=request->parts ? NULL : &request->body,
        .body_fragment_count=request->parts ? 0 : 1,
        .parts=request->parts, .part_count=request->part_count,
        .save_path=request->save_path,
        .save_guards=request->save_path && guard_count ? guards : NULL,
        .save_guard_count=request->save_path ? guard_count : 0,
        .timeout_ms=(uint32_t)request->timeout_ms,
        .connect_timeout_ms=request->connect_timeout_ms,
        .first_byte_timeout_ms=request->first_byte_timeout_ms,
        .idle_timeout_ms=request->idle_timeout_ms,
        .max_response_bytes=request->max_bytes, .follow_redirects=request->follow_redirects
    };
    CettaHttpWorkerStatus status = cetta_http_worker_submit(runtime->worker, &input);
    for (i = 0; i < count; ++i) {
        volatile char *p = headers[i];
        size_t n = strlen(headers[i]);
        while (n--) *p++ = 0;
        free(headers[i]);
    }
    free(headers);
    if (status != HTTP_WORKER_OK) {
        snprintf(error, error_size, "%s", status == HTTP_WORKER_FULL
            ? "HTTP queue capacity exceeded" : "HTTP request could not be admitted");
        return false;
    }
    return true;
}

static void io_http_pump(CettaIoRuntime *runtime, uint64_t selected_id) {
    if (!runtime || !runtime->worker || (!selected_id && runtime->ready_head)) return;
    CettaIoRequest *selected = selected_id ? io_request_find(runtime, selected_id) : NULL;
    if (selected_id && (!selected || selected->ready)) return;
    CettaHttpResult result;
    /* Transfer only the completion consumed by this poll. Unconsumed bodies
     * remain charged to the worker's aggregate budget. */
    while (selected_id ? cetta_http_worker_take_id(runtime->worker, selected_id, &result)
                       : cetta_http_worker_take(runtime->worker, &result)) {
        CettaIoRequest *request = io_request_find(runtime, result.id);
        if (!request) { cetta_http_result_free(&result); continue; }
        request->transport_code = result.transport_code;
        snprintf(request->transport_message, sizeof(request->transport_message),
                 "%s", curl_easy_strerror((CURLcode)result.transport_code));
        request->status = result.status;
        request->retry_after = result.retry_after;
        request->response_too_large = result.response_too_large;
        request->response_budget_exceeded = result.response_budget_exceeded;
        request->response_has_nul = result.body_size && memchr(result.body, 0, result.body_size);
        request->response = (char *)result.body;
        request->response_len = result.body_size;
        request->response_headers = result.header_lines;
        request->response_header_count = result.header_count;
        request->saved = result.saved;
        request->save_refused = result.save_refused;
        request->saved_bytes = result.saved_bytes;
        request->save_errno = result.save_errno;
        io_ready_append(runtime, request);
        return;
    }
}

#elif CETTA_BUILD_HTTP_PROVIDER_EMSCRIPTEN

static void io_fetch_abort(void *user_data) {
    CettaIoRequest *request = user_data;
    if (!request) return;
    request->abort_scheduled = false;
    emscripten_fetch_t *fetch = request->fetch;
    if (!fetch || request->provider_closing || request->ready) return;
    request->provider_closing = true;
    request->fetch = NULL;
    (void)emscripten_fetch_close(fetch);
    request->provider_closing = false;
    io_ready_append(request->runtime, request);
}

static void io_fetch_schedule_abort(CettaIoRequest *request) {
    if (!request || request->abort_scheduled || !request->fetch) return;
    request->abort_immediate = emscripten_set_immediate(
        io_fetch_abort, request);
    request->abort_scheduled = true;
}

static void io_fetch_progress(emscripten_fetch_t *fetch) {
    CettaIoRequest *request = fetch ? fetch->userData : NULL;
    if (!request || request->provider_closing ||
        request->response_too_large || request->response_has_nul ||
        request->transport_code != 0)
        return;
    if (fetch->dataOffset != (uint64_t)request->response_len ||
        fetch->numBytes > SIZE_MAX) {
        request->transport_code = 1;
        snprintf(request->transport_message,
                 sizeof(request->transport_message),
                 "noncontiguous browser response stream");
        io_fetch_schedule_abort(request);
        return;
    }
    if (!io_response_append(request, fetch->data, (size_t)fetch->numBytes))
        io_fetch_schedule_abort(request);
}

static void io_fetch_finish(emscripten_fetch_t *fetch, bool failed) {
    CettaIoRequest *request = fetch ? fetch->userData : NULL;
    if (!request || request->provider_closing) return;
    if (request->abort_scheduled) {
        emscripten_clear_immediate(request->abort_immediate);
        request->abort_scheduled = false;
    }
    request->status = fetch->status;
    if (failed && fetch->status == 0u && !request->response_too_large &&
        !request->response_has_nul && request->transport_code == 0) {
        request->transport_code = 1;
        snprintf(request->transport_message,
                 sizeof(request->transport_message), "%s",
                 "browser fetch failed");
    }
    request->fetch = NULL;
    (void)emscripten_fetch_close(fetch);
    io_ready_append(request->runtime, request);
}

static void io_fetch_success(emscripten_fetch_t *fetch) {
    io_fetch_finish(fetch, false);
}

static void io_fetch_error(emscripten_fetch_t *fetch) {
    io_fetch_finish(fetch, true);
}

static bool io_fetch_header_array(CettaIoRequest *request) {
    size_t count = 0u;
    for (CettaIoHeader *header = request->headers; header;
         header = header->next)
        count++;
    if (count > (SIZE_MAX - 1u) / 2u) return false;
    request->fetch_headers = cetta_malloc(sizeof(char *) * (2u * count + 1u));
    size_t index = 0u;
    for (CettaIoHeader *header = request->headers; header;
         header = header->next) {
        request->fetch_headers[index++] = header->key;
        request->fetch_headers[index++] = header->value;
    }
    request->fetch_headers[index] = NULL;
    return true;
}

static bool io_http_start(CettaIoRuntime *runtime, CettaIoRequest *request,
                          char *error, size_t error_size) {
    /* Emscripten's XHR backend cannot suppress redirects. Refuse before any
     * networking unless the caller has explicitly opted into following. */
    if (!request->follow_redirects) {
        snprintf(error, error_size, "browser HTTP requires explicit follow-redirects=true");
        return false;
    }
    if (!runtime) {
        snprintf(error, error_size, "HTTP provider is unavailable");
        return false;
    }
    if (!io_fetch_header_array(request)) {
        snprintf(error, error_size, "cannot allocate HTTP headers");
        return false;
    }
    emscripten_fetch_attr_t attributes;
    emscripten_fetch_attr_init(&attributes);
    snprintf(attributes.requestMethod, sizeof(attributes.requestMethod), "%s",
             request->method);
    attributes.userData = request;
    attributes.attributes = EMSCRIPTEN_FETCH_LOAD_TO_MEMORY |
                            EMSCRIPTEN_FETCH_STREAM_DATA;
    attributes.timeoutMSecs = (uint32_t)request->timeout_ms;
    attributes.onsuccess = io_fetch_success;
    attributes.onerror = io_fetch_error;
    attributes.onprogress = io_fetch_progress;
    attributes.requestHeaders = request->fetch_headers;
    if (request->body->size) {
        attributes.requestData = (const char *)request->body->bytes;
        attributes.requestDataSize = request->body->size;
    }
    request->runtime = runtime;
    request->fetch = emscripten_fetch(&attributes, request->url);
    if (!request->fetch) {
        snprintf(error, error_size, "browser fetch could not start");
        return false;
    }
    return true;
}

static void io_http_pump(CettaIoRuntime *runtime, uint64_t selected_id) {
    (void)runtime;
    (void)selected_id;
}

#else

static bool io_http_start(CettaIoRuntime *runtime, CettaIoRequest *request,
                          char *error, size_t error_size) {
    (void)runtime;
    (void)request;
    snprintf(error, error_size,
             "cetta built without HTTP support (rebuild with ENABLE_HTTP=1)");
    return false;
}

static void io_http_pump(CettaIoRuntime *runtime, uint64_t selected_id) {
    (void)runtime;
    (void)selected_id;
}

#endif

#if CETTA_BUILD_HTTP_PROVIDER_CURL
typedef struct {
    size_t response_size;
    bool terminal, complete;
} CettaIoHttpSnapshot;

static CettaHttpReadStatus io_http_request_read(CettaIoRuntime *runtime,
        CettaIoRequest *request, size_t offset, size_t max_bytes,
        CettaHttpRead *out) {
    if (!request->ready)
        return cetta_http_worker_read(runtime->worker, request->id, offset,
                                      max_bytes, out);
    if (!out || max_bytes > CETTA_HTTP_READ_MAX_BYTES)
        return HTTP_READ_INVALID;
    memset(out, 0, sizeof(*out));
    if (offset > request->response_len) return HTTP_READ_OFFSET;
    unsigned char *copy = malloc(max_bytes + 1u);
    if (!copy) return HTTP_READ_NOMEM;
    size_t size = request->response_len - offset;
    if (size > max_bytes) size = max_bytes;
    if (size) memcpy(copy, request->response + offset, size);
    copy[size] = 0;
    *out = (CettaHttpRead){.id=request->id, .offset=offset, .bytes=copy,
        .bytes_size=size, .response_size=request->response_len,
        .terminal=true,
        .complete=request->transport_code==0 && !request->response_too_large &&
                  !request->response_budget_exceeded};
    return HTTP_READ_OK;
}

static size_t io_http_credential_guard(const CettaIoRequest *request) {
    size_t longest = 0u;
    if (request->url_credential_secret) {
        size_t size = strlen(request->url_credential_secret);
        if (size > longest) longest = size;
    }
    for (CettaIoHeader *header = request->headers; header; header = header->next)
        if (header->credential_secret) {
            size_t size = strlen(header->credential_secret);
            if (size > longest) longest = size;
        }
    return longest ? longest - 1u : 0u;
}

static void io_http_inspect_utf8(CettaIoRequest *request, unsigned char byte,
                                 size_t position) {
    if (request->response_utf8_invalid) return;
    if (!request->response_utf8_remaining) {
        if (byte <= 0x7fu) {
            if (!byte) request->response_has_nul = true;
            request->response_utf8_prefix = position + 1u;
        } else if (byte >= 0xc2u && byte <= 0xdfu) {
            request->response_utf8_value = byte & 0x1fu;
            request->response_utf8_min = 0x80u;
            request->response_utf8_remaining = 1u;
        } else if (byte >= 0xe0u && byte <= 0xefu) {
            request->response_utf8_value = byte & 0x0fu;
            request->response_utf8_min = 0x800u;
            request->response_utf8_remaining = 2u;
        } else if (byte >= 0xf0u && byte <= 0xf4u) {
            request->response_utf8_value = byte & 0x07u;
            request->response_utf8_min = 0x10000u;
            request->response_utf8_remaining = 3u;
        } else request->response_utf8_invalid = true;
        return;
    }
    if (byte < 0x80u || byte > 0xbfu) {
        request->response_utf8_invalid = true;
        return;
    }
    request->response_utf8_value =
        (request->response_utf8_value << 6u) | (uint32_t)(byte & 0x3fu);
    if (--request->response_utf8_remaining) return;
    uint32_t value = request->response_utf8_value;
    if (value < request->response_utf8_min || value > 0x10ffffu ||
        (value >= 0xd800u && value <= 0xdfffu)) {
        request->response_utf8_invalid = true;
        return;
    }
    request->response_utf8_prefix = position + 1u;
}

/* Inspect each raw response byte once on the evaluator thread. Credential
 * windows overlap by the longest-secret length minus one, so a match divided
 * across worker snapshots is still found before any matching byte is exposed. */
static bool io_http_inspect(CettaIoRuntime *runtime, CettaIoRequest *request,
                            CettaIoHttpSnapshot *snapshot,
                            CettaHttpReadStatus *failure) {
    CettaHttpRead metadata = {0};
    *failure = io_http_request_read(runtime, request, 0u, 0u, &metadata);
    if (*failure != HTTP_READ_OK) return false;
    *snapshot = (CettaIoHttpSnapshot){metadata.response_size,
                                     metadata.terminal, metadata.complete};
    cetta_http_read_free(&metadata);
    if (request->response_inspected > snapshot->response_size) {
        *failure = HTTP_READ_OFFSET;
        return false;
    }
    size_t guard = io_http_credential_guard(request);
    while (request->response_inspected < snapshot->response_size) {
        size_t cursor = request->response_inspected;
        size_t overlap = cursor < guard ? cursor : guard;
        size_t start = cursor - overlap;
        size_t capacity = CETTA_HTTP_READ_MAX_BYTES - overlap;
        size_t remaining = snapshot->response_size - cursor;
        size_t fresh = remaining < capacity ? remaining : capacity;
        size_t end = cursor + fresh;
        CettaHttpRead part = {0};
        *failure = io_http_request_read(runtime, request, start, end - start,
                                        &part);
        if (*failure != HTTP_READ_OK || part.bytes_size != end - start) {
            cetta_http_read_free(&part);
            if (*failure == HTTP_READ_OK) *failure = HTTP_READ_OFFSET;
            return false;
        }
        if (io_response_has_credential(request, part.bytes, part.bytes_size))
            request->response_credential_reflected = true;
        for (size_t index = cursor; index < end; ++index)
            io_http_inspect_utf8(request, part.bytes[index - start], index);
        request->response_inspected = end;
        cetta_http_read_free(&part);
    }
    return true;
}

/* Credential withholding is counted in raw bytes and can land inside an
 * otherwise valid scalar. Move that exposure boundary back to the scalar's
 * lead byte; at most three preceding bytes need inspection. */
static bool io_http_round_utf8_boundary(CettaIoRuntime *runtime,
        CettaIoRequest *request, size_t utf8_prefix, size_t *safe,
        CettaHttpReadStatus *failure) {
    if (!*safe || *safe >= utf8_prefix) return true;
    size_t start = *safe > 3u ? *safe - 3u : 0u;
    CettaHttpRead part = {0};
    *failure = io_http_request_read(runtime, request, start,
                                    *safe - start + 1u, &part);
    if (*failure != HTTP_READ_OK || part.bytes_size != *safe - start + 1u) {
        cetta_http_read_free(&part);
        if (*failure == HTTP_READ_OK) *failure = HTTP_READ_OFFSET;
        return false;
    }
    while (*safe > start) {
        unsigned char byte = part.bytes[*safe - start];
        if (byte < 0x80u || byte > 0xbfu) break;
        --*safe;
    }
    cetta_http_read_free(&part);
    return true;
}
#endif

static Atom *io_http_read(CettaIoRuntime *runtime, Arena *arena,
                          Atom *head, Atom **args, uint32_t nargs) {
    int64_t signed_id, signed_offset, signed_max;
    if (nargs != 3u ||
        !io_nonnegative_int_arg(args[0], &signed_id) || !signed_id ||
        !io_nonnegative_int_arg(args[1], &signed_offset) ||
        !io_nonnegative_int_arg(args[2], &signed_max) || !signed_max ||
        (uint64_t)signed_offset > SIZE_MAX ||
        (uint64_t)signed_max > CETTA_HTTP_READ_MAX_BYTES)
        return io_error(arena, head, args, nargs,
            "expected (io:http-read positive-id nonnegative-byte-offset positive-max-bytes<=65536)");
    CettaIoRequest *request = io_request_known(runtime, (uint64_t)signed_id);
    if (!request)
        return atom_expr2(arena, atom_symbol(arena, "io:unknown"),
                          atom_int(arena, signed_id));
    if (request->provider != IO_HTTP)
        return io_error(arena, head, args, nargs,
                        "io:http-read requires an HTTP request handle");
#if CETTA_BUILD_HTTP_PROVIDER_CURL
    if (!runtime || !runtime->worker)
        return io_error(arena, head, args, nargs,
                        "native HTTP incremental reads are unavailable");
    CettaIoHttpSnapshot snapshot = {0};
    CettaHttpReadStatus failure = HTTP_READ_OK;
    if (!io_http_inspect(runtime, request, &snapshot, &failure)) {
        if (failure == HTTP_READ_UNKNOWN)
            return atom_expr2(arena, atom_symbol(arena, "io:unknown"),
                              atom_int(arena, signed_id));
        return io_error(arena, head, args, nargs,
                        failure == HTTP_READ_NOMEM ? "out of memory reading HTTP response" :
                        "HTTP response snapshot is unavailable");
    }
    if (request->response_credential_reflected)
        return io_http_text_error(arena, request, "credential-in-response");
    if (request->response_has_nul)
        return io_http_text_error(arena, request, "non-text-response");
    if (request->response_utf8_invalid ||
        (snapshot.complete && request->response_utf8_remaining))
        return io_http_text_error(arena, request, "non-utf8-response");

    size_t guard = io_http_credential_guard(request);
    size_t raw_safe = snapshot.response_size;
    if (!snapshot.complete && guard)
        raw_safe = raw_safe > guard ? raw_safe - guard : 0u;
    size_t safe = request->response_utf8_prefix < raw_safe
        ? request->response_utf8_prefix : raw_safe;
    if (!io_http_round_utf8_boundary(runtime, request,
            request->response_utf8_prefix, &safe, &failure))
        return io_error(arena, head, args, nargs,
                        failure == HTTP_READ_NOMEM ? "out of memory reading HTTP response" :
                        "HTTP response snapshot is unavailable");
    size_t offset = (size_t)signed_offset;
    size_t maximum = (size_t)signed_max;
    if (offset > safe)
        return io_error(arena, head, args, nargs,
                        "HTTP byte offset exceeds the currently readable prefix");
    size_t available = safe - offset;
    bool caller_limited = available > maximum;
    if (available > maximum) available = maximum;
    CettaHttpRead part = {0};
    failure = io_http_request_read(runtime, request, offset, available, &part);
    if (failure != HTTP_READ_OK || part.bytes_size != available) {
        cetta_http_read_free(&part);
        return io_error(arena, head, args, nargs,
                        "HTTP response changed while copying a readable prefix");
    }
    if (available && part.bytes[0] >= 0x80u && part.bytes[0] <= 0xbfu) {
        cetta_http_read_free(&part);
        return io_error(arena, head, args, nargs,
                        "HTTP byte offset is not a UTF-8 boundary");
    }
    size_t emit = 0u;
    while (emit < available) {
        unsigned char byte = part.bytes[emit];
        size_t width = byte <= 0x7fu ? 1u : byte <= 0xdfu ? 2u :
                       byte <= 0xefu ? 3u : 4u;
        if (width > available - emit) break;
        emit += width;
    }
    if (available && !emit && caller_limited) {
        cetta_http_read_free(&part);
        return io_error(arena, head, args, nargs,
                        "HTTP max-bytes cannot contain the next UTF-8 scalar");
    }
    const char *phase = !snapshot.terminal ? "waiting" :
                        snapshot.complete ? "complete" : "failed";
    Atom *items[] = {atom_symbol(arena, "http:chunk"),
        atom_int(arena, (int64_t)(offset + emit)),
        atom_string_n(arena, (const char *)part.bytes, emit),
        atom_symbol(arena, phase)};
    Atom *result = atom_expr(arena, items, 4u);
    cetta_http_read_free(&part);
    return result;
#else
    (void)request;
    return io_error(arena, head, args, nargs,
                    "incremental HTTP reads require the native provider");
#endif
}

static uint64_t io_now_ms(void) {
    struct timespec now; clock_gettime(CLOCK_MONOTONIC, &now);
    return (uint64_t)now.tv_sec * 1000u + (uint64_t)now.tv_nsec / 1000000u;
}

#ifdef __linux__
static void io_file_pump(CettaIoRequest *request) {
    union { struct inotify_event alignment; char bytes[4096]; } buffer;
    ssize_t size;
    while ((size = read(request->file_fd, buffer.bytes, sizeof(buffer.bytes))) > 0) {
        for (size_t offset = 0; offset + sizeof(struct inotify_event) <= (size_t)size;) {
            struct inotify_event *event = (struct inotify_event *)(buffer.bytes + offset);
            if (event->len > (size_t)size - offset - sizeof(*event)) return;
            bool named = false;
            for (size_t i = 0; !named && i < request->file_name_count; ++i)
                if (event->len && !strcmp(request->file_names[i], event->name)) named = true;
            bool selected = (event->mask & (IN_Q_OVERFLOW | IN_DELETE_SELF | IN_MOVE_SELF | IN_IGNORED)) ||
                (request->file_except ? !named : !request->file_name_count || named);
            if (selected) {
                request->file_mask = event->mask;
                request->file_name = io_strdup(event->len ? event->name : "");
                return;
            }
            offset += sizeof(*event) + event->len;
        }
    }
}
#endif

static void io_ws_pump(CettaIoRuntime *runtime, CettaIoRequest *r) {
    if (r->ws_operation == WS_LISTEN || r->ws_operation == WS_STOP) {
        io_ready_append(runtime, r);
        return;
    }
    if (r->ws_operation == WS_ACCEPT) {
        CettaIoWsListener *listener = io_ws_listener_find(runtime, r->ws_id);
        if (listener && !r->ws_accepted) r->ws_accepted = cetta_ws_listener_take(listener->listener);
        if (!listener || r->ws_accepted) io_ready_append(runtime, r);
        return;
    }
    CettaIoWs *entry = io_ws_find(runtime, r->ws_id);
    if (!entry) { io_ready_append(runtime, r); return; }
    CettaWsState state = cetta_ws_state(entry->connection, NULL);
    bool ready = false;
    switch (r->ws_operation) {
    case WS_CONNECT:
        if (r->ws_transport_posix_direct && state == CETTA_WS_OPEN) {
#ifndef __EMSCRIPTEN__
            int hfd = cetta_tcp_take_handoff_fd(entry->connection);
            CettaIoDirectSocket *ds = hfd >= 0 ? calloc(1, sizeof(*ds)) : NULL;
            if (ds) {
                *ds = (CettaIoDirectSocket){
                    .id = r->ws_id,
                    .fd = hfd,
                    .is_listener = false,
                    .structured_errors = r->ws_structured_errors,
                    .next = runtime->direct_sockets,
                };
                runtime->direct_sockets = ds;
                io_ws_drop(runtime, r->ws_id);
                r->ws_direct_connected = true;
                ready = true;
                break;
            }
            if (hfd >= 0) close(hfd);
#endif
        }
        ready = state != CETTA_WS_CONNECTING;
        break;
    case WS_RECEIVE:
        if (r->ws_tcp && entry->tcp_framing == CETTA_TCP_BYTES) {
            size_t limit = r->max_bytes ? r->max_bytes : entry->max_bytes;
            r->ws_has_text = cetta_ws_take_bytes(entry->connection, limit, &r->ws_text, &r->ws_text_len);
        } else {
            r->ws_has_text = cetta_ws_take_ex(entry->connection, &r->ws_text, &r->ws_text_len, &r->ws_is_binary);
        }
        ready = r->ws_has_text || state == CETTA_WS_CLOSED ||
            (r->ws_tcp && cetta_tcp_shutdown_done(entry->connection, CETTA_TCP_SHUT_RD));
        break;
    case WS_SEND:
        if (r->ws_tcp) {
            CettaTcpSendStatus status = cetta_tcp_send_status(entry->connection, r->ws_position, NULL);
            ready = !r->ws_position || status != CETTA_TCP_SEND_PENDING || state == CETTA_WS_CLOSED;
        } else {
            ready = !r->ws_position || cetta_ws_sent(entry->connection, r->ws_position) ||
                state == CETTA_WS_CLOSED;
        }
        break;
    case WS_PING:
        ready = !r->ws_position || cetta_ws_sent(entry->connection, r->ws_position) ||
            state == CETTA_WS_CLOSED;
        break;
    case WS_SHUTDOWN:
        ready = cetta_tcp_shutdown_done(entry->connection, r->ws_shutdown_how) ||
            state == CETTA_WS_CLOSED;
        break;
    case WS_CLOSE: ready = state == CETTA_WS_CLOSED; break;
    default: break;
    }
    if (ready) io_ready_append(runtime, r);
}

#ifndef __EMSCRIPTEN__
static void io_direct_pump(CettaIoRuntime *runtime, CettaIoRequest *r) {
    if (r->ready) return;
    if (r->direct_op == DIRECT_LISTEN || r->direct_op == DIRECT_STOP ||
        r->direct_op == DIRECT_SHUTDOWN || r->direct_op == DIRECT_CLOSE ||
        r->direct_op == DIRECT_RECEIVE_INTO || r->direct_op == DIRECT_SEND_FROM) {
        io_ready_append(runtime, r);
        return;
    }
    if (r->direct_op == DIRECT_ACCEPT) {
        CettaIoDirectSocket *l = io_direct_find(runtime, r->direct_id);
        if (!l || !l->is_listener) {
            r->direct_listen_closed = true;
            io_ready_append(runtime, r);
            return;
        }
        struct sockaddr_storage addr;
        socklen_t addrlen = sizeof(addr);
        int cfd;
        do {
            cfd = accept4(l->fd, (struct sockaddr *)&addr, &addrlen, SOCK_NONBLOCK | SOCK_CLOEXEC);
        } while (cfd < 0 && errno == EINTR);
        if (cfd >= 0) {
            char serv[NI_MAXSERV];
            if (getnameinfo((struct sockaddr *)&addr, addrlen,
                            r->direct_peer_host, (socklen_t)sizeof(r->direct_peer_host),
                            serv, (socklen_t)sizeof(serv),
                            NI_NUMERICHOST | NI_NUMERICSERV) == 0) {
                r->direct_peer_port = (unsigned)strtoul(serv, NULL, 10);
            } else {
                snprintf(r->direct_peer_host, sizeof(r->direct_peer_host), "unknown");
                r->direct_peer_port = 0u;
            }
            r->direct_accepted_fd = cfd;
            io_ready_append(runtime, r);
            return;
        }
        int err = errno;
        if (err == EAGAIN || err == EWOULDBLOCK) {
            if (r->direct_nowait) {
                r->direct_would_block = true;
                io_ready_append(runtime, r);
            }
            return;
        }
        r->direct_errno = err;
        char ebuf[128];
        snprintf(r->direct_err_detail, sizeof(r->direct_err_detail), "%s",
                 io_direct_errno_text(err, ebuf, sizeof(ebuf)));
        io_ready_append(runtime, r);
        return;
    }
    if (r->direct_op == DIRECT_RECEIVE) {
        CettaIoDirectSocket *s = io_direct_find(runtime, r->direct_id);
        if (!s || s->is_listener) {
            r->direct_errno = EBADF;
            snprintf(r->direct_err_detail, sizeof(r->direct_err_detail), "Bad file descriptor");
            io_ready_append(runtime, r);
            return;
        }
        size_t cap = runtime->value_byte_limit ? runtime->value_byte_limit : (16u * 1024u * 1024u);
        size_t want = r->max_bytes && r->max_bytes <= cap ? r->max_bytes : cap;
        uint8_t *tmp = malloc(want);
        if (!tmp) {
            r->direct_errno = ENOMEM;
            snprintf(r->direct_err_detail, sizeof(r->direct_err_detail), "Out of memory");
            io_ready_append(runtime, r);
            return;
        }
        ssize_t n;
        do {
            n = recv(s->fd, tmp, want, MSG_DONTWAIT);
        } while (n < 0 && errno == EINTR);
        if (n > 0) {
            size_t got = (size_t)n;
            if (got < want) {
                uint8_t *shrunk = realloc(tmp, got);
                if (shrunk) tmp = shrunk;
            }
            r->direct_buf = tmp;
            r->direct_len = got;
            io_ready_append(runtime, r);
            return;
        }
        free(tmp);
        if (n == 0) {
            /* Clean peer FIN (read EOF): keep s->fd open so the write half
             * remains usable independently until local shutdown/close. */
            s->read_eof = true;
            r->direct_eof = true;
            io_ready_append(runtime, r);
            return;
        }
        int err = errno;
        if (err == EAGAIN || err == EWOULDBLOCK) {
            if (r->direct_nowait) {
                r->direct_would_block = true;
                io_ready_append(runtime, r);
            }
            return;
        }
        r->direct_errno = err;
        char ebuf[128];
        snprintf(r->direct_err_detail, sizeof(r->direct_err_detail), "%s",
                 io_direct_errno_text(err, ebuf, sizeof(ebuf)));
        io_ready_append(runtime, r);
        return;
    }
    if (r->direct_op == DIRECT_SEND) {
        CettaIoDirectSocket *s = io_direct_find(runtime, r->direct_id);
        if (!s || s->is_listener) {
            free(r->direct_buf); r->direct_buf = NULL;
            r->direct_errno = EBADF;
            snprintf(r->direct_err_detail, sizeof(r->direct_err_detail), "Bad file descriptor");
            io_ready_append(runtime, r);
            return;
        }
        if (r->direct_nowait) {
            ssize_t n;
            const void *src = r->direct_buf ? (const void *)r->direct_buf : (const void *)"";
            do {
                n = send(s->fd, src, r->direct_len, MSG_DONTWAIT | MSG_NOSIGNAL);
            } while (n < 0 && errno == EINTR);
            free(r->direct_buf); r->direct_buf = NULL;
            if (n >= 0) {
                r->direct_offset = (size_t)n;
                io_ready_append(runtime, r);
                return;
            }
            int err = errno;
            if (err == EAGAIN || err == EWOULDBLOCK) {
                r->direct_would_block = true;
                io_ready_append(runtime, r);
                return;
            }
            r->direct_errno = err;
            char ebuf[128];
            snprintf(r->direct_err_detail, sizeof(r->direct_err_detail), "%s",
                     io_direct_errno_text(err, ebuf, sizeof(ebuf)));
            io_ready_append(runtime, r);
            return;
        }
        while (r->direct_offset < r->direct_len) {
            if (r->direct_deadline_ms && io_now_ms() >= r->direct_deadline_ms) {
                free(r->direct_buf); r->direct_buf = NULL;
                r->direct_timed_out = true;
                io_ready_append(runtime, r);
                return;
            }
            ssize_t n;
            do {
                n = send(s->fd, r->direct_buf + r->direct_offset,
                         r->direct_len - r->direct_offset, MSG_DONTWAIT | MSG_NOSIGNAL);
            } while (n < 0 && errno == EINTR);
            if (n > 0) {
                r->direct_offset += (size_t)n;
                continue;
            }
            int err = (n == 0) ? EAGAIN : errno;
            if (err == EAGAIN || err == EWOULDBLOCK) {
                if (r->direct_deadline_ms && io_now_ms() >= r->direct_deadline_ms) {
                    free(r->direct_buf); r->direct_buf = NULL;
                    r->direct_timed_out = true;
                    io_ready_append(runtime, r);
                }
                return;
            }
            free(r->direct_buf); r->direct_buf = NULL;
            r->direct_errno = err;
            char ebuf[128];
            snprintf(r->direct_err_detail, sizeof(r->direct_err_detail), "%s",
                     io_direct_errno_text(err, ebuf, sizeof(ebuf)));
            io_ready_append(runtime, r);
            return;
        }
        free(r->direct_buf); r->direct_buf = NULL;
        io_ready_append(runtime, r);
        return;
    }
    if (r->direct_op == DIRECT_WATCH) {
        size_t count = r->direct_watch_count;
        if (count == 0u) return;
        struct pollfd stack_pfds[64];
        struct pollfd *pfds = count <= 64u ? stack_pfds : calloc(count, sizeof(*pfds));
        if (!pfds) return;
        bool any_ready = false;
        size_t live = 0u;
        for (size_t i = 0; i < count; ++i) {
            CettaIoDirectSocket *s = io_direct_find(runtime, r->direct_watch[i].handle_id);
            if (!s || s->fd < 0) {
                r->direct_watch[i].revents = POLLNVAL;
                pfds[i].fd = -1;
                pfds[i].events = 0;
                pfds[i].revents = 0;
                any_ready = true;
            } else {
                r->direct_watch[i].revents = 0;
                pfds[i].fd = s->fd;
                pfds[i].events = r->direct_watch[i].events;
                pfds[i].revents = 0;
                live++;
            }
        }
        if (live > 0u) {
            int pr;
            do {
                pr = poll(pfds, (nfds_t)count, 0);
            } while (pr < 0 && errno == EINTR);
            if (pr > 0) {
                for (size_t i = 0; i < count; ++i) {
                    if (pfds[i].fd >= 0 && pfds[i].revents != 0) {
                        r->direct_watch[i].revents = pfds[i].revents;
                        any_ready = true;
                    }
                }
            }
        }
        if (pfds != stack_pfds) free(pfds);
        if (any_ready) io_ready_append(runtime, r);
    }
}
#endif

static int io_timer_order(const void *left, const void *right) {
    const CettaIoRequest *a = *(CettaIoRequest *const *)left;
    const CettaIoRequest *b = *(CettaIoRequest *const *)right;
    if (a->timer_due != b->timer_due) return a->timer_due < b->timer_due ? -1 : 1;
    return a->id < b->id ? -1 : a->id > b->id;
}

/* Timers end in the order in which they were due. */
static void io_timers_pump(CettaIoRuntime *runtime, uint64_t now) {
    size_t due = 0, n = 0;
    for (const CettaIoRequest *r = runtime->requests; r; r = r->next)
        due += r->provider == IO_TIMER && !r->ready && now >= r->timer_due;
    if (!due) return;
    CettaIoRequest **ended = cetta_malloc(due * sizeof(*ended));
    for (CettaIoRequest *r = runtime->requests; r; r = r->next)
        if (r->provider == IO_TIMER && !r->ready && now >= r->timer_due) ended[n++] = r;
    if (n > 1) qsort(ended, n, sizeof(*ended), io_timer_order);
    for (size_t i = 0; i < n; i++) io_ready_append(runtime, ended[i]);
    free(ended);
}

static int io_id_compare(const void *left, const void *right) {
    uint64_t a = *(const uint64_t *)left, b = *(const uint64_t *)right;
    return (a > b) - (a < b);
}

static bool io_interested(const CettaIoInterest *interest, uint64_t id) {
    return bsearch(&id, interest->ids, interest->count, sizeof(id), io_id_compare) != NULL;
}

/* This is the same non-consuming observation as io:wait-ready on a set
 * of IDs. Snapshot once, even if an owner collects its result before the
 * rule runs. Only older IDs can be named, so observers can themselves
 * be observed in submission order without a fixed-point search. */
static void io_observe_ready(CettaIoRuntime *runtime, CettaIoRequest *pending, uint64_t now) {
    for (CettaIoRequest *r = pending; r; r = r->interest->next) {
        CettaIoInterest *interest = r->interest;
        for (const CettaIoRequest *answer = runtime->ready_head; answer; answer = answer->ready_next)
            if (io_interested(interest, answer->id))
                interest->ids[interest->count + interest->found++] = answer->id;
        if (interest->found || now >= r->timer_due)
            io_ready_append(runtime, r);
    }
}

static void io_pump(CettaIoRuntime *runtime) {
    CettaIoRequest *pending = NULL;
    for (CettaIoWsListener *listener = runtime->listeners; listener; listener = listener->next)
        cetta_ws_listener_pump(listener->listener);
    for (CettaIoRequest *r = runtime->requests; r; r = r->next) {
        if (r->ready || r->ending) continue;
        /* Requests are newest first. Collect only selected HTTP answers:
         * an unrelated unread result can keep the general pump quiet. */
        if (r->interest) {
            r->interest->next = pending;
            pending = r;
        } else if (pending && r->provider == IO_HTTP && !r->to) {
            for (CettaIoRequest *w = pending; w; w = w->interest->next)
                if (io_interested(w->interest, r->id)) {
                    io_http_pump(runtime, r->id);
                    break;
                }
        }
        if (r->provider == IO_SIWC && cetta_siwc_ready(r->siwc)) io_ready_append(runtime, r);
        if (r->provider == IO_WS) io_ws_pump(runtime, r);
#ifndef __EMSCRIPTEN__
        if (r->provider == IO_TCP_DIRECT) io_direct_pump(runtime, r);
#ifdef __linux__
        if (r->provider == IO_FILE) {
            io_file_pump(r);
            if (r->file_name) io_ready_append(runtime, r);
        }
#endif
        if (r->provider == IO_CWP || r->provider == IO_SPACE) {
            cetta_ipc_client_pump(r->ipc);
            if (cetta_ipc_client_ready(r->ipc)) io_ready_append(runtime, r);
        }
        if (r->provider == IO_NOTICE &&
            cetta_host_notice_generation() != r->notice_generation) io_ready_append(runtime, r);
        if (r->provider == IO_PROCESS &&
            cetta_proc_owner_status(runtime->process_owner, r->id, &r->process_status) &&
            r->process_status.finished) io_ready_append(runtime, r);
#endif
    }
    uint64_t now = io_now_ms();
    io_timers_pump(runtime, now);
    io_observe_ready(runtime, pending, now);
}

/* The turn in which the answers are written.  What ends from now on needs another. */
static Atom *io_post_form(WaitingWork *work, Arena *arena, TermUniverse *universe) {
    (void)universe;
    CettaIoRuntime *runtime =
        (CettaIoRuntime *)((char *)work - offsetof(CettaIoRuntime, post));
    atomic_store_explicit(&runtime->posted, false, memory_order_release);
    return atom_expr2(arena, atom_symbol_id(arena, g_builtin_syms.lib_io_deliver),
                      atom_unit(arena));
}

static void io_post_drop(WaitingWork *work) {
    (void)work;
}

CettaIoRuntime *cetta_io_runtime_new(void) {
    return cetta_io_runtime_new_with_value_limit(CETTA_ATOM_WIRE_BYTES);
}
void cetta_io_runtime_set_library_context(CettaIoRuntime *runtime, struct CettaLibraryContext *ctx) {
    if (runtime) runtime->library_ctx = ctx;
}
CettaIoRuntime *cetta_io_runtime_new_with_value_limit(size_t maximum_bytes) {
    CettaIoRuntime *runtime = cetta_malloc(sizeof(*runtime));
    memset(runtime, 0, sizeof(*runtime));
    runtime->next_id = 1u;
    runtime->value_byte_limit = maximum_bytes;
    runtime->post = (WaitingWork){.form = io_post_form, .drop = io_post_drop};
#ifndef __EMSCRIPTEN__
    if (pipe2(runtime->wakeup, O_CLOEXEC | O_NONBLOCK)) { free(runtime); return NULL; }
    runtime->process_owner = cetta_proc_owner_new(runtime->wakeup[1]);
    runtime->notice_registration = cetta_host_notice_register(runtime->wakeup[1]);
#endif
#if CETTA_BUILD_HTTP_PROVIDER_CURL
    (void)cetta_http_worker_new(NULL, NULL, &runtime->worker);
#ifndef __EMSCRIPTEN__
    cetta_http_worker_set_wakeup_fd(runtime->worker, runtime->wakeup[1]);
#endif
#endif
    return runtime;
}

void cetta_io_runtime_free(CettaIoRuntime *runtime) {
    if (!runtime) return;
#ifndef __EMSCRIPTEN__
    if (runtime->library_ctx)
        waiting_work_leave(&runtime->post,
                           cetta_library_context_universe(runtime->library_ctx));
    cetta_host_notice_unregister(runtime->notice_registration);
#endif
    CettaIoRequest *request = runtime->requests;
    while (request) {
        CettaIoRequest *next = request->next;
        io_request_free(runtime, request);
        request = next;
    }
    while (runtime->ws) io_ws_drop(runtime, runtime->ws->id);
    while (runtime->listeners) io_ws_listener_drop(runtime, runtime->listeners->id);
    while (runtime->direct_sockets) io_direct_detach_and_close(runtime, runtime->direct_sockets->id);
#if CETTA_BUILD_HTTP_PROVIDER_CURL
    cetta_http_worker_free(runtime->worker);
#endif
#ifndef __EMSCRIPTEN__
    cetta_proc_owner_free(runtime->process_owner);
    close(runtime->wakeup[0]); close(runtime->wakeup[1]);
#endif
    free(runtime);
}

static Atom *io_capabilities(CettaIoRuntime *runtime, Arena *arena,
                             Atom *head, Atom **args, uint32_t nargs) {
    if (!io_zero_arg_ok(args, nargs))
        return io_error(arena, head, args, nargs,
                        "expected: (io:capabilities)");
    Atom *providers[16]; size_t count = 0;
    if (runtime && cetta_siwc_available()) providers[count++] = atom_symbol(arena, "siwc");
#if CETTA_BUILD_HTTP_PROVIDER_CURL
    if (runtime && runtime->worker) providers[count++] = atom_symbol(arena, "http");
#elif CETTA_BUILD_HTTP_PROVIDER_EMSCRIPTEN
    if (runtime) providers[count++] = atom_symbol(arena, "http");
#endif
#ifndef __EMSCRIPTEN__
    if (runtime) {
        if (runtime->process_owner) providers[count++] = atom_symbol(arena, "proc");
        providers[count++] = atom_symbol(arena, "timer");
        providers[count++] = atom_symbol(arena, "cwp");
        providers[count++] = atom_symbol(arena, "space");
        if (runtime->notice_registration) providers[count++] = atom_symbol(arena, "host-notice");
#ifdef __linux__
        providers[count++] = atom_symbol(arena, "file-watch");
#endif
#if CETTA_BUILD_HTTP_PROVIDER_CURL
        providers[count++] = atom_symbol(arena, "ws");
        providers[count++] = atom_symbol(arena, "tcp");
#endif
        providers[count++] = atom_symbol(arena, "ws-server");
        providers[count++] = atom_symbol(arena, "tcp-direct");
    }
#endif
    return atom_expr(arena, providers, count);
}

#ifndef __EMSCRIPTEN__
static CettaIoRequest *io_parse_ipc(Atom *input, size_t value_byte_limit, char *error, size_t error_size) {
    bool cwp = atom_is_symbol(input->expr.elems[0], "cwp:request");
    int64_t timeout, code = 0;
    if (input->expr.len != (cwp ? 6u : 4u) ||
        !io_nonnegative_int_arg(input->expr.elems[cwp ? 5 : 3], &timeout)) goto invalid;
    const char *path = io_text_arg(input->expr.elems[1]);
    if (!path) goto invalid;
    CettaIoRequest *request = calloc(1, sizeof(*request));
    if (!request) return NULL;
    request->provider = cwp ? IO_CWP : IO_SPACE;
    request->value_byte_limit = value_byte_limit;
    unsigned char *bytes = NULL; size_t size = 0;
    if (cwp) {
        const char *name = io_text_arg(input->expr.elems[3]), *body = io_text_arg(input->expr.elems[4]);
        if (!name || !body || !io_nonnegative_int_arg(input->expr.elems[2], &code) ||
            code < 1 || code > 63 || strlen(name) > 64 || strlen(body) > 65536) goto failed;
        for (const unsigned char *p = (const unsigned char *)name; *p; ++p)
            if (*p < 33 || *p > 126) goto failed;
        size = 6 + strlen(name) + strlen(body); bytes = malloc(size);
        if (!bytes) goto failed;
        memcpy(bytes, "CWP1", 4); bytes[4] = (unsigned char)code; bytes[5] = (unsigned char)strlen(name);
        memcpy(bytes + 6, name, strlen(name)); memcpy(bytes + 6 + strlen(name), body, strlen(body));
    } else {
        Atom *value = input->expr.elems[2];
        if (!value || value->kind != ATOM_EXPR || value->expr.len < 3 ||
            !atom_is_symbol(value->expr.elems[0], "request")) goto failed;
        Atom *id = value->expr.elems[1];
        if (!id || id->kind != ATOM_GROUNDED || id->ground.gkind != GV_STRING) goto failed;
        request->space_request_id_size = id->ground.slen;
        request->space_request_id = malloc(id->ground.slen + 1);
        if (!request->space_request_id) goto failed;
        memcpy(request->space_request_id, id->ground.sval, id->ground.slen);
        request->space_request_id[id->ground.slen] = 0;
        if (cetta_atom_wire_encode_bounded(value, value_byte_limit, &bytes, &size) != ATOM_WIRE_OK) goto failed;
    }
    request->ipc = cetta_ipc_client_new(path, cwp ? CETTA_IPC_CWP : CETTA_IPC_CSP,
        bytes, size, (uint64_t)timeout, cwp ? 6 + 255 + 65536 : value_byte_limit);
    free(bytes);
    if (request->ipc) return request;
    io_request_free(NULL, request);
    goto invalid;
failed:
    free(bytes); io_request_free(NULL, request);
invalid:
    snprintf(error, error_size, "expected native cwp:request or space:request with valid framing and nonnegative deadline");
    return NULL;
}

static Atom *io_ipc_result(Arena *arena, CettaIoRequest *request) {
    const char *error = cetta_ipc_client_error(request->ipc);
    if (request->provider == IO_CWP) {
        if (error) return atom_expr2(arena, atom_symbol(arena, "cwp:unavailable"), atom_symbol(arena, error));
        size_t size; const unsigned char *bytes = cetta_ipc_client_reply(request->ipc, &size);
        return cetta_cwp_decode_reply(arena, bytes, size);
    }
    Atom *id = atom_string_n(arena, request->space_request_id, request->space_request_id_size);
    if (!error) {
        size_t size; const unsigned char *bytes = cetta_ipc_client_reply(request->ipc, &size);
        Atom *reply = NULL;
        if (cetta_atom_wire_decode_bounded(arena, bytes, size, request->value_byte_limit, &reply) == ATOM_WIRE_OK &&
            reply && reply->kind == ATOM_EXPR && reply->expr.len == 4 &&
            atom_is_symbol(reply->expr.elems[0], "reply") &&
            reply->expr.elems[1]->kind == ATOM_GROUNDED &&
            reply->expr.elems[1]->ground.gkind == GV_STRING && atom_string_equal(id, reply->expr.elems[1]) &&
            (atom_is_symbol(reply->expr.elems[2], "ok") || atom_is_symbol(reply->expr.elems[2], "error"))) return reply;
        error = "malformed-reply";
    }
    return atom_expr3(arena, atom_symbol(arena,
        cetta_ipc_client_sent(request->ipc) ? "space:uncertain" : "space:unavailable"),
        id, atom_symbol(arena, error));
}
#endif

/* (ws:connect URL CONNECT-TIMEOUT-MS MAX-MESSAGE-BYTES) opens a connection,
 * named by the ID of this request; (ws:receive CONNECTION), (ws:send
 * CONNECTION TEXT) and (ws:close CONNECTION CODE REASON) act on it.  ws:close
 * releases the connection when its completion is consumed, also after the
 * peer closed. */
/* The options of a raw TCP connection: each at most once, in any order:
 * (ca-file PATH), (proxy none), (error-detail structured), and
 * (transport posix|posix-direct). */
static bool io_tcp_connect_options(Atom *options, char **ca_file, bool *no_proxy,
                                   bool *structured_errors, bool *transport_posix,
                                   bool *transport_posix_direct) {
    bool seen_proxy = false, seen_error_detail = false, seen_transport = false;
    if (!options || options->kind != ATOM_EXPR) return false;
    for (size_t i = 0; i < options->expr.len; i++) {
        Atom *entry = options->expr.elems[i];
        if (!entry || entry->kind != ATOM_EXPR || entry->expr.len != 2u) {
            free(*ca_file); *ca_file = NULL;
            return false;
        }
        if (atom_is_symbol(entry->expr.elems[0], "ca-file")) {
            const char *path = io_text_arg(entry->expr.elems[1]);
            if (!path || !*path || *ca_file || !(*ca_file = io_strdup(path))) {
                free(*ca_file); *ca_file = NULL;
                return false;
            }
        } else if (atom_is_symbol(entry->expr.elems[0], "proxy")) {
            if (seen_proxy || !atom_is_symbol(entry->expr.elems[1], "none")) {
                free(*ca_file); *ca_file = NULL;
                return false;
            }
            seen_proxy = true;
            *no_proxy = true;
        } else if (atom_is_symbol(entry->expr.elems[0], "error-detail")) {
            if (seen_error_detail || !atom_is_symbol(entry->expr.elems[1], "structured")) {
                free(*ca_file); *ca_file = NULL;
                return false;
            }
            seen_error_detail = true;
            *structured_errors = true;
        } else if (atom_is_symbol(entry->expr.elems[0], "transport")) {
            if (seen_transport) {
                free(*ca_file); *ca_file = NULL;
                return false;
            }
            if (atom_is_symbol(entry->expr.elems[1], "posix")) {
                seen_transport = true;
                *transport_posix = true;
            } else if (atom_is_symbol(entry->expr.elems[1], "posix-direct")) {
                seen_transport = true;
                *transport_posix = true;
                *transport_posix_direct = true;
            } else {
                free(*ca_file); *ca_file = NULL;
                return false;
            }
        } else {
            free(*ca_file); *ca_file = NULL;
            return false;
        }
    }
    return true;
}

static bool io_tcp_connect_host_options(Atom *options, bool *structured_errors,
                                        bool *transport_posix_direct, CettaTcpFamily *family) {
    bool seen_proxy = false, seen_error = false, seen_transport = false, seen_family = false;
    if (!options || options->kind != ATOM_EXPR) return false;
    for (size_t i = 0; i < options->expr.len; ++i) {
        Atom *entry = options->expr.elems[i];
        if (!entry || entry->kind != ATOM_EXPR || entry->expr.len != 2u) return false;
        if (atom_is_symbol(entry->expr.elems[0], "proxy")) {
            if (seen_proxy || !atom_is_symbol(entry->expr.elems[1], "none")) return false;
            seen_proxy = true;
        } else if (atom_is_symbol(entry->expr.elems[0], "error-detail")) {
            if (seen_error || !atom_is_symbol(entry->expr.elems[1], "structured")) return false;
            seen_error = true;
            *structured_errors = true;
        } else if (atom_is_symbol(entry->expr.elems[0], "transport")) {
            if (seen_transport) return false;
            if (atom_is_symbol(entry->expr.elems[1], "posix")) {
                seen_transport = true;
                *transport_posix_direct = false;
            } else if (atom_is_symbol(entry->expr.elems[1], "posix-direct")) {
                seen_transport = true;
                *transport_posix_direct = true;
            } else {
                return false;
            }
        } else if (atom_is_symbol(entry->expr.elems[0], "family")) {
            if (seen_family) return false;
            if (atom_is_symbol(entry->expr.elems[1], "ipv4")) *family = CETTA_TCP_FAMILY_IPV4;
            else if (atom_is_symbol(entry->expr.elems[1], "ipv6")) *family = CETTA_TCP_FAMILY_IPV6;
            else if (atom_is_symbol(entry->expr.elems[1], "unspec")) *family = CETTA_TCP_FAMILY_UNSPEC;
            else return false;
            seen_family = true;
        } else {
            return false;
        }
    }
    return true;
}

/* Raw host argument for tcp:connect-host: symbol `none` (C NULL for
 * getaddrinfo without AI_PASSIVE), a NUL-free GV_STRING (including empty ""
 * and arbitrary raw bytes), or a NUL-free dense rank-1 U8 byte vector. */
static bool io_tcp_host_arg(Atom *arg, bool *is_none_out, char **host_out, bool *has_nul_out) {
    *is_none_out = false;
    *host_out = NULL;
    *has_nul_out = false;
    if (!arg) return false;
    arg = atom_prime_held_payload(arg);
    if (!arg) return false;
    if (atom_is_symbol(arg, "none")) {
        *is_none_out = true;
        return true;
    }
    if (arg->kind == ATOM_GROUNDED && arg->ground.gkind == GV_STRING) {
        size_t len = atom_string_len(arg);
        if (len > 0u && memchr(arg->ground.sval, '\0', len)) {
            *has_nul_out = true;
            return false;
        }
        char *copy = malloc(len + 1u);
        if (!copy) return false;
        if (len) memcpy(copy, arg->ground.sval, len);
        copy[len] = '\0';
        *host_out = copy;
        return true;
    }
    uint8_t *raw = NULL;
    size_t raw_len = 0u;
    if (io_bytes_arg(arg, &raw, &raw_len)) {
        if (raw_len > 0u && memchr(raw, '\0', raw_len)) {
            free(raw);
            *has_nul_out = true;
            return false;
        }
        char *copy = malloc(raw_len + 1u);
        if (!copy) {
            free(raw);
            return false;
        }
        if (raw_len) memcpy(copy, raw, raw_len);
        copy[raw_len] = '\0';
        free(raw);
        *host_out = copy;
        return true;
    }
    return false;
}

#ifndef __EMSCRIPTEN__
static bool io_direct_listen_options(Atom *options, bool *structured_errors,
                                     int *family, bool *reuse_addr) {
    bool seen_error = false, seen_family = false, seen_reuse = false;
    if (!options || options->kind != ATOM_EXPR) return false;
    for (size_t i = 0; i < options->expr.len; ++i) {
        Atom *entry = options->expr.elems[i];
        if (!entry || entry->kind != ATOM_EXPR || entry->expr.len != 2u) return false;
        if (atom_is_symbol(entry->expr.elems[0], "error-detail")) {
            if (seen_error || !atom_is_symbol(entry->expr.elems[1], "structured")) return false;
            seen_error = true;
            *structured_errors = true;
        } else if (atom_is_symbol(entry->expr.elems[0], "family")) {
            if (seen_family) return false;
            if (atom_is_symbol(entry->expr.elems[1], "ipv4")) *family = AF_INET;
            else if (atom_is_symbol(entry->expr.elems[1], "ipv6")) *family = AF_INET6;
            else if (atom_is_symbol(entry->expr.elems[1], "unspec")) *family = AF_UNSPEC;
            else return false;
            seen_family = true;
        } else if (atom_is_symbol(entry->expr.elems[0], "reuse-addr")) {
            if (seen_reuse) return false;
            Atom *v = entry->expr.elems[1];
            if ((v->kind == ATOM_GROUNDED && v->ground.gkind == GV_BOOL && v->ground.bval) ||
                atom_is_symbol(v, "True") || atom_is_symbol(v, "true")) {
                *reuse_addr = true;
            } else if ((v->kind == ATOM_GROUNDED && v->ground.gkind == GV_BOOL && !v->ground.bval) ||
                       atom_is_symbol(v, "False") || atom_is_symbol(v, "false")) {
                *reuse_addr = false;
            } else {
                return false;
            }
            seen_reuse = true;
        } else {
            return false;
        }
    }
    return true;
}
#endif

static bool io_valid_ws_header_name(const char *name) {
    if (!name || !name[0]) return false;
    size_t len = 0u;
    for (const unsigned char *p = (const unsigned char *)name; *p; ++p, ++len) {
        if (len >= 256u || *p <= 32u || *p >= 127u || strchr("()<>@,;:\\\"/[]?={}", *p))
            return false;
    }
    return true;
}

static bool io_valid_ws_header_value(const char *value) {
    if (!value) return false;
    for (const unsigned char *p = (const unsigned char *)value; *p; ++p) {
        if (*p == '\r' || *p == '\n' || *p == 0x7fu || (*p < 0x20u && *p != '\t'))
            return false;
    }
    return true;
}

static bool io_ws_managed_header(const char *name) {
    return !strcasecmp(name, "upgrade") ||
           !strcasecmp(name, "connection") ||
           !strcasecmp(name, "sec-websocket-key") ||
           !strcasecmp(name, "sec-websocket-version") ||
           !strcasecmp(name, "sec-websocket-accept") ||
           !strcasecmp(name, "content-length") ||
           !strcasecmp(name, "transfer-encoding");
}

static bool io_parse_ws_headers(Atom *atom, const char *url, CettaIoHeader **headers_out,
                                char *error, size_t error_size) {
    CettaIoHeader *head = NULL;
    CettaIoHeader *tail = NULL;
    size_t cred_count = 0u;
    if (!atom || atom->kind != ATOM_EXPR || atom->expr.len > 256u) {
        snprintf(error, error_size, "expected at most 256 http:header values");
        return false;
    }
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++) {
        Atom *item = atom_prime_held_payload(atom->expr.elems[i]);
        if (item && item->kind == ATOM_EXPR &&
            (item->expr.len == 2u || item->expr.len == 4u) &&
            atom_is_symbol(item->expr.elems[0], "http:credential")) {
            bool verify_authored = (item->expr.len == 4u);
            const char *alias = io_text_arg(item->expr.elems[1]);
            const char *authored_key = verify_authored ? io_text_arg(item->expr.elems[2]) : NULL;
            const char *authored_prefix = verify_authored ? io_text_arg(item->expr.elems[3]) : NULL;
            if (cred_count >= 16u) {
                io_header_list_free(head);
                snprintf(error, error_size, "expected at most 16 http:credential values");
                return false;
            }
            CettaIoHeader *copy = cetta_malloc(sizeof(*copy));
            memset(copy, 0, sizeof(*copy));
            if ((verify_authored && (!authored_key || !authored_prefix)) ||
                !io_credential_header(alias, authored_key, authored_prefix, url, false, copy) ||
                !io_valid_ws_header_name(copy->key) || !io_valid_ws_header_value(copy->value)) {
                io_header_list_free(copy);
                io_header_list_free(head);
                snprintf(error, error_size, "credential reference is unavailable or outside its host scope");
                return false;
            }
            if (io_ws_managed_header(copy->key)) {
                io_header_list_free(copy);
                io_header_list_free(head);
                snprintf(error, error_size,
                         "custom WebSocket headers may not override Upgrade, Connection, "
                         "Sec-WebSocket-Key, Sec-WebSocket-Version, Sec-WebSocket-Accept, "
                         "Content-Length or Transfer-Encoding");
                return false;
            }
            cred_count++;
            if (tail) tail->next = copy;
            else head = copy;
            tail = copy;
            continue;
        }
        const char *key;
        const char *value;
        if (!item || item->kind != ATOM_EXPR || item->expr.len != 3u ||
            !atom_is_symbol(item->expr.elems[0], "http:header") ||
            !(key = io_text_arg(item->expr.elems[1])) ||
            !(value = io_text_arg(item->expr.elems[2])) ||
            !io_valid_ws_header_name(key) || !io_valid_ws_header_value(value) ||
            strlen(key) + strlen(value) + 2u > 8192u) {
            io_header_list_free(head);
            snprintf(error, error_size,
                     "expected (http:header key value) entries without control characters");
            return false;
        }
        if (io_ws_managed_header(key)) {
            io_header_list_free(head);
            snprintf(error, error_size,
                     "custom WebSocket headers may not override Upgrade, Connection, "
                     "Sec-WebSocket-Key, Sec-WebSocket-Version, Sec-WebSocket-Accept, "
                     "Content-Length or Transfer-Encoding");
            return false;
        }
        CettaIoHeader *copy = cetta_malloc(sizeof(*copy));
        memset(copy, 0, sizeof(*copy));
        copy->key = io_strdup(key);
        copy->value = io_strdup(value);
        if (tail) tail->next = copy;
        else head = copy;
        tail = copy;
    }
    for (CettaIoHeader *a = head; a; a = a->next) {
        for (CettaIoHeader *b = a->next; b; b = b->next) {
            if ((a->credential_secret || b->credential_secret) &&
                strcasecmp(a->key, b->key) == 0) {
                io_header_list_free(head);
                snprintf(error, error_size, "credential headers must not be overridden or duplicated");
                return false;
            }
        }
    }
    *headers_out = head;
    return true;
}

/* The options of a WebSocket connection: each at most once, in any order:
 * (ca-file PATH), (headers ((http:header NAME VALUE) | (http:credential ...) ...)),
 * (ping-interval MS), (ping-timeout MS), (close-timeout MS|none),
 * and (binary accept|reject). */
static bool io_ws_connect_options(Atom *options, const char *url, char **ca_file,
                                  CettaIoHeader **headers_out, CettaWsOptions *ws_opts,
                                  char *error, size_t error_size) {
    bool seen_headers = false, seen_ping_interval = false, seen_ping_timeout = false;
    bool seen_close_timeout = false, seen_binary = false;
    memset(ws_opts, 0, sizeof(*ws_opts));
    if (!options || options->kind != ATOM_EXPR) return false;
    for (size_t i = 0; i < options->expr.len; i++) {
        Atom *entry = options->expr.elems[i];
        if (!entry || entry->kind != ATOM_EXPR || entry->expr.len != 2u) {
            goto fail;
        }
        if (atom_is_symbol(entry->expr.elems[0], "ca-file")) {
            const char *path = io_text_arg(entry->expr.elems[1]);
            if (!path || !*path || *ca_file || !(*ca_file = io_strdup(path))) goto fail;
        } else if (atom_is_symbol(entry->expr.elems[0], "headers")) {
            if (seen_headers || !io_parse_ws_headers(entry->expr.elems[1], url, headers_out, error, error_size))
                goto fail;
            seen_headers = true;
        } else if (atom_is_symbol(entry->expr.elems[0], "ping-interval")) {
            int64_t ms = 0;
            if (seen_ping_interval || !io_nonnegative_int_arg(entry->expr.elems[1], &ms) ||
                ms > (int64_t)UINT32_MAX) {
                snprintf(error, error_size, "expected (ping-interval nonnegative-ms)");
                goto fail;
            }
            seen_ping_interval = true;
            ws_opts->ping_interval_ms = (uint32_t)ms;
        } else if (atom_is_symbol(entry->expr.elems[0], "ping-timeout")) {
            int64_t ms = 0;
            if (seen_ping_timeout || !io_nonnegative_int_arg(entry->expr.elems[1], &ms) ||
                ms > (int64_t)UINT32_MAX) {
                snprintf(error, error_size, "expected (ping-timeout nonnegative-ms)");
                goto fail;
            }
            seen_ping_timeout = true;
            ws_opts->ping_timeout_ms = (uint32_t)ms;
        } else if (atom_is_symbol(entry->expr.elems[0], "close-timeout")) {
            int64_t ms = 0;
            if (seen_close_timeout) {
                snprintf(error, error_size, "expected (close-timeout nonnegative-ms|none) at most once");
                goto fail;
            }
            if (atom_is_symbol(entry->expr.elems[1], "none")) {
                ws_opts->has_close_timeout = true;
                ws_opts->close_timeout_unbounded = true;
            } else if (io_nonnegative_int_arg(entry->expr.elems[1], &ms) && ms <= (int64_t)UINT32_MAX) {
                ws_opts->has_close_timeout = true;
                ws_opts->close_timeout_ms = (uint32_t)ms;
            } else {
                snprintf(error, error_size, "expected (close-timeout nonnegative-ms|none)");
                goto fail;
            }
            seen_close_timeout = true;
        } else if (atom_is_symbol(entry->expr.elems[0], "binary")) {
            if (seen_binary) {
                snprintf(error, error_size, "expected (binary accept|reject) at most once");
                goto fail;
            }
            if (atom_is_symbol(entry->expr.elems[1], "accept")) {
                ws_opts->accept_binary = true;
            } else if (atom_is_symbol(entry->expr.elems[1], "reject")) {
                ws_opts->accept_binary = false;
            } else {
                snprintf(error, error_size, "expected (binary accept|reject)");
                goto fail;
            }
            seen_binary = true;
        } else {
            goto fail;
        }
    }
    return true;
fail:
    free(*ca_file); *ca_file = NULL;
    io_header_list_free(*headers_out); *headers_out = NULL;
    memset(ws_opts, 0, sizeof(*ws_opts));
    return false;
}

static CettaIoRequest *io_parse_ws(CettaIoRuntime *runtime, Atom *input, char *error, size_t error_size) {
    Atom **x = input->expr.elems;
    size_t n = input->expr.len;
    int64_t first = 0, second = 0;
    CettaIoWs *entry = NULL;
    bool listen = atom_is_symbol(x[0], "ws:listen"), accept = atom_is_symbol(x[0], "ws:accept");
    if (listen || accept || atom_is_symbol(x[0], "ws:stop")) {
        int64_t port = 0, connections = 0, idle = 0;
        const char *host = listen && n == 6 ? io_text_arg(x[1]) : NULL;
        CettaIoWsListener *listener = NULL;
        if (listen ? !host || !*host || !io_nonnegative_int_arg(x[2], &port) || port > 65535 ||
                     !io_nonnegative_int_arg(x[3], &second) || !second ||
                     !io_nonnegative_int_arg(x[4], &connections) || !connections || connections > UINT_MAX ||
                     !io_nonnegative_int_arg(x[5], &idle) || idle > (int64_t)UINT32_MAX
                   : n != 2 || !io_nonnegative_int_arg(x[1], &first) ||
                     !(listener = io_ws_listener_find(runtime, (uint64_t)first))) {
            snprintf(error, error_size, listen
                ? "expected (ws:listen host port max-message-bytes max-connections idle-ms)"
                : "expected (ws:accept listener) or (ws:stop listener), naming a listener this runtime "
                  "opened and has not stopped");
            return NULL;
        }
        CettaIoRequest *request = calloc(1, sizeof(*request));
        if (!request) {
            snprintf(error, error_size, "WebSocket request allocation failed");
            return NULL;
        }
        request->provider = IO_WS;
        request->ws_operation = listen ? WS_LISTEN : accept ? WS_ACCEPT : WS_STOP;
        if (listen) {
            request->url = io_strdup(host);
            request->ws_port = (unsigned)port;
            request->max_bytes = (size_t)second;
            request->ws_max_connections = (unsigned)connections;
            request->timeout_ms = idle;
        } else request->ws_id = listener->id;
        return request;
    }
    char *ca_file = NULL;
    CettaIoHeader *headers = NULL;
    CettaWsOptions ws_opts = {0};
    if (atom_is_symbol(x[0], "ws:connect")) {
        const char *url = n == 4 || n == 5 ? io_text_arg(x[1]) : NULL;
        if (!url || !io_nonnegative_int_arg(x[2], &first) || first > (int64_t)UINT32_MAX ||
            !io_nonnegative_int_arg(x[3], &second) || !second) {
            snprintf(error, error_size, "expected (ws:connect url connect-timeout-ms max-message-bytes), "
                     "optionally followed by ((ca-file path) (headers ((http:header key value) | (http:credential ...) ...)) "
                     "(ping-interval ms) (ping-timeout ms) (close-timeout ms|none) (binary accept|reject))");
            return NULL;
        }
        if (strncmp(url, "ws://", 5) && strncmp(url, "wss://", 6)) {
            snprintf(error, error_size, "a WebSocket URL begins with ws:// or wss://");
            return NULL;
        }
        if (n == 5 && !io_ws_connect_options(x[4], url, &ca_file, &headers, &ws_opts, error, error_size)) {
            free(ca_file);
            io_header_list_free(headers);
            if (!error[0]) {
                snprintf(error, error_size, "expected (ws:connect url connect-timeout-ms max-message-bytes), "
                         "optionally followed by ((ca-file path) (headers ((http:header key value) | (http:credential ...) ...)) "
                         "(ping-interval ms) (ping-timeout ms) (close-timeout ms|none) (binary accept|reject))");
            }
            return NULL;
        }
    } else if (n < 2 || !io_nonnegative_int_arg(x[1], &first) ||
               !(entry = io_ws_find(runtime, (uint64_t)first)) || entry->tcp) {
        snprintf(error, error_size, "expected a WebSocket connection this runtime opened and has not released");
        return NULL;
    }
    const char *text = NULL, *reason = NULL;
    size_t text_len = 0u;
    size_t bin_len = 0u;
    size_t ping_len = 0u;
    if (atom_is_symbol(x[0], "ws:receive") && n != 2) {
        snprintf(error, error_size, "expected (ws:receive connection)");
        return NULL;
    }
    if (atom_is_symbol(x[0], "ws:send")) {
        if (n != 3 || !io_raw_bytes_arg(x[2], &text, &text_len)) {
            snprintf(error, error_size, "expected (ws:send connection text)");
            return NULL;
        }
    }
    if (atom_is_symbol(x[0], "ws:send-binary")) {
        if (n != 3 || !io_raw_bytes_arg(x[2], &text, &bin_len)) {
            snprintf(error, error_size, "expected (ws:send-binary connection bytes)");
            return NULL;
        }
    }
    if (atom_is_symbol(x[0], "ws:ping")) {
        if (n == 2) {
            text = "";
            ping_len = 0u;
        } else if (n == 3 && io_raw_bytes_arg(x[2], &text, &ping_len)) {
            if (ping_len > 125u) {
                snprintf(error, error_size, "expected (ws:ping connection [payload]): payload at most 125 bytes");
                return NULL;
            }
        } else {
            snprintf(error, error_size, "expected (ws:ping connection [payload]): payload at most 125 bytes");
            return NULL;
        }
    }
    if (atom_is_symbol(x[0], "ws:close") &&
        (n != 4 || !io_nonnegative_int_arg(x[2], &second) || !(reason = io_text_arg(x[3])) ||
         strlen(reason) > 123u ||
         !((second >= 1000 && second <= 1003) || (second >= 1007 && second <= 1014) ||
           (second >= 3000 && second <= 4999)))) {
        snprintf(error, error_size, "expected (ws:close connection code reason): code 1000-1003, 1007-1014 or 3000-4999, "
                 "reason at most 123 bytes");
        return NULL;
    }
    CettaIoRequest *request = calloc(1, sizeof(*request));
    if (!request) {
        free(ca_file);
        io_header_list_free(headers);
        snprintf(error, error_size, "WebSocket request allocation failed");
        return NULL;
    }
    request->provider = IO_WS;
    if (atom_is_symbol(x[0], "ws:connect")) {
        request->ws_operation = WS_CONNECT;
        request->url = io_strdup(io_text_arg(x[1]));
        request->ca_file = ca_file;
        request->headers = headers;
        request->ws_options = ws_opts;
        request->timeout_ms = first;
        request->max_bytes = (size_t)second;
        return request;
    }
    request->ws_id = entry->id;
    if (atom_is_symbol(x[0], "ws:receive")) {
        request->ws_operation = WS_RECEIVE;
    } else if (atom_is_symbol(x[0], "ws:send")) {
        request->ws_operation = WS_SEND;
        request->ws_position = cetta_ws_send(entry->connection, text, text_len);
    } else if (atom_is_symbol(x[0], "ws:send-binary")) {
        request->ws_operation = WS_SEND;
        request->ws_position = cetta_ws_send_binary(entry->connection, text, bin_len);
    } else if (atom_is_symbol(x[0], "ws:ping")) {
        request->ws_operation = WS_PING;
        request->ws_position = cetta_ws_ping(entry->connection, text, ping_len);
    } else {
        request->ws_operation = WS_CLOSE;
        cetta_ws_close(entry->connection, (int)second, reason);
    }
    return request;
}

/* (tcp:connect URL CONNECT-TIMEOUT-MS MAX-BYTES lines|pieces|frames-be32|bytes)
 * opens a raw TCP connection, tcp://host:port, a TLS one, tls://host:port, or a
 * local unix:///absolute/path one, named by the ID of this request;
 * (tcp:receive CONNECTION [MAX-BYTES]), (tcp:send CONNECTION TEXT|BYTES),
 * (tcp:shutdown CONNECTION rd|wr|rdwr) and (tcp:close CONNECTION) act on it,
 * as on a WebSocket connection. */
static CettaIoRequest *io_parse_tcp(CettaIoRuntime *runtime, Atom *input, char *error, size_t error_size) {
    Atom **x = input->expr.elems;
    size_t n = input->expr.len;
    int64_t first = 0, second = 0;
    CettaIoWs *entry = NULL;
    const char *text = NULL;
    uint8_t *bytes = NULL;
    size_t bytes_len = 0u;
    bool connect = atom_is_symbol(x[0], "tcp:connect");
    bool connect_host = atom_is_symbol(x[0], "tcp:connect-host");
    bool listen_op = atom_is_symbol(x[0], "tcp:listen");
    bool accept_op = atom_is_symbol(x[0], "tcp:accept");
    bool stop_op = atom_is_symbol(x[0], "tcp:stop");
    bool watch_op = atom_is_symbol(x[0], "tcp:watch");
    bool receive_op = atom_is_symbol(x[0], "tcp:receive");
    bool send_op = atom_is_symbol(x[0], "tcp:send");
    bool receive_into_op = atom_is_symbol(x[0], "tcp:receive-into");
    bool send_from_op = atom_is_symbol(x[0], "tcp:send-from");
    bool shutdown_op = atom_is_symbol(x[0], "tcp:shutdown");
    bool close_op = atom_is_symbol(x[0], "tcp:close");
    CettaTcpFraming framing = CETTA_TCP_PIECES;
    CettaTcpShutdownHow shutdown_how = CETTA_TCP_SHUT_RDWR;
    size_t receive_limit = 0u;
    uint32_t send_timeout_ms = 0u;
    bool no_proxy = false;
    bool structured_errors = false;
    bool transport_posix = false;
    bool transport_posix_direct = false;
    char *ca_file = NULL;
#ifndef __EMSCRIPTEN__
    if (listen_op) {
        const char *host = (n == 4 || n == 5) ? io_text_arg(x[1]) : NULL;
        int64_t port = 0, backlog = 0;
        bool l_struct = false, l_reuse = true;
        int l_family = AF_UNSPEC;
        if (!host || !io_nonnegative_int_arg(x[2], &port) || port > 65535 ||
            !io_nonnegative_int_arg(x[3], &backlog) || backlog > INT_MAX ||
            (n == 5 && !io_direct_listen_options(x[4], &l_struct, &l_family, &l_reuse))) {
            snprintf(error, error_size,
                     "expected (tcp:listen host port backlog), optionally followed by "
                     "((error-detail structured) (family ipv4|ipv6|unspec) (reuse-addr true|false))");
            return NULL;
        }
        CettaIoRequest *req = calloc(1, sizeof(*req));
        if (!req) { snprintf(error, error_size, "TCP request allocation failed"); return NULL; }
        req->provider = IO_TCP_DIRECT;
        req->direct_op = DIRECT_LISTEN;
        req->direct_accepted_fd = -1;
        req->url = io_strdup(host);
        req->ws_port = (unsigned)port;
        req->direct_backlog = (int)backlog;
        req->ws_structured_errors = l_struct;
        req->direct_family = l_family;
        req->direct_reuse_addr = l_reuse;
        return req;
    }
    if (accept_op || stop_op) {
        bool nowait = accept_op && n == 3 && atom_is_symbol(x[2], "nowait");
        CettaIoDirectSocket *l = NULL;
        if ((accept_op ? (n != 2 && !nowait) : (n != 2)) ||
            !io_nonnegative_int_arg(x[1], &first) ||
            !(l = io_direct_find(runtime, (uint64_t)first)) || !l->is_listener) {
            snprintf(error, error_size, accept_op
                ? "expected (tcp:accept listener [nowait]), naming a raw TCP listener this runtime opened"
                : "expected (tcp:stop listener), naming a raw TCP listener this runtime opened");
            return NULL;
        }
        CettaIoRequest *req = calloc(1, sizeof(*req));
        if (!req) { snprintf(error, error_size, "TCP request allocation failed"); return NULL; }
        req->provider = IO_TCP_DIRECT;
        req->direct_op = accept_op ? DIRECT_ACCEPT : DIRECT_STOP;
        req->direct_id = l->id;
        req->direct_nowait = nowait;
        req->ws_structured_errors = l->structured_errors;
        req->direct_accepted_fd = -1;
        return req;
    }
    if (watch_op) {
        if (n != 2 || !x[1] || x[1]->kind != ATOM_EXPR || x[1]->expr.len > 4096u) {
            snprintf(error, error_size, "expected (tcp:watch ((handle mask) ...)) with at most 4096 entries");
            return NULL;
        }
        size_t wcount = (size_t)x[1]->expr.len;
        CettaIoWatchItem *items = wcount ? calloc(wcount, sizeof(*items)) : NULL;
        if (wcount && !items) { snprintf(error, error_size, "TCP watch allocation failed"); return NULL; }
        const short allowed = (short)(POLLIN | POLLPRI | POLLOUT | POLLRDHUP);
        for (size_t i = 0; i < wcount; ++i) {
            Atom *pair = x[1]->expr.elems[i];
            int64_t hid = 0, mask = 0;
            if (!pair || pair->kind != ATOM_EXPR || pair->expr.len != 2u ||
                !io_nonnegative_int_arg(pair->expr.elems[0], &hid) ||
                !io_nonnegative_int_arg(pair->expr.elems[1], &mask) || mask > 0xffff) {
                free(items);
                snprintf(error, error_size, "expected (tcp:watch ((handle mask) ...)) with nonnegative handle and poll mask");
                return NULL;
            }
            items[i].handle_id = (uint64_t)hid;
            items[i].events = (short)(mask & (int64_t)allowed);
            items[i].revents = 0;
        }
        CettaIoRequest *req = calloc(1, sizeof(*req));
        if (!req) { free(items); snprintf(error, error_size, "TCP request allocation failed"); return NULL; }
        req->provider = IO_TCP_DIRECT;
        req->direct_op = DIRECT_WATCH;
        req->direct_accepted_fd = -1;
        req->direct_watch = items;
        req->direct_watch_count = wcount;
        return req;
    }
    if (receive_into_op || send_from_op) {
        size_t off = 0u, slen = 0u;
        if (n != 6 || !io_nonnegative_int_arg(x[1], &first) ||
            !io_size_arg(x[3], &off) || !io_size_arg(x[4], &slen) ||
            !atom_is_symbol(x[5], "nowait")) {
            snprintf(error, error_size, receive_into_op
                ? "expected (tcp:receive-into connection buffer offset length nowait)"
                : "expected (tcp:send-from connection buffer offset length nowait)");
            return NULL;
        }
        CettaIoDirectSocket *ds = io_direct_find(runtime, (uint64_t)first);
        if (!ds) {
            snprintf(error, error_size, "unknown or closed direct TCP connection");
            return NULL;
        }
        if (ds->is_listener) {
            snprintf(error, error_size, "expected a TCP stream handle, not a listener");
            return NULL;
        }
        CettaNativeHandleUse buf_use = {0};
        uint8_t *ptr = NULL;
        int berr = 0;
        if (!cetta_host_buffer_acquire_fixed_slice(runtime->library_ctx, x[2], off, slen,
                                                   &buf_use, &ptr, &berr)) {
            if (berr == ERANGE)
                snprintf(error, error_size, "buffer slice offset/length out of bounds");
            else if (berr == EBADF)
                snprintf(error, error_size, "expected an owned fixed byte buffer handle");
            else
                snprintf(error, error_size, "expected a fixed byte buffer created by buffer:new-zeros");
            return NULL;
        }
        CettaIoRequest *req = calloc(1, sizeof(*req));
        if (!req) {
            cetta_host_buffer_release_slice(&buf_use);
            snprintf(error, error_size, "TCP request allocation failed");
            return NULL;
        }
        req->provider = IO_TCP_DIRECT;
        req->direct_op = receive_into_op ? DIRECT_RECEIVE_INTO : DIRECT_SEND_FROM;
        req->direct_id = ds->id;
        req->direct_nowait = true;
        req->ws_structured_errors = ds->structured_errors;
        req->direct_accepted_fd = -1;
        /* Perform the non-blocking kernel syscall synchronously and release the
         * exclusive buffer borrow before returning, so no NativeHandleUse ever
         * outlives io:submit or couples with context teardown order. */
        if (receive_into_op) {
            if (slen == 0u) {
                req->direct_offset = 0u;
            } else {
                ssize_t got;
                do {
                    got = recv(ds->fd, ptr, slen, MSG_DONTWAIT);
                } while (got < 0 && errno == EINTR);
                if (got > 0) {
                    req->direct_offset = (size_t)got;
                } else if (got == 0) {
                    ds->read_eof = true;
                    req->direct_eof = true;
                } else {
                    int err = errno;
                    if (err == EAGAIN || err == EWOULDBLOCK) {
                        req->direct_would_block = true;
                    } else {
                        char ebuf[128];
                        req->direct_errno = err;
                        snprintf(req->direct_err_detail, sizeof(req->direct_err_detail), "%s",
                                 io_direct_errno_text(err, ebuf, sizeof(ebuf)));
                    }
                }
            }
        } else {
            ssize_t sent;
            const void *src = slen ? (const void *)ptr : (const void *)"";
            do {
                sent = send(ds->fd, src, slen, MSG_DONTWAIT | MSG_NOSIGNAL);
            } while (sent < 0 && errno == EINTR);
            if (sent >= 0) {
                req->direct_offset = (size_t)sent;
            } else {
                int err = errno;
                if (err == EAGAIN || err == EWOULDBLOCK) {
                    req->direct_would_block = true;
                } else {
                    char ebuf[128];
                    req->direct_errno = err;
                    snprintf(req->direct_err_detail, sizeof(req->direct_err_detail), "%s",
                             io_direct_errno_text(err, ebuf, sizeof(ebuf)));
                }
            }
        }
        cetta_host_buffer_release_slice(&buf_use);
        return req;
    }
    if (!connect && n >= 2 && io_nonnegative_int_arg(x[1], &first)) {
        CettaIoDirectSocket *ds = io_direct_find(runtime, (uint64_t)first);
        if (ds) {
            if (ds->is_listener) {
                snprintf(error, error_size, "expected a TCP stream handle, not a listener");
                return NULL;
            }
            if (receive_op) {
                bool nowait = (n == 4 && atom_is_symbol(x[3], "nowait"));
                if ((n != 3 && !nowait) || !io_nonnegative_int_arg(x[2], &second) || second <= 0) {
                    snprintf(error, error_size, "expected (tcp:receive connection max-bytes [nowait])");
                    return NULL;
                }
                CettaIoRequest *req = calloc(1, sizeof(*req));
                if (!req) { snprintf(error, error_size, "TCP request allocation failed"); return NULL; }
                req->provider = IO_TCP_DIRECT;
                req->direct_op = DIRECT_RECEIVE;
                req->direct_id = ds->id;
                req->direct_nowait = nowait;
                req->max_bytes = (size_t)second;
                req->ws_structured_errors = ds->structured_errors;
                req->direct_accepted_fd = -1;
                return req;
            }
            if (send_op) {
                bool nowait = (n == 4 && atom_is_symbol(x[3], "nowait"));
                uint32_t tms = 0u;
                if ((n != 3 && n != 4) || !io_bytes_arg(x[2], &bytes, &bytes_len)) {
                    snprintf(error, error_size, "expected (tcp:send connection bytes [nowait|timeout-ms])");
                    return NULL;
                }
                if (n == 4 && !nowait) {
                    if (!io_nonnegative_int_arg(x[3], &second) || second <= 0 || second > (int64_t)UINT32_MAX) {
                        free(bytes);
                        snprintf(error, error_size, "expected (tcp:send connection bytes [nowait|timeout-ms])");
                        return NULL;
                    }
                    tms = (uint32_t)second;
                }
                CettaIoRequest *req = calloc(1, sizeof(*req));
                if (!req) { free(bytes); snprintf(error, error_size, "TCP request allocation failed"); return NULL; }
                req->provider = IO_TCP_DIRECT;
                req->direct_op = DIRECT_SEND;
                req->direct_id = ds->id;
                req->direct_nowait = nowait;
                req->direct_buf = bytes;
                req->direct_len = bytes_len;
                req->direct_offset = 0u;
                req->direct_deadline_ms = tms ? (io_now_ms() + (uint64_t)tms) : 0u;
                req->ws_structured_errors = ds->structured_errors;
                req->direct_accepted_fd = -1;
                return req;
            }
            if (shutdown_op) {
                if (n != 3) {
                    snprintf(error, error_size, "expected (tcp:shutdown connection rd|wr|rdwr)");
                    return NULL;
                }
                if (atom_is_symbol(x[2], "rd")) shutdown_how = CETTA_TCP_SHUT_RD;
                else if (atom_is_symbol(x[2], "wr")) shutdown_how = CETTA_TCP_SHUT_WR;
                else if (atom_is_symbol(x[2], "rdwr")) shutdown_how = CETTA_TCP_SHUT_RDWR;
                else {
                    snprintf(error, error_size, "expected (tcp:shutdown connection rd|wr|rdwr)");
                    return NULL;
                }
                CettaIoRequest *req = calloc(1, sizeof(*req));
                if (!req) { snprintf(error, error_size, "TCP request allocation failed"); return NULL; }
                req->provider = IO_TCP_DIRECT;
                req->direct_op = DIRECT_SHUTDOWN;
                req->direct_id = ds->id;
                req->ws_shutdown_how = shutdown_how;
                req->ws_structured_errors = ds->structured_errors;
                req->direct_accepted_fd = -1;
                return req;
            }
            if (close_op) {
                if (n != 2) {
                    snprintf(error, error_size, "expected (tcp:close connection)");
                    return NULL;
                }
                CettaIoRequest *req = calloc(1, sizeof(*req));
                if (!req) { snprintf(error, error_size, "TCP request allocation failed"); return NULL; }
                req->provider = IO_TCP_DIRECT;
                req->direct_op = DIRECT_CLOSE;
                req->direct_id = ds->id;
                req->ws_structured_errors = ds->structured_errors;
                req->direct_accepted_fd = -1;
                return req;
            }
            snprintf(error, error_size, "unsupported TCP operation");
            return NULL;
        }
    }
#else
    if (connect_host || listen_op || accept_op || stop_op || watch_op || receive_into_op || send_from_op) {
        snprintf(error, error_size, "direct raw TCP operations require a native host");
        return NULL;
    }
#endif
    if (connect_host) {
        bool host_is_none = false, host_has_nul = false;
        char *host_copy = NULL;
        int64_t port = 0;
        CettaTcpFamily host_family = CETTA_TCP_FAMILY_UNSPEC;
        bool valid_framing = (n == 6 || n == 7) &&
            (atom_is_symbol(x[5], "lines") || atom_is_symbol(x[5], "pieces") ||
             atom_is_symbol(x[5], "frames-be32") || atom_is_symbol(x[5], "bytes"));
        if ((n != 6 && n != 7) || !io_tcp_host_arg(x[1], &host_is_none, &host_copy, &host_has_nul)) {
            free(host_copy);
            if (host_has_nul)
                snprintf(error, error_size, "tcp:connect-host host must not contain NUL bytes");
            else
                snprintf(error, error_size,
                         "expected (tcp:connect-host none|host-string|host-bytes port connect-timeout-ms max-bytes lines|pieces|frames-be32|bytes), "
                         "optionally followed by ((error-detail structured) (proxy none) (transport posix|posix-direct) (family ipv4|ipv6|unspec))");
            return NULL;
        }
        if (!io_nonnegative_int_arg(x[2], &port) || port > 65535 ||
            !io_nonnegative_int_arg(x[3], &first) || first > (int64_t)UINT32_MAX ||
            !io_nonnegative_int_arg(x[4], &second) || !second || !valid_framing ||
            (n == 7 && !io_tcp_connect_host_options(x[6], &structured_errors,
                                                    &transport_posix_direct, &host_family))) {
            free(host_copy);
            snprintf(error, error_size,
                     "expected (tcp:connect-host none|host-string|host-bytes port connect-timeout-ms max-bytes lines|pieces|frames-be32|bytes), "
                     "optionally followed by ((error-detail structured) (proxy none) (transport posix|posix-direct) (family ipv4|ipv6|unspec))");
            return NULL;
        }
        if (transport_posix_direct && !atom_is_symbol(x[5], "bytes")) {
            free(host_copy);
            snprintf(error, error_size, "transport posix-direct requires bytes framing");
            return NULL;
        }
        framing = atom_is_symbol(x[5], "lines") ? CETTA_TCP_LINES
                : atom_is_symbol(x[5], "frames-be32") ? CETTA_TCP_FRAMES_BE32
                : atom_is_symbol(x[5], "bytes") ? CETTA_TCP_BYTES : CETTA_TCP_PIECES;
        CettaIoRequest *req = calloc(1, sizeof(*req));
        if (!req) {
            free(host_copy);
            snprintf(error, error_size, "TCP request allocation failed");
            return NULL;
        }
        req->provider = IO_WS;
        req->ws_tcp = true;
        req->direct_accepted_fd = -1;
        req->ws_operation = WS_CONNECT;
        req->ws_connect_host_port = true;
        req->ws_host_is_none = host_is_none;
        req->url = host_copy;
        req->ws_port = (unsigned)port;
        req->ws_tcp_family = host_family;
        req->ws_no_proxy = true;
        req->ws_structured_errors = structured_errors;
        req->ws_transport_posix = true;
        req->ws_transport_posix_direct = transport_posix_direct;
        req->timeout_ms = first;
        req->max_bytes = (size_t)second;
        req->ws_tcp_framing = framing;
        return req;
    }
    if (connect) {
        const char *url = n == 5 || n == 6 ? io_text_arg(x[1]) : NULL;
        bool valid_framing = n >= 5 && (atom_is_symbol(x[4], "lines") || atom_is_symbol(x[4], "pieces") ||
                                        atom_is_symbol(x[4], "frames-be32") || atom_is_symbol(x[4], "bytes"));
        if (!url || !io_nonnegative_int_arg(x[2], &first) || first > (int64_t)UINT32_MAX ||
            !io_nonnegative_int_arg(x[3], &second) || !second || !valid_framing ||
            (n == 6 && !io_tcp_connect_options(x[5], &ca_file, &no_proxy, &structured_errors,
                                               &transport_posix, &transport_posix_direct))) {
            snprintf(error, error_size, "expected (tcp:connect url connect-timeout-ms max-bytes lines|pieces|frames-be32|bytes), "
                     "optionally followed by ((ca-file path) (proxy none) (error-detail structured) (transport posix))");
            return NULL;
        }
        if (strncmp(url, "tcp://", 6) && strncmp(url, "tls://", 6) && strncmp(url, "unix://", 7)) {
            free(ca_file);
            snprintf(error, error_size, "a raw connection URL begins with tcp://, tls:// or unix://");
            return NULL;
        }
        if (transport_posix) {
            if (strncmp(url, "tcp://", 6)) {
                free(ca_file);
                snprintf(error, error_size, "transport posix supports tcp:// URLs only");
                return NULL;
            }
            if (ca_file) {
                free(ca_file);
                snprintf(error, error_size, "transport posix does not accept ca-file");
                return NULL;
            }
            if (!cetta_tcp_valid_posix_url(url)) {
                snprintf(error, error_size, "expected tcp://host:port for transport posix");
                return NULL;
            }
            if (transport_posix_direct && !atom_is_symbol(x[4], "bytes")) {
                snprintf(error, error_size, "transport posix-direct requires bytes framing");
                return NULL;
            }
        }
        framing = atom_is_symbol(x[4], "lines") ? CETTA_TCP_LINES
                : atom_is_symbol(x[4], "frames-be32") ? CETTA_TCP_FRAMES_BE32
                : atom_is_symbol(x[4], "bytes") ? CETTA_TCP_BYTES : CETTA_TCP_PIECES;
    } else if (n < 2 || !io_nonnegative_int_arg(x[1], &first) ||
               !(entry = io_ws_find(runtime, (uint64_t)first)) || !entry->tcp) {
        snprintf(error, error_size, "expected a TCP connection this runtime opened and has not released");
        return NULL;
    } else if (receive_op) {
        if (entry->tcp_framing == CETTA_TCP_BYTES) {
            if (n == 3) {
                if (!io_nonnegative_int_arg(x[2], &second) || second <= 0) {
                    snprintf(error, error_size, "expected (tcp:receive connection [max-bytes])");
                    return NULL;
                }
                receive_limit = (size_t)second;
            } else if (n != 2) {
                snprintf(error, error_size, "expected (tcp:receive connection [max-bytes])");
                return NULL;
            }
        } else if (n != 2) {
            snprintf(error, error_size, "expected (tcp:receive connection)");
            return NULL;
        }
    } else if (shutdown_op) {
        if (n != 3) {
            snprintf(error, error_size, "expected (tcp:shutdown connection rd|wr|rdwr)");
            return NULL;
        }
        if (atom_is_symbol(x[2], "rd")) shutdown_how = CETTA_TCP_SHUT_RD;
        else if (atom_is_symbol(x[2], "wr")) shutdown_how = CETTA_TCP_SHUT_WR;
        else if (atom_is_symbol(x[2], "rdwr")) shutdown_how = CETTA_TCP_SHUT_RDWR;
        else {
            snprintf(error, error_size, "expected (tcp:shutdown connection rd|wr|rdwr)");
            return NULL;
        }
    } else if (close_op) {
        if (n != 2) {
            snprintf(error, error_size, "expected (tcp:close connection)");
            return NULL;
        }
    } else if (send_op) {
        if (entry->tcp_framing == CETTA_TCP_BYTES) {
            if ((n != 3 && n != 4) || !io_bytes_arg(x[2], &bytes, &bytes_len)) {
                snprintf(error, error_size, "expected (tcp:send connection bytes [timeout-ms])");
                return NULL;
            }
            if (n == 4) {
                if (!io_nonnegative_int_arg(x[3], &second) || second <= 0 || second > (int64_t)UINT32_MAX) {
                    free(bytes);
                    snprintf(error, error_size, "expected (tcp:send connection bytes [timeout-ms])");
                    return NULL;
                }
                send_timeout_ms = (uint32_t)second;
            }
        } else if (entry->tcp_framing == CETTA_TCP_FRAMES_BE32) {
            if (n != 3 || !io_bytes_arg(x[2], &bytes, &bytes_len)) {
                snprintf(error, error_size, "expected (tcp:send connection bytes)");
                return NULL;
            }
            if (bytes_len > UINT32_MAX) {
                free(bytes);
                snprintf(error, error_size, "frame exceeds 32-bit length limit");
                return NULL;
            }
        } else if (n != 3 || !(text = io_text_arg(x[2]))) {
            snprintf(error, error_size, "expected (tcp:send connection text)");
            return NULL;
        }
    } else {
        snprintf(error, error_size, "unsupported TCP operation");
        return NULL;
    }
    CettaIoRequest *request = calloc(1, sizeof(*request));
    if (!request) {
        free(ca_file);
        free(bytes);
        snprintf(error, error_size, "TCP request allocation failed");
        return NULL;
    }
    request->provider = IO_WS;
    request->ws_tcp = true;
    request->direct_accepted_fd = -1;
    if (connect) {
        request->ws_operation = WS_CONNECT;
        request->url = io_strdup(io_text_arg(x[1]));
        request->ca_file = ca_file;
        request->ws_no_proxy = no_proxy;
        request->ws_structured_errors = structured_errors;
        request->ws_transport_posix = transport_posix;
        request->ws_transport_posix_direct = transport_posix_direct;
        request->timeout_ms = first;
        request->max_bytes = (size_t)second;
        request->ws_tcp_framing = framing;
        return request;
    }
    request->ws_id = entry->id;
    request->ws_tcp_framing = entry->tcp_framing;
    request->ws_structured_errors = entry->structured_errors;
    if (receive_op) {
        request->ws_operation = WS_RECEIVE;
        request->max_bytes = receive_limit;
    } else if (send_op) {
        request->ws_operation = WS_SEND;
        if (entry->tcp_framing == CETTA_TCP_FRAMES_BE32 || entry->tcp_framing == CETTA_TCP_BYTES) {
            request->ws_position = cetta_tcp_send(entry->connection, (const char *)bytes, bytes_len, send_timeout_ms);
            free(bytes);
        } else {
            request->ws_position = cetta_tcp_send(entry->connection, text, strlen(text), 0u);
        }
    } else if (shutdown_op) {
        request->ws_operation = WS_SHUTDOWN;
        request->ws_shutdown_how = shutdown_how;
        (void)cetta_tcp_shutdown(entry->connection, shutdown_how);
    } else {
        request->ws_operation = WS_CLOSE;
        cetta_ws_close(entry->connection, 1000, "");
    }
    return request;
}

static Atom *io_ws_accepted(CettaIoRuntime *runtime, Arena *arena, CettaIoRequest *r) {
    Atom *connection = atom_int(arena, (int64_t)r->id);
    CettaWsConnection *accepted = r->ws_accepted;
    CettaIoWs *entry = calloc(1, sizeof(*entry));
    r->ws_accepted = NULL;
    if (!entry) {
        cetta_ws_release(accepted);
        return atom_expr(arena, (Atom *[]){atom_symbol(arena, "ws:closed"), connection,
            atom_int(arena, 1011), atom_string(arena, "out of memory")}, 4);
    }
    *entry = (CettaIoWs){r->id, accepted, runtime->ws};
    runtime->ws = entry;
    const CettaWsRequest *request = cetta_ws_request(accepted);
    Atom **fields = cetta_malloc((request->field_count ? request->field_count : 1u) * sizeof(*fields));
    for (size_t i = 0; i < request->field_count; ++i)
        fields[i] = atom_expr2(arena, atom_string(arena, request->names[i]), atom_string(arena, request->values[i]));
    Atom *result = atom_expr(arena, (Atom *[]){atom_symbol(arena, "ws:accepted"), connection,
        atom_string(arena, request->target), atom_string(arena, request->peer),
        atom_expr(arena, fields, request->field_count)}, 5);
    free(fields);
    return result;
}

static Atom *io_ws_result(CettaIoRuntime *runtime, Arena *arena, CettaIoRequest *r) {
    if (r->ws_operation == WS_LISTEN)
        return r->ws_listen_error
            ? atom_expr3(arena, atom_symbol(arena, "ws:listen-failed"), atom_int(arena, (int64_t)r->id),
                         atom_string(arena, r->ws_listen_error))
            : atom_expr3(arena, atom_symbol(arena, "ws:listening"), atom_int(arena, (int64_t)r->id),
                         atom_int(arena, (int64_t)r->ws_port));
    if (r->ws_operation == WS_ACCEPT && r->ws_accepted) return io_ws_accepted(runtime, arena, r);
    if (r->ws_operation == WS_ACCEPT || r->ws_operation == WS_STOP)
        return atom_expr2(arena, atom_symbol(arena, "ws:stopped"), atom_int(arena, (int64_t)r->ws_id));
    CettaIoWs *entry = io_ws_find(runtime, r->ws_id);
    Atom *connection = atom_int(arena, (int64_t)r->ws_id);
    CettaWsClosed closed = {.code = 1006};
    CettaWsState state = entry ? cetta_ws_state(entry->connection, &closed) : CETTA_WS_CLOSED;
    bool tcp = r->ws_tcp;
    if (r->ws_operation == WS_RECEIVE && r->ws_has_text) {
        r->ws_has_text = false;
        if (tcp && (r->ws_tcp_framing == CETTA_TCP_FRAMES_BE32 || r->ws_tcp_framing == CETTA_TCP_BYTES)) {
            size_t len = r->ws_text_len;
            uint8_t *data = len ? (uint8_t *)r->ws_text : NULL;
            if (!len) free(r->ws_text);
            r->ws_text = NULL;
            r->ws_text_len = 0u;
            CettaTensor *tensor = NULL;
            CettaTensorStatus status = cetta_tensor_new_take(CETTA_TENSOR_U8, &len, 1, data, len, &tensor);
            if (status != CETTA_TENSOR_OK) {
                free(data);
                return atom_expr3(arena, atom_symbol(arena, "tcp:closed"), connection,
                                  atom_string(arena, "out of memory"));
            }
            Atom *payload = cetta_tensor_atom(arena, tensor);
            cetta_tensor_release(tensor);
            if (!payload) {
                return atom_expr3(arena, atom_symbol(arena, "tcp:closed"), connection,
                                  atom_string(arena, "out of memory"));
            }
            return atom_expr3(arena, atom_symbol(arena, "tcp:received"), connection, payload);
        }
        const char *recv_tag = tcp ? "tcp:received" : (r->ws_is_binary ? "ws:binary" : "ws:message");
        return atom_expr3(arena, atom_symbol(arena, recv_tag), connection,
                          atom_string_n(arena, r->ws_text, r->ws_text_len));
    }
    if (r->ws_operation == WS_CONNECT && (state == CETTA_WS_OPEN || r->ws_direct_connected)) {
        r->ws_direct_connected = false;
        return atom_expr2(arena, atom_symbol(arena, tcp ? "tcp:connected" : "ws:connected"), connection);
    }
    if (r->ws_operation == WS_SEND) {
        uint64_t pos = r->ws_position;
        r->ws_position = 0u;
        if (tcp && entry) {
            size_t sent_bytes = 0u;
            CettaTcpSendStatus status = cetta_tcp_send_take_outcome(entry->connection, pos, &sent_bytes);
            if (status == CETTA_TCP_SEND_TIMED_OUT)
                return atom_expr3(arena, atom_symbol(arena, "tcp:timed-out"), connection,
                                  atom_int(arena, (int64_t)sent_bytes));
            if (status == CETTA_TCP_SEND_SENT)
                return atom_expr2(arena, atom_symbol(arena, "tcp:sent"), connection);
            if (status == CETTA_TCP_SEND_WRITE_SHUT && state != CETTA_WS_CLOSED)
                return atom_expr3(arena, atom_symbol(arena, "tcp:closed"), connection,
                                  atom_string(arena, "write shut down"));
        } else if (entry && pos && cetta_ws_sent(entry->connection, pos)) {
            return atom_expr2(arena, atom_symbol(arena, "ws:sent"), connection);
        }
    }
    if (r->ws_operation == WS_PING) {
        uint64_t pos = r->ws_position;
        r->ws_position = 0u;
        if (entry && pos && cetta_ws_sent(entry->connection, pos)) {
            return atom_expr2(arena, atom_symbol(arena, "ws:ping-sent"), connection);
        }
    }
    if (r->ws_operation == WS_SHUTDOWN && entry && !closed.transport_code &&
        cetta_tcp_shutdown_done(entry->connection, r->ws_shutdown_how))
        return atom_expr2(arena, atom_symbol(arena, "tcp:shut-down"), connection);
    if (r->ws_operation == WS_CLOSE) io_ws_drop(runtime, r->ws_id);
    if (closed.transport_code) {
        if (tcp && r->ws_structured_errors) {
            const char *detail = closed.os_detail[0] ? closed.os_detail : closed.transport_message;
            Atom *err_atom = closed.gai_errno
                ? atom_expr3(arena, atom_symbol(arena, "tcp:gai-error"),
                             atom_int(arena, closed.gai_errno),
                             atom_string(arena, detail))
                : atom_expr3(arena, atom_symbol(arena, "tcp:os-error"),
                             atom_int(arena, closed.os_errno),
                             atom_string(arena, detail));
            return atom_expr(arena, (Atom *[]){atom_symbol(arena, "tcp:failed"), connection,
                atom_int(arena, closed.transport_code), atom_string(arena, closed.transport_message), err_atom}, 5);
        }
        return atom_expr(arena, (Atom *[]){atom_symbol(arena, tcp ? "tcp:failed" : "ws:failed"), connection,
            atom_int(arena, closed.transport_code), atom_string(arena, closed.transport_message)}, 4);
    }
    /* A TCP connection that ended has no close code, only a reason when this
     * side ended it for one. */
    if (tcp)
        return atom_expr3(arena, atom_symbol(arena, "tcp:closed"), connection, atom_string(arena, closed.reason));
    return atom_expr(arena, (Atom *[]){atom_symbol(arena, "ws:closed"), connection,
        atom_int(arena, closed.code), atom_string(arena, closed.reason)}, 4);
}

#ifndef __EMSCRIPTEN__
static Atom *io_direct_fail_atom(Arena *arena, Atom *handle, int code, const char *msg,
                                 bool structured, int os_errno, int gai_errno, const char *detail) {
    const char *text = (detail && detail[0]) ? detail : msg;
    if (structured) {
        Atom *err = gai_errno
            ? atom_expr3(arena, atom_symbol(arena, "tcp:gai-error"),
                         atom_int(arena, gai_errno), atom_string(arena, text))
            : atom_expr3(arena, atom_symbol(arena, "tcp:os-error"),
                         atom_int(arena, os_errno), atom_string(arena, text));
        return atom_expr(arena, (Atom *[]){atom_symbol(arena, "tcp:failed"), handle,
            atom_int(arena, code), atom_string(arena, msg), err}, 5);
    }
    return atom_expr(arena, (Atom *[]){atom_symbol(arena, "tcp:failed"), handle,
        atom_int(arena, code), atom_string(arena, msg)}, 4);
}

static Atom *io_direct_result(CettaIoRuntime *runtime, Arena *arena, CettaIoRequest *r) {
    Atom *handle = atom_int(arena, (int64_t)(r->direct_op == DIRECT_LISTEN ? r->id : r->direct_id));
    if (r->direct_op == DIRECT_LISTEN) {
        if (r->direct_gai_errno || r->direct_errno) {
            const char *detail = r->direct_err_detail[0] ? r->direct_err_detail : "listen failed";
            if (r->ws_structured_errors) {
                Atom *err = r->direct_gai_errno
                    ? atom_expr3(arena, atom_symbol(arena, "tcp:gai-error"),
                                 atom_int(arena, r->direct_gai_errno), atom_string(arena, detail))
                    : atom_expr3(arena, atom_symbol(arena, "tcp:os-error"),
                                 atom_int(arena, r->direct_errno), atom_string(arena, detail));
                return atom_expr(arena, (Atom *[]){atom_symbol(arena, "tcp:listen-failed"),
                    handle, atom_string(arena, detail), err}, 4);
            }
            return atom_expr3(arena, atom_symbol(arena, "tcp:listen-failed"),
                              handle, atom_string(arena, detail));
        }
        return atom_expr3(arena, atom_symbol(arena, "tcp:listening"),
                          handle, atom_int(arena, (int64_t)r->ws_port));
    }
    if (r->direct_op == DIRECT_STOP)
        return atom_expr2(arena, atom_symbol(arena, "tcp:stopped"), handle);
    if (r->direct_op == DIRECT_ACCEPT) {
        if (r->direct_would_block)
            return atom_expr2(arena, atom_symbol(arena, "tcp:would-block"), handle);
        if (r->direct_listen_closed)
            return atom_expr2(arena, atom_symbol(arena, "tcp:listen-closed"), handle);
        if (r->direct_errno) {
            const char *detail = r->direct_err_detail[0] ? r->direct_err_detail : "accept failed";
            if (r->ws_structured_errors) {
                Atom *err = atom_expr3(arena, atom_symbol(arena, "tcp:os-error"),
                                       atom_int(arena, r->direct_errno), atom_string(arena, detail));
                return atom_expr(arena, (Atom *[]){atom_symbol(arena, "tcp:listen-failed"),
                    handle, atom_string(arena, detail), err}, 4);
            }
            return atom_expr3(arena, atom_symbol(arena, "tcp:listen-failed"),
                              handle, atom_string(arena, detail));
        }
        int cfd = r->direct_accepted_fd;
        r->direct_accepted_fd = -1;
        CettaIoDirectSocket *conn = calloc(1, sizeof(*conn));
        if (!conn) {
            if (cfd >= 0) close(cfd);
            return atom_expr3(arena, atom_symbol(arena, "tcp:listen-failed"),
                              handle, atom_string(arena, "out of memory"));
        }
        *conn = (CettaIoDirectSocket){
            .id = r->id,
            .fd = cfd,
            .is_listener = false,
            .structured_errors = r->ws_structured_errors,
            .next = runtime->direct_sockets,
        };
        runtime->direct_sockets = conn;
        return atom_expr(arena, (Atom *[]){atom_symbol(arena, "tcp:accepted"),
            atom_int(arena, (int64_t)r->id),
            atom_string(arena, r->direct_peer_host),
            atom_int(arena, (int64_t)r->direct_peer_port)}, 4);
    }
    if (r->direct_op == DIRECT_RECEIVE) {
        if (r->direct_would_block)
            return atom_expr2(arena, atom_symbol(arena, "tcp:would-block"), handle);
        if (r->direct_eof)
            return atom_expr2(arena, atom_symbol(arena, "tcp:eof"), handle);
        if (r->direct_errno)
            return io_direct_fail_atom(arena, handle, 56, "Failure when receiving data from the peer",
                                       r->ws_structured_errors, r->direct_errno, 0, r->direct_err_detail);
        size_t len = r->direct_len;
        uint8_t *data = len ? r->direct_buf : NULL;
        if (!len) free(r->direct_buf);
        r->direct_buf = NULL;
        r->direct_len = 0u;
        CettaTensor *tensor = NULL;
        CettaTensorStatus status = cetta_tensor_new_take(CETTA_TENSOR_U8, &len, 1, data, len, &tensor);
        if (status != CETTA_TENSOR_OK) {
            free(data);
            return atom_expr3(arena, atom_symbol(arena, "tcp:closed"), handle,
                              atom_string(arena, "out of memory"));
        }
        Atom *payload = cetta_tensor_atom(arena, tensor);
        cetta_tensor_release(tensor);
        if (!payload)
            return atom_expr3(arena, atom_symbol(arena, "tcp:closed"), handle,
                              atom_string(arena, "out of memory"));
        return atom_expr3(arena, atom_symbol(arena, "tcp:received"), handle, payload);
    }
    if (r->direct_op == DIRECT_RECEIVE_INTO) {
        if (r->direct_would_block)
            return atom_expr2(arena, atom_symbol(arena, "tcp:would-block"), handle);
        if (r->direct_eof)
            return atom_expr2(arena, atom_symbol(arena, "tcp:eof"), handle);
        if (r->direct_errno)
            return io_direct_fail_atom(arena, handle, 56, "Failure when receiving data from the peer",
                                       r->ws_structured_errors, r->direct_errno, 0, r->direct_err_detail);
        return atom_expr3(arena, atom_symbol(arena, "tcp:received-into"), handle,
                          io_size_atom(arena, r->direct_offset));
    }
    if (r->direct_op == DIRECT_SEND_FROM) {
        if (r->direct_would_block)
            return atom_expr2(arena, atom_symbol(arena, "tcp:would-block"), handle);
        if (r->direct_errno)
            return io_direct_fail_atom(arena, handle, 55, "Failed sending data to the peer",
                                       r->ws_structured_errors, r->direct_errno, 0, r->direct_err_detail);
        return atom_expr3(arena, atom_symbol(arena, "tcp:sent-some"), handle,
                          io_size_atom(arena, r->direct_offset));
    }
    if (r->direct_op == DIRECT_SEND) {
        if (r->direct_would_block)
            return atom_expr2(arena, atom_symbol(arena, "tcp:would-block"), handle);
        if (r->direct_timed_out)
            return atom_expr3(arena, atom_symbol(arena, "tcp:timed-out"), handle,
                              atom_int(arena, (int64_t)r->direct_offset));
        if (r->direct_errno)
            return io_direct_fail_atom(arena, handle, 55, "Failed sending data to the peer",
                                       r->ws_structured_errors, r->direct_errno, 0, r->direct_err_detail);
        if (r->direct_nowait)
            return atom_expr3(arena, atom_symbol(arena, "tcp:sent-some"), handle,
                              atom_int(arena, (int64_t)r->direct_offset));
        return atom_expr2(arena, atom_symbol(arena, "tcp:sent"), handle);
    }
    if (r->direct_op == DIRECT_SHUTDOWN) {
        if (r->direct_errno)
            return io_direct_fail_atom(arena, handle, 55, "Failed shutting down the socket",
                                       r->ws_structured_errors, r->direct_errno, 0, r->direct_err_detail);
        return atom_expr2(arena, atom_symbol(arena, "tcp:shut-down"), handle);
    }
    if (r->direct_op == DIRECT_CLOSE)
        return atom_expr3(arena, atom_symbol(arena, "tcp:closed"), handle, atom_string(arena, ""));
    /* DIRECT_WATCH */
    size_t ready_n = 0u;
    for (size_t i = 0; i < r->direct_watch_count; ++i)
        if (r->direct_watch[i].revents != 0) ready_n++;
    Atom **pairs = ready_n ? cetta_malloc(ready_n * sizeof(*pairs)) : NULL;
    size_t idx = 0u;
    for (size_t i = 0; i < r->direct_watch_count; ++i) {
        if (r->direct_watch[i].revents != 0) {
            pairs[idx++] = atom_expr2(arena,
                atom_int(arena, (int64_t)r->direct_watch[i].handle_id),
                atom_int(arena, (int64_t)(unsigned short)r->direct_watch[i].revents));
        }
    }
    Atom *list = atom_expr(arena, pairs, (CettaExprLen)ready_n);
    free(pairs);
    return atom_expr2(arena, atom_symbol(arena, "tcp:watched"), list);
}

static void io_direct_listen_start(CettaIoRuntime *runtime, CettaIoRequest *r) {
    char service[8], ebuf[128];
    snprintf(service, sizeof(service), "%u", r->ws_port);
    struct addrinfo hints, *found = NULL;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = r->direct_family;
    hints.ai_socktype = SOCK_STREAM;
    hints.ai_flags = AI_PASSIVE | AI_NUMERICSERV;
    const char *node = (r->url && r->url[0]) ? r->url : NULL;
    errno = 0;
    int gai = getaddrinfo(node, service, &hints, &found);
    if (gai != 0) {
        int saved = errno;
        r->direct_gai_errno = gai;
        const char *msg = (gai == EAI_SYSTEM && saved != 0)
            ? io_direct_errno_text(saved, ebuf, sizeof(ebuf))
            : gai_strerror(gai);
        snprintf(r->direct_err_detail, sizeof(r->direct_err_detail), "%s", msg ? msg : "name resolution failed");
        io_ready_append(runtime, r);
        return;
    }
    int fd = -1, failure = EADDRNOTAVAIL;
    int backlog = r->direct_backlog >= 0 ? r->direct_backlog : 0;
    for (struct addrinfo *a = found; a && fd < 0; a = a->ai_next) {
        fd = socket(a->ai_family, a->ai_socktype | SOCK_NONBLOCK | SOCK_CLOEXEC, a->ai_protocol);
        if (fd < 0) { failure = errno; continue; }
        if (r->direct_reuse_addr) {
            int one = 1;
            (void)setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
        }
        if (bind(fd, a->ai_addr, a->ai_addrlen) != 0 || listen(fd, backlog) != 0) {
            failure = errno;
            close(fd);
            fd = -1;
        }
    }
    freeaddrinfo(found);
    struct sockaddr_storage bound;
    socklen_t blen = sizeof(bound);
    if (fd >= 0 && getsockname(fd, (struct sockaddr *)&bound, &blen) != 0) {
        failure = errno;
        close(fd);
        fd = -1;
    }
    if (fd < 0) {
        r->direct_errno = failure;
        snprintf(r->direct_err_detail, sizeof(r->direct_err_detail), "%s",
                 io_direct_errno_text(failure, ebuf, sizeof(ebuf)));
        io_ready_append(runtime, r);
        return;
    }
    unsigned port = bound.ss_family == AF_INET6
        ? ntohs(((struct sockaddr_in6 *)&bound)->sin6_port)
        : ntohs(((struct sockaddr_in *)&bound)->sin_port);
    CettaIoDirectSocket *l = calloc(1, sizeof(*l));
    if (!l) {
        close(fd);
        r->direct_errno = ENOMEM;
        snprintf(r->direct_err_detail, sizeof(r->direct_err_detail), "Out of memory");
        io_ready_append(runtime, r);
        return;
    }
    *l = (CettaIoDirectSocket){
        .id = r->id,
        .fd = fd,
        .is_listener = true,
        .structured_errors = r->ws_structured_errors,
        .bound_port = port,
        .next = runtime->direct_sockets,
    };
    runtime->direct_sockets = l;
    r->ws_port = port;
    r->direct_id = r->id;
    io_ready_append(runtime, r);
}
#endif

/* Why a request was not begun: INPUT is none, or what it asks for cannot be had now,
 * of which the program is no more at fault than of what an answer says. */
typedef struct {
    bool refused;
    char text[256];
} CettaIoRefusal;

static CettaIoRequest *io_not_begun(CettaIoRefusal *why, bool refused, const char *text) {
    why->refused = refused;
    if (why->text != text) snprintf(why->text, sizeof(why->text), "%s", text);
    return NULL;
}

/* REQUEST is in the table from now on.  DECIDING: its answer is for a space. */
static void io_request_link(CettaIoRuntime *runtime, CettaIoRequest *request, bool deciding) {
    request->next = runtime->requests;
    runtime->requests = request;
    request->deciding = deciding;
    if (eval_transaction_number)
        request->begun_in = eval_transaction_number(&request->begun_around);
}

static CettaIoRequest *io_begin(CettaIoRuntime *runtime, Atom *input, bool deciding,
                                CettaIoRefusal *why) {
    char *error = why->text;
    const size_t error_size = sizeof(why->text);
    CettaIoRequest *request = NULL;
#ifndef __EMSCRIPTEN__
    if (input && input->kind == ATOM_EXPR && input->expr.len && atom_is_symbol(input->expr.elems[0], "siwc:request")) {
        int64_t port, deadline;
        const char *kind = input->expr.len == 5 ? io_text_arg(input->expr.elems[1]) : NULL;
        const char *registration = input->expr.len == 5 ? io_text_arg(input->expr.elems[2]) : NULL;
        if (!kind || !registration || !io_nonnegative_int_arg(input->expr.elems[3], &port) || port > 65535 ||
            !io_nonnegative_int_arg(input->expr.elems[4], &deadline))
            return io_not_begun(why, false, "expected (siwc:request kind registration port deadline-ms)");
        request = calloc(1, sizeof(*request));
        if (request) {
            request->provider = IO_SIWC;
            request->siwc = cetta_siwc_start(kind, registration, (unsigned)port, (uint64_t)deadline, runtime->wakeup[1]);
            if (!request->siwc) { free(request); return io_not_begun(why, true, "SIWC provider unavailable or invalid operation"); }
        }
    } else
#ifdef __linux__
    if (input && input->kind == ATOM_EXPR && input->expr.len &&
        atom_is_symbol(input->expr.elems[0], "fs:changed")) {
        /* (fs:changed directory [names [modified]]): names select entries,
         * (except name ...) ignores them instead, and modified also wakes on
         * a write to an entry still open, as a long-lived writer's commit is. */
        const char *directory = input->expr.len >= 2 ? io_text_arg(input->expr.elems[1]) : NULL;
        Atom *names = input->expr.len >= 3 ? input->expr.elems[2] : NULL;
        bool modified = input->expr.len == 4 && atom_is_symbol(input->expr.elems[3], "modified");
        bool except = names && names->kind == ATOM_EXPR && names->expr.len &&
            atom_is_symbol(names->expr.elems[0], "except");
        if (!directory || input->expr.len > 4 || (input->expr.len == 4 && !modified) ||
            (names && names->kind != ATOM_EXPR))
            return io_not_begun(why, false, "expected (fs:changed directory [names [modified]])");
        request = calloc(1, sizeof(*request));
        if (!request) return io_not_begun(why, true, "file-watch allocation failed");
        request->provider = IO_FILE; request->file_fd = -1;
        request->file_directory = io_strdup(directory);
        request->file_except = except;
        if (names) {
            request->file_names = calloc(names->expr.len, sizeof(char *));
            if (names->expr.len && !request->file_names) {
                io_request_free(NULL, request);
                return io_not_begun(why, true, "file-watch allocation failed");
            }
            for (size_t i = except ? 1u : 0u; i < names->expr.len; ++i) {
                const char *name = io_text_arg(names->expr.elems[i]);
                if (!name) { io_request_free(NULL, request); return io_not_begun(why, false, "file-watch names must be text"); }
                request->file_names[request->file_name_count++] = io_strdup(name);
            }
        }
        request->file_fd = inotify_init1(IN_NONBLOCK | IN_CLOEXEC);
        if (request->file_fd < 0) {
            /* No watch instance: the user's inotify instances or the
             * process's descriptors are used up, whatever the directory. */
            bool exhausted = errno == EMFILE || errno == ENFILE || errno == ENOMEM;
            io_request_free(NULL, request);
            return io_not_begun(why, true, exhausted ? "file-watch cannot start: no inotify instance or descriptor is available" : "file-watch cannot start");
        }
        if (inotify_add_watch(request->file_fd, directory,
            IN_CREATE | IN_CLOSE_WRITE | IN_MOVED_TO | IN_DELETE | IN_DELETE_SELF | IN_MOVE_SELF |
            (modified ? IN_MODIFY : 0u)) < 0) {
            io_request_free(NULL, request);
            return io_not_begun(why, true, "file-watch directory is unavailable");
        }
    } else
#endif
    if (input && input->kind == ATOM_EXPR && input->expr.len == 1 &&
        atom_is_symbol(input->expr.elems[0], "host:notice")) {
        if (!runtime->notice_registration) return io_not_begun(why, true, "host notifier is unavailable");
        request = calloc(1, sizeof(*request));
        if (request) { request->provider = IO_NOTICE; request->notice_generation = cetta_host_notice_generation(); }
    } else if (input && input->kind == ATOM_EXPR && input->expr.len &&
        (atom_is_symbol(input->expr.elems[0], "cwp:request") ||
         atom_is_symbol(input->expr.elems[0], "space:request"))) {
        request = io_parse_ipc(input, runtime->value_byte_limit, error, error_size);
    } else if (input && input->kind == ATOM_EXPR && input->expr.len &&
        (atom_is_symbol(input->expr.elems[0], "ws:connect") || atom_is_symbol(input->expr.elems[0], "ws:receive") ||
         atom_is_symbol(input->expr.elems[0], "ws:send") || atom_is_symbol(input->expr.elems[0], "ws:send-binary") ||
         atom_is_symbol(input->expr.elems[0], "ws:ping") || atom_is_symbol(input->expr.elems[0], "ws:close") ||
         atom_is_symbol(input->expr.elems[0], "ws:listen") || atom_is_symbol(input->expr.elems[0], "ws:accept") ||
         atom_is_symbol(input->expr.elems[0], "ws:stop"))) {
        request = io_parse_ws(runtime, input, error, error_size);
    } else if (input && input->kind == ATOM_EXPR && input->expr.len &&
        (atom_is_symbol(input->expr.elems[0], "tcp:connect") || atom_is_symbol(input->expr.elems[0], "tcp:connect-host") ||
         atom_is_symbol(input->expr.elems[0], "tcp:receive") ||
         atom_is_symbol(input->expr.elems[0], "tcp:receive-into") || atom_is_symbol(input->expr.elems[0], "tcp:send-from") ||
         atom_is_symbol(input->expr.elems[0], "tcp:send") || atom_is_symbol(input->expr.elems[0], "tcp:shutdown") ||
         atom_is_symbol(input->expr.elems[0], "tcp:close") || atom_is_symbol(input->expr.elems[0], "tcp:listen") ||
         atom_is_symbol(input->expr.elems[0], "tcp:accept") || atom_is_symbol(input->expr.elems[0], "tcp:stop") ||
         atom_is_symbol(input->expr.elems[0], "tcp:watch"))) {
        request = io_parse_tcp(runtime, input, error, error_size);
    } else if (input && input->kind == ATOM_EXPR && input->expr.len &&
        atom_is_symbol(input->expr.elems[0], "io:when-ready")) {
        int64_t delay;
        Atom *ids = input->expr.len == 3 ? input->expr.elems[1] : NULL;
        if (!ids || ids->kind != ATOM_EXPR || !ids->expr.len ||
            !atom_is_symbol(ids->expr.elems[0], "io:ids") ||
            !io_nonnegative_int_arg(input->expr.elems[2], &delay))
            return io_not_begun(why, false, "expected (io:when-ready (io:ids ...) timeout-ms)");
        size_t count = ids->expr.len - 1u;
        if (count > (SIZE_MAX - sizeof(CettaIoInterest)) / (2u * sizeof(uint64_t)))
            return io_not_begun(why, true, "too many readiness IDs");
        CettaIoInterest *interest = calloc(1, sizeof(*interest) + 2u * count * sizeof(uint64_t));
        if (!interest) return io_not_begun(why, true, "readiness allocation failed");
        for (size_t i = 0u; i < count; ++i) {
            int64_t id;
            if (!io_nonnegative_int_arg(ids->expr.elems[i + 1u], &id) || !id) {
                free(interest);
                return io_not_begun(why, false, "readiness IDs must be positive integers");
            }
            if ((uint64_t)id < runtime->next_id)
                interest->ids[interest->count++] = (uint64_t)id;
        }
        qsort(interest->ids, interest->count, sizeof(uint64_t), io_id_compare);
        request = calloc(1, sizeof(*request));
        if (!request) {
            free(interest);
            return io_not_begun(why, true, "readiness allocation failed");
        }
        request->provider = IO_WHEN_READY;
        request->interest = interest;
        request->timer_started = io_now_ms();
        request->timer_due = request->timer_started + (uint64_t)delay;
    } else if (input && input->kind == ATOM_EXPR && input->expr.len &&
        atom_is_symbol(input->expr.elems[0], "timer:after")) {
        int64_t delay;
        if (input->expr.len != 2 || !io_nonnegative_int_arg(input->expr.elems[1], &delay))
            return io_not_begun(why, false, "expected (timer:after nonnegative-milliseconds)");
        request = calloc(1, sizeof(*request));
        if (request) {
            request->provider = IO_TIMER;
            request->timer_started = io_now_ms();
            request->timer_due = request->timer_started + (uint64_t)delay;
        }
    } else if (input && input->kind == ATOM_EXPR && input->expr.len &&
               atom_is_symbol(input->expr.elems[0], "proc:request")) {
        int64_t timeout;
        if (input->expr.len != 7 || !io_nonnegative_int_arg(input->expr.elems[4], &timeout))
            return io_not_begun(why, false, "expected (proc:request argv cwd env timeout-ms stdout-file stderr-file)");
        request = calloc(1, sizeof(*request));
        if (request) {
            request->provider = IO_PROCESS;
            if (!runtime->process_owner) {
                free(request);
                return io_not_begun(why, true, "native process owner is unavailable");
            }
            request->process = cetta_proc_start(input->expr.elems[1], io_text_arg(input->expr.elems[2]),
                input->expr.elems[3], (uint64_t)timeout, io_text_arg(input->expr.elems[5]),
                io_text_arg(input->expr.elems[6]), error, error_size);
            if (!request->process) {
                free(request);
                char invalid[128];
                snprintf(invalid, sizeof(invalid), "process start: %s", strerror(EINVAL));
                return io_not_begun(why, strncmp(error, "process start: ", 15u) == 0 &&
                                         strcmp(error, invalid) != 0, error);
            }
            else {
                request->process_out = io_strdup(io_text_arg(input->expr.elems[5]));
                request->process_err = io_strdup(io_text_arg(input->expr.elems[6]));
            }
        }
    } else
#endif
    {
        size_t pending = 0;
        for (CettaIoRequest *r = runtime->requests; r; r = r->next)
            if (r->provider == IO_HTTP) ++pending;
        if (pending >= cetta_http_worker_default_limits().jobs)
            return io_not_begun(why, true, "HTTP queue capacity exceeded");
        request = io_parse_http_request(input, error, error_size);
    }
    if (!request)
        return io_not_begun(why, false, error[0] ? error : "unsupported I/O request");
    request->id = runtime->next_id++;
    request->runtime = runtime;
#ifndef __EMSCRIPTEN__
    if (request->provider == IO_PROCESS) {
        if (!cetta_proc_owner_add(runtime->process_owner, request->id, request->process)) {
            io_request_free(runtime, request);
            return io_not_begun(why, true, "could not register native process");
        }
        request->process = NULL; /* owner alone now signals, polls and frees */
    }
#endif
#ifndef __EMSCRIPTEN__
    /* A listener is named by its ws:listen request and binds at once; a
     * failure to bind is that request's completion. Its host's name may take
     * long to look up: the request is in no table yet. */
    if (request->provider == IO_WS && request->ws_operation == WS_LISTEN) {
        char why[160] = "";
        CettaIoWsListener *entry = calloc(1, sizeof(*entry));
        CettaOutsideWait outside = cetta_outside_wait_begin();
        CettaWsListener *listener = entry ? cetta_ws_listen(request->url, request->ws_port, request->max_bytes,
            request->ws_max_connections, (uint32_t)request->timeout_ms, runtime->wakeup[1], why, sizeof(why)) : NULL;
        cetta_outside_wait_end(&outside);
        if (listener) {
            *entry = (CettaIoWsListener){request->id, listener, runtime->listeners};
            runtime->listeners = entry;
            request->ws_id = request->id;
            request->ws_port = cetta_ws_listener_port(listener);
        } else {
            free(entry);
            request->ws_listen_error = io_strdup(why[0] ? why : "out of memory");
        }
    }
#endif
    io_request_link(runtime, request, deciding);
#ifndef __EMSCRIPTEN__
    if (request->provider == IO_WS && request->ws_operation == WS_STOP) {
        io_watch_pause(runtime);
        io_ws_listener_drop(runtime, request->ws_id);
    }
    if (request->provider == IO_TCP_DIRECT) {
        if (request->direct_op == DIRECT_LISTEN) {
            io_direct_listen_start(runtime, request);
        } else if (request->direct_op == DIRECT_STOP || request->direct_op == DIRECT_CLOSE) {
            io_watch_pause(runtime);
            io_direct_detach_and_close(runtime, request->direct_id);
            io_ready_append(runtime, request);
        } else if (request->direct_op == DIRECT_SHUTDOWN) {
            CettaIoDirectSocket *ds = io_direct_find(runtime, request->direct_id);
            if (!ds || ds->is_listener) {
                request->direct_errno = EBADF;
                snprintf(request->direct_err_detail, sizeof(request->direct_err_detail), "Bad file descriptor");
            } else {
                int how = (request->ws_shutdown_how == CETTA_TCP_SHUT_RD) ? SHUT_RD
                        : (request->ws_shutdown_how == CETTA_TCP_SHUT_WR) ? SHUT_WR : SHUT_RDWR;
                if (shutdown(ds->fd, how) != 0) {
                    int err = errno;
                    char ebuf[128];
                    request->direct_errno = err;
                    snprintf(request->direct_err_detail, sizeof(request->direct_err_detail), "%s",
                             io_direct_errno_text(err, ebuf, sizeof(ebuf)));
                } else {
                    if (request->ws_shutdown_how & CETTA_TCP_SHUT_RD) ds->shut_rd = true;
                    if (request->ws_shutdown_how & CETTA_TCP_SHUT_WR) ds->shut_wr = true;
                }
            }
            io_ready_append(runtime, request);
        } else {
            /* Execute immediate non-blocking kernel syscall at submit time so
             * nowait calls happen synchronously in program order and already-
             * ready blocking/watch calls avoid an unnecessary poll sleep. */
            io_direct_pump(runtime, request);
        }
    }
    if (request->provider == IO_WS && request->ws_operation == WS_CONNECT) {
        CettaIoWs *entry = calloc(1, sizeof(*entry));
        CettaWsConnection *connection = NULL;
        if (entry) {
            if (request->ws_tcp) {
                unsigned tcp_opts = (request->ws_no_proxy ? CETTA_TCP_OPT_NO_PROXY : 0u) |
                                    (request->ws_transport_posix ? CETTA_TCP_OPT_POSIX : 0u) |
                                    (request->ws_transport_posix_direct ? CETTA_TCP_OPT_DIRECT : 0u);
                if (request->ws_connect_host_port) {
                    connection = cetta_tcp_open_host_port(
                        request->ws_host_is_none ? NULL : request->url,
                        (uint16_t)request->ws_port, request->ws_tcp_family,
                        (uint32_t)request->timeout_ms, request->max_bytes,
                        request->ws_tcp_framing, tcp_opts, runtime->wakeup[1]);
                } else {
                    connection = cetta_tcp_open(request->url, (uint32_t)request->timeout_ms, request->max_bytes,
                                                request->ws_tcp_framing, request->ca_file, tcp_opts,
                                                runtime->wakeup[1]);
                }
            } else {
                size_t header_count = 0u;
                size_t guard_count = 0u;
                const char *guards[16];
                for (CettaIoHeader *h = request->headers; h; h = h->next) {
                    header_count++;
                    if (h->credential_secret) {
                        if (guard_count >= 16u) {
                            guard_count = 17u;
                            break;
                        }
                        guards[guard_count++] = h->credential_secret;
                    }
                }
                bool ok = guard_count <= 16u;
                char **formatted = (ok && header_count) ? calloc(header_count, sizeof(*formatted)) : NULL;
                if (ok && header_count && !formatted) ok = false;
                size_t idx = 0u;
                for (CettaIoHeader *h = request->headers; ok && h; h = h->next, ++idx) {
                    size_t klen = strlen(h->key);
                    size_t vlen = strlen(h->value);
                    /* libcurl sends an empty header value only with "Name;";
                     * "Name:" suppresses the header instead. */
                    size_t sz = vlen ? (klen + 2u + vlen + 1u) : (klen + 2u);
                    formatted[idx] = malloc(sz);
                    if (!formatted[idx]) {
                        ok = false;
                        break;
                    }
                    if (vlen) snprintf(formatted[idx], sz, "%s: %s", h->key, h->value);
                    else snprintf(formatted[idx], sz, "%s;", h->key);
                }
                if (ok) {
                    CettaWsOptions open_opts = request->ws_options;
                    open_opts.credential_guards = guard_count ? guards : NULL;
                    open_opts.credential_guard_count = guard_count;
                    connection = cetta_ws_open_ex(request->url, (uint32_t)request->timeout_ms, request->max_bytes,
                                                  request->ca_file, (const char *const *)formatted, header_count,
                                                  &open_opts, runtime->wakeup[1]);
                }
                if (formatted) {
                    for (size_t i = 0u; i < header_count; ++i) {
                        if (formatted[i]) {
                            volatile char *p = formatted[i];
                            while (*p) *p++ = 0;
                            free(formatted[i]);
                        }
                    }
                    free(formatted);
                }
            }
        }
        if (!connection) {
            bool raw = request->ws_tcp;
            free(entry);
            io_request_unlink(runtime, request);
            io_request_free(runtime, request);
            return io_not_begun(why, true, raw ? "raw connection provider unavailable" : "WebSocket provider unavailable");
        }
        *entry = (CettaIoWs){request->id, connection, runtime->ws, request->ws_tcp,
                             request->ws_structured_errors, request->ws_tcp_framing, request->max_bytes};
        runtime->ws = entry;
        request->ws_id = request->id;
    }
#endif
    if (request->provider == IO_HTTP && !io_http_start(runtime, request, error, error_size)) {
        io_request_unlink(runtime, request);
        io_request_free(runtime, request);
        return io_not_begun(why, true, error[0] ? error : "I/O provider unavailable");
    }
#ifndef __EMSCRIPTEN__
    io_watch_also(runtime, request);
#endif
    return request;
}

/* The space SPACE_REF names, to which the answers of requests are to go. */
static Space *io_space_arg(CettaIoRuntime *runtime, Space *self, Arena *arena,
                           Atom *space_ref) {
    return runtime->library_ctx && self && eval_space_to_write
        ? eval_space_to_write(self, arena, space_ref) : NULL;
}

/* What a program that names a space for a request's answer does outside happens once,
 * and what it does inside, in a step that runs again, as often as the step does.  So
 * these are two calls: io_submit, io_forward and io_cancel are the first, io_address and
 * io_retract the second.  Outside a transaction the first does it all, but for taking an
 * answer back that has come. */

/* REQUEST goes on: somebody gets its answer, or it is watched again. */
static void io_request_on(CettaIoRuntime *runtime, CettaIoRequest *request) {
    if (request->ready) io_ready_append(runtime, request);
#ifndef __EMSCRIPTEN__
    else io_watch_also(runtime, request);
#endif
}

/* The turn of RUNTIME, or NULL where nobody else can have it. */
static CettaTurn *io_turn(CettaIoRuntime *runtime) {
#ifndef __EMSCRIPTEN__
    return &runtime->turn;
#else
    (void)runtime;
    return NULL;
#endif
}

/* Whoever was DECIDING about the answer of REQUEST has done so. */
static void io_request_decided(CettaIoRuntime *runtime, CettaIoRequest *request) {
    if (!--request->deciding) io_request_on(runtime, request);
}

static void io_let_go(void *context, uint64_t id) {
    CettaIoRuntime *runtime = context;
    CETTA_SCOPED_OUTSIDE_OPERATION(telling);
    cetta_io_turn_take(runtime);
    CettaIoRequest *request = io_request_find(runtime, id);
    if (request && request->deciding) io_request_decided(runtime, request);
}

/* Whether the program is DECIDING about the answer of REQUEST until the transaction that
 * it is in has failed or the outermost one is over; if OUTERMOST, only then.  Outside one
 * it has decided. */
static bool io_request_held(CettaIoRuntime *runtime, CettaIoRequest *request, bool outermost) {
    return eval_once_over && eval_once_over(io_let_go, runtime, request->id, outermost);
}

/* (io:submit REQUEST), or the first half of (io:submit REQUEST SPACE).  Whoever is told
 * by an atom in SPACE is told there too that nothing could be begun. */
static Atom *io_submit(CettaIoRuntime *runtime, Space *self, Arena *arena,
                       Atom *head, Atom **args, uint32_t nargs) {
    if (nargs != 1u && nargs != 2u)
        return io_error(arena, head, args, nargs,
                        "expected: (io:submit request) or (io:submit request space)");
    if (!runtime)
        return io_error(arena, head, args, nargs, "I/O runtime or request identity is unavailable");
    Space *to = nargs == 2u ? io_space_arg(runtime, self, arena, args[1]) : NULL;
    if (nargs == 2u && !to)
        return io_error(arena, head, args, nargs, "expected a space that can be written");
    cetta_io_turn_take(runtime);
    if (!runtime->next_id || runtime->next_id > (uint64_t)INT64_MAX)
        return io_error(arena, head, args, nargs, "I/O runtime or request identity is unavailable");
    CettaIoRefusal why = {0};
    CettaIoRequest *request = io_begin(runtime, args[0], to != NULL, &why);
    if (!request && to && why.refused && (request = calloc(1, sizeof(*request)))) {
        request->provider = IO_REFUSED;
        request->refusal = io_strdup(why.text);
        request->id = runtime->next_id++;
        request->runtime = runtime;
        io_request_link(runtime, request, true);
        io_ready_append(runtime, request);
    }
    if (request && to) {
        /* What has begun has its place at once: the program may be stopped before it
         * comes to the second half. */
        io_request_address(runtime, request, to);
        if (!io_request_held(runtime, request, true)) io_request_decided(runtime, request);
    }
    return request ? atom_expr2(arena, atom_symbol(arena, "io:pending"),
                                atom_int(arena, (int64_t)request->id))
                   : io_error(arena, head, args, nargs, why.text);
}

static void io_address_now(void *context, uint64_t id, Space *to, bool stands) {
    if (!stands) return;
    CettaIoRuntime *runtime = context;
    CETTA_SCOPED_OUTSIDE_OPERATION(telling);
    cetta_io_turn_take(runtime);
    CettaIoRequest *request = io_request_find(runtime, id);
    if (request && request->deciding) io_request_address(runtime, request, to);
}

/* The other half of (io:submit REQUEST SPACE), told as (io:pending ID) that it has begun,
 * and of (io:forward ID SPACE), which counts only if the transaction does.  SPACE may be
 * one that the transaction has made. */
static Atom *io_address(CettaIoRuntime *runtime, Space *self, Arena *arena,
                        Atom *head, Atom **args, uint32_t nargs) {
    int64_t id;
    Space *to = nargs == 2u ? io_space_arg(runtime, self, arena, args[1]) : NULL;
    bool begun = to && args[0]->kind == ATOM_EXPR && args[0]->expr.len == 2u &&
        atom_is_symbol(args[0]->expr.elems[0], "io:pending");
    if (!to || !io_nonnegative_int_arg(begun ? args[0]->expr.elems[1] : args[0], &id) || !id)
        return io_error(arena, head, args, nargs,
                        "expected a positive request ID and a space that can be written");
    uint64_t outermost;
    if (eval_once_committed)
        (void)eval_once_committed(io_address_now, io_turn(runtime), runtime, (uint64_t)id, to,
                                  begun ? eval_transaction_number(&outermost) : 0u);
    return atom_unit(arena);
}

/* A saved response's header fields as (http:header NAME VALUE) items. */
static Atom *io_http_header_lines(Arena *arena, char *const *lines, size_t count) {
    Atom **items = count ? arena_alloc(arena, count * sizeof(*items)) : NULL;
    for (size_t i = 0; i < count; i++) {
        const char *line = lines[i];
        const char *colon = strchr(line, ':');
        size_t name_size = colon ? (size_t)(colon - line) : strlen(line);
        const char *value = colon ? colon + 1 : "";
        while (*value == ' ') value++;
        char *name = arena_alloc(arena, name_size + 1u);
        memcpy(name, line, name_size);
        name[name_size] = '\0';
        items[i] = atom_expr3(arena, atom_symbol(arena, "http:header"),
                              atom_string(arena, name), atom_string(arena, value));
    }
    return atom_expr(arena, items, (CettaExprLen)count);
}

static Atom *io_http_header_items(Arena *arena, const CettaIoRequest *request) {
    return io_http_header_lines(arena, request->response_headers, request->response_header_count);
}

static Atom *io_http_head(CettaIoRuntime *runtime, Arena *arena, Atom *head, Atom **args, uint32_t nargs) {
    int64_t id;
    if (nargs != 1 || !io_nonnegative_int_arg(args[0], &id) || !id)
        return io_error(arena, head, args, nargs, "expected an owned HTTP request id");
    CettaIoRequest *request = io_request_known(runtime, (uint64_t)id);
    if (!request) return atom_expr2(arena, atom_symbol(arena, "io:unknown"), atom_int(arena, id));
    if (request->provider != IO_HTTP)
        return io_error(arena, head, args, nargs, "expected an HTTP request handle");
    CettaHttpHead observed = {0};
    char **lines = request->response_headers;
    size_t count = request->response_header_count;
    long status = request->status;
    bool known = request->ready;
    if (!request->ready) {
#if CETTA_BUILD_HTTP_PROVIDER_CURL
        CettaHttpReadStatus got = cetta_http_worker_head(runtime->worker, (uint64_t)id, &observed);
        if (got != HTTP_READ_OK) return io_error(arena, head, args, nargs, "HTTP headers unavailable");
        lines = observed.lines; count = observed.count; status = observed.status; known = observed.known;
#else
        return io_error(arena, head, args, nargs, "HTTP headers unavailable");
#endif
    }
    bool reflected = false;
    for (size_t i=0;i<count && !reflected;++i)
        reflected = io_response_has_credential(request, (const unsigned char *)lines[i], strlen(lines[i]));
    Atom *result = reflected ? io_http_text_error(arena, request, "credential-in-response")
        : !known ? atom_expr(arena, (Atom *[]){atom_symbol(arena, "http:head-waiting")}, 1)
        : atom_expr3(arena, atom_symbol(arena, "http:head"), atom_int(arena, status),
                     io_http_header_lines(arena, lines, count));
    cetta_http_head_free(&observed);
    return result;
}
static Atom *io_http_result(Arena *arena, CettaIoRequest *request) {
    bool reflected = request->save_refused ||
        io_response_has_credential(request,
            (const unsigned char *)request->response, request->response_len);
    for (size_t i = 0; request->save_path && !reflected && i < request->response_header_count; i++)
        reflected = io_response_has_credential(request,
            (const unsigned char *)request->response_headers[i],
            strlen(request->response_headers[i]));
    if (reflected)
        return atom_error(arena, io_http_source(arena, request),
            atom_expr2(arena, atom_symbol(arena, "http:error"),
                       atom_symbol(arena, "credential-in-response")));
    if (request->save_errno)
        return atom_error(arena, io_http_source(arena, request),
            atom_expr(arena, (Atom *[]){atom_symbol(arena, "http:error"),
                atom_symbol(arena, "save"), atom_int(arena, request->save_errno),
                atom_string(arena, strerror(request->save_errno))}, 4u));
    if (request->response_budget_exceeded)
        return atom_error(arena, io_http_source(arena, request),
            atom_expr2(arena, atom_symbol(arena, "http:error"),
                       atom_symbol(arena, "response-budget-exceeded")));
    if (request->response_too_large) {
        Atom *reason = atom_expr3(
            arena, atom_symbol(arena, "http:error"),
            atom_symbol(arena, "response-too-large"),
            atom_int(arena, (int64_t)request->max_bytes));
        return atom_error(arena, io_http_source(arena, request), reason);
    }
    if (request->response_has_nul && !request->binary_response) {
        Atom *reason = atom_expr2(
            arena, atom_symbol(arena, "http:error"),
            atom_symbol(arena, "non-text-response"));
        return atom_error(arena, io_http_source(arena, request), reason);
    }
    if (request->transport_code != 0) {
        Atom *reason = atom_expr(
            arena,
            (Atom *[]){atom_symbol(arena, "http:error"),
                       atom_symbol(arena, "transport"),
                       atom_int(arena, request->transport_code),
                       atom_string(arena, request->transport_message)},
            4u);
        return atom_error(arena, io_http_source(arena, request), reason);
    }
    if (request->saved)
        return atom_expr(arena, (Atom *[]){atom_symbol(arena, "http:saved"),
            atom_int(arena, request->status), io_http_header_items(arena, request),
            atom_string(arena, request->save_path),
            atom_int(arena, (int64_t)request->saved_bytes)}, 5u);
    if (request->binary_response)
        return atom_expr3(
            arena, atom_symbol(arena, "http:bytes-response"),
            atom_int(arena, request->status),
            atom_string_n(arena, request->response ? request->response : "", request->response_len));
    if (request->response_metadata) {
        Atom *items[] = {atom_symbol(arena,"http:response-with-metadata"), atom_int(arena,request->status),
            atom_string(arena,request->response?request->response:""),
            atom_expr2(arena,atom_symbol(arena,"http:retry-after"),atom_int(arena,request->retry_after))};
        return atom_expr(arena,items,4u);
    }
    return atom_expr3(
        arena, atom_symbol(arena, "http:response"),
        atom_int(arena, request->status),
        atom_string(arena, request->response ? request->response : ""));
}

#ifndef __EMSCRIPTEN__
static Atom *io_process_result(Arena *arena, CettaIoRequest *request) {
    CettaProcSnapshot *s = &request->process_status;
    const char *kind = s->error ? "failed" : s->timed_out ? "timed-out"
                     : WIFEXITED(s->status) ? "exited" : "signaled";
    int code = s->error ? s->error : s->timed_out ? 0
             : WIFEXITED(s->status) ? WEXITSTATUS(s->status) : WTERMSIG(s->status);
    return atom_expr(arena, (Atom *[]){ atom_symbol(arena, "proc:finished"),
        atom_int(arena, s->pid), atom_symbol(arena, kind), atom_int(arena, code),
        atom_string(arena, request->process_out), atom_string(arena, request->process_err) }, 6);
}
#endif

/* (io:event ID $answer) */
static Atom *io_event_of(Arena *arena, uint64_t id) {
    return atom_expr3(arena, atom_symbol(arena, "io:event"), atom_int(arena, (int64_t)id),
                      atom_var(arena, "answer"));
}

static Atom *io_readiness_result(Arena *arena, const CettaIoInterest *interest) {
    if (!interest->found)
        return atom_expr(arena, (Atom *[]){atom_symbol(arena, "io:idle")}, 1u);
    Atom **ids = arena_alloc(arena, interest->found * sizeof(*ids));
    for (size_t i = 0u; i < interest->found; ++i)
        ids[i] = atom_int(arena, (int64_t)interest->ids[interest->count + i]);
    return atom_expr2(arena, atom_symbol(arena, "io:ready"),
                      atom_expr(arena, ids, interest->found));
}

/* (io:event ID ANSWER) of REQUEST, which has ended. */
static Atom *io_event(CettaIoRuntime *runtime, Arena *arena, CettaIoRequest *request) {
    if (request->event) return atom_deep_copy(arena, request->event);
    char *siwc_result = request->provider == IO_SIWC ? cetta_siwc_result(request->siwc) : NULL;
    Atom *result = request->provider == IO_REFUSED ?
        atom_expr2(arena, atom_symbol(arena, "io:refused"), atom_string(arena, request->refusal)) :
                 request->provider == IO_SIWC ? atom_expr2(arena, atom_symbol(arena, "siwc:result"),
        atom_string(arena, siwc_result ? siwc_result : "{\"status\":\"error\",\"code\":\"result-unavailable\"}")) :
#ifndef __EMSCRIPTEN__
                 request->provider == IO_PROCESS ? io_process_result(arena, request) :
                 request->provider == IO_WS ? io_ws_result(runtime, arena, request) :
                 request->provider == IO_TCP_DIRECT ? io_direct_result(runtime, arena, request) :
                 request->provider == IO_CWP || request->provider == IO_SPACE ? io_ipc_result(arena, request) :
                 request->provider == IO_NOTICE ? atom_expr2(arena, atom_symbol(arena, "host:noticed"),
                    atom_int(arena, (int64_t)cetta_host_notice_generation())) :
                 request->provider == IO_FILE ? atom_expr(arena, (Atom *[]){atom_symbol(arena, "fs:changed"),
                    atom_string(arena, request->file_directory), atom_string(arena, request->file_name),
                    atom_int(arena, request->file_mask)}, 4) :
#endif
                 request->provider == IO_WHEN_READY ? io_readiness_result(arena, request->interest) :
                 request->provider == IO_TIMER ? atom_expr2(arena, atom_symbol(arena, "timer:fired"),
                    atom_int(arena, (int64_t)(request->timer_due - request->timer_started)))
                 : io_http_result(arena, request);
    Atom *event = atom_expr3(
        arena, atom_symbol(arena, "io:event"),
        atom_int(arena, (int64_t)request->id), result);
    free(siwc_result);
    return event;
}

/* Without an ID it takes whichever answer has come.  A transaction does not rest on that:
 * what it has taken nobody else can change, and that there was none is so for a moment. */
static Atom *io_poll(CettaIoRuntime *runtime, Arena *arena,
                     Atom *head, Atom **args, uint32_t nargs) {
    int64_t selected_id = 0;
    bool selected = !io_zero_arg_ok(args, nargs);
    if (selected && (nargs != 1u ||
        !io_nonnegative_int_arg(args[0], &selected_id) || selected_id == 0))
        return io_error(arena, head, args, nargs,
                        "expected: (io:poll) or (io:poll positive-id)");
    io_http_pump(runtime, selected ? selected_id : 0u);
    if (runtime) io_pump(runtime);
    CettaIoRequest *request = selected
        ? io_request_known(runtime, (uint64_t)selected_id)
        : runtime ? runtime->ready_head : NULL;
    if (selected && !request)
        return atom_expr2(arena, atom_symbol(arena, "io:unknown"),
                          atom_int(arena, selected_id));
    if (request && (!request->ready || request->ending)) request = NULL;
    if (!request) {
        Atom *idle = atom_symbol(arena, "io:idle");
        return atom_expr(arena, &idle, 1u);
    }
    io_ready_remove(runtime, request);
    io_request_unlink(runtime, request);
    Atom *event = io_event(runtime, arena, request);
#ifndef CETTA_IO_MUTATION_REPLAY_COMPLETION
    io_request_free(runtime, request);
#else
    request->next = runtime->requests;
    runtime->requests = request;
    io_ready_append(runtime, request);
#endif
    return event;
}

/* The turn that io_post_form gives: what has ended goes to its space.  An answer that is
 * refused there can still be read by its number; this turn has failed, and the others are
 * for the next. */
static Atom *io_deliver(CettaIoRuntime *runtime, Space *self, Arena *arena) {
    for (CettaIoRequest *request; runtime && (request = runtime->mail_head);) {
        Atom *event = io_event(runtime, arena, request);
        Atom *error = eval_space_put ? eval_space_put(self, arena, request->to, event) : NULL;
        io_ready_remove(runtime, request);
        if (error) {
            if (!request->event) {
                arena_init_detached(&request->kept);
                request->event = atom_deep_copy(&request->kept, event);
            }
            io_request_address(runtime, request, NULL);
            io_ready_append(runtime, request);
            io_post(runtime);
            return error;
        }
        io_request_unlink(runtime, request);
        io_request_free(runtime, request);
    }
    return atom_unit(arena);
}

static Atom *io_status(CettaIoRuntime *runtime, Arena *arena,
                       Atom *head, Atom **args, uint32_t nargs) {
    int64_t id;
    if (nargs!=1u || !io_nonnegative_int_arg(args[0],&id) || !id)
        return io_error(arena,head,args,nargs,"expected (io:status positive-id)");
    CettaIoRequest *request=io_request_known(runtime,(uint64_t)id);
    if (!request) return atom_expr2(arena,atom_symbol(arena,"io:unknown"),atom_int(arena,id));
    if (request->provider == IO_SIWC) {
        char *status = cetta_siwc_status(request->siwc);
        Atom *out = atom_expr2(arena, atom_symbol(arena, "siwc:progress"), atom_string(arena, status ? status : "{}"));
        free(status); return out;
    }
    if (request->provider != IO_HTTP) {
        io_pump(runtime);
#ifndef __EMSCRIPTEN__
        if (request->provider == IO_CWP || request->provider == IO_SPACE || request->provider == IO_NOTICE ||
            request->provider == IO_FILE || request->provider == IO_WS || request->provider == IO_TCP_DIRECT ||
            request->provider == IO_REFUSED || request->provider == IO_WHEN_READY)
            return atom_expr3(arena, atom_symbol(arena, "ipc:status"), atom_int(arena, id),
                atom_symbol(arena, request->ready ? "ready" : "waiting"));
        if (request->provider == IO_PROCESS)
            return request->ready ? io_process_result(arena, request)
                : atom_expr(arena, (Atom *[]){ atom_symbol(arena, "proc:running"),
                    atom_int(arena, request->process_status.pid),
                    atom_int(arena, (int64_t)request->process_status.elapsed_ms),
                    atom_string(arena, request->process_out),
                    atom_string(arena, request->process_err) }, 5);
#endif
        Atom *parts[] = {atom_symbol(arena, "timer:status"), atom_symbol(arena, request->ready ? "ready" : "waiting"),
            atom_int(arena, (int64_t)(io_now_ms() - request->timer_started))};
        return atom_expr(arena, parts, 3u);
    }
    CettaHttpProgress progress={0};
    bool available=false;
#if CETTA_BUILD_HTTP_PROVIDER_CURL
    available=cetta_http_worker_progress(runtime->worker,(uint64_t)id,&progress);
#endif
    if (!available && !request->ready)
        return io_error(arena,head,args,nargs,"HTTP progress is unavailable");
    return atom_expr(arena,(Atom *[]){atom_symbol(arena,"io:progress"),atom_int(arena,id),
        atom_symbol(arena,request->ready || progress.terminal?"ready":"waiting"),
        atom_int(arena,(int64_t)progress.elapsed_ms),
        atom_int(arena,(int64_t)(request->ready?request->response_len:progress.response_bytes)),
        atom_int(arena,(int64_t)progress.quiet_ms)},6u);
}

/* Whether SLEEPER waits for REQUEST.  One whose answer goes to a space, or will, concerns
 * who waits for these, or for its ID. */
static bool io_selected(const CettaIoSleeper *sleeper, const CettaIoRequest *request) {
    if (sleeper->mail) return request->to != NULL;
    if (sleeper->ids) {
        for (size_t i = 1; i < sleeper->ids->expr.len; ++i) {
            int64_t member;
            if (io_nonnegative_int_arg(sleeper->ids->expr.elems[i], &member) &&
                (uint64_t)member == request->id) return true;
        }
        return false;
    }
    return sleeper->selected ? request->id == sleeper->id : !request->to && !request->deciding;
}

#ifndef __EMSCRIPTEN__
static void io_sleeper_begin(CettaIoRuntime *runtime, CettaIoSleeper *sleeper) {
    if (sleeper->runtime || !cetta_outside_operation_active()) return;
    sleeper->runtime = runtime;
    sleeper->next = runtime->sleepers;
    runtime->sleepers = sleeper;
}

/* The watch falls to another sleeper when nobody has it. */
static void io_sleeper_end(CettaIoSleeper *sleeper) {
    CettaIoRuntime *runtime = sleeper->runtime;
    if (!runtime) return;
    CettaIoSleeper **link = &runtime->sleepers;
    while (*link != sleeper) link = &(*link)->next;
    *link = sleeper->next;
    if (!runtime->watcher && runtime->sleepers)
        cetta_outside_ring(&runtime->sleepers->bell);
}

/* A finished HTTP request is collected by its own ID: the general pump leaves
 * the others while any completion waits to be read. */
static void io_http_pump_for(CettaIoRuntime *runtime, const CettaIoSleeper *sleeper) {
    if (sleeper->mail) {
        for (CettaIoRequest *r = runtime->requests; r; r = r->next)
            if (r->to && !r->ready && r->provider == IO_HTTP) io_http_pump(runtime, r->id);
        return;
    }
    if (!sleeper->ids) {
        io_http_pump(runtime, sleeper->selected ? sleeper->id : 0u);
        return;
    }
    for (size_t i = 1; i < sleeper->ids->expr.len; ++i) {
        int64_t member;
        if (io_nonnegative_int_arg(sleeper->ids->expr.elems[i], &member) && member)
            io_http_pump(runtime, (uint64_t)member);
    }
}

/* What concerns SLEEPER is collected; where nobody watches, what concerns the
 * others too. */
static void io_sleeper_pump(CettaIoRuntime *runtime, const CettaIoSleeper *sleeper) {
    if (!runtime->watcher) {
        char wake[256];
        while (read(runtime->wakeup[0], wake, sizeof(wake)) > 0) {}
        for (CettaIoSleeper *s = runtime->sleepers; s; s = s->next)
            if (s != sleeper) io_http_pump_for(runtime, s);
    }
    io_http_pump_for(runtime, sleeper);
    io_pump(runtime);
}

/* SLEEPER, which saw BELL before it looked at time NOW, sleeps until something has
 * happened outside, or until DUE.  Why it cannot, or NULL. */
static const char *io_sleep(CettaIoRuntime *runtime, CettaIoSleeper *sleeper,
                            uint32_t bell, uint64_t now, uint64_t due) {
    io_sleeper_begin(runtime, sleeper);
    if (runtime->watcher) {
        for (CettaIoRequest *r = runtime->requests; r; r = r->next)
            if ((r->provider == IO_TIMER || r->interest) && !r->ready && r->timer_due < due &&
                io_selected(sleeper, r)) due = r->timer_due;
        uint64_t left = due > now ? due - now : 0;
        CettaOutsideWait outside = cetta_outside_wait_begin();
        cetta_outside_rest_for(&sleeper->bell, bell, left > INT_MAX ? INT_MAX : (int)left);
        cetta_outside_wait_end(&outside);
        return NULL;
    }
    size_t capacity = 1;
    for (CettaIoRequest *r = runtime->requests; r; r = r->next) {
        if (r->ready || r->ending) continue;
        if (r->ipc || r->provider == IO_FILE) ++capacity;
        else if (r->provider == IO_TCP_DIRECT) {
            if (r->direct_op == DIRECT_ACCEPT || r->direct_op == DIRECT_RECEIVE || r->direct_op == DIRECT_SEND)
                ++capacity;
            else if (r->direct_op == DIRECT_WATCH)
                capacity += r->direct_watch_count;
        }
    }
    for (CettaIoWsListener *l = runtime->listeners; l; l = l->next) ++capacity;
    struct pollfd *fds = calloc(capacity, sizeof(*fds));
    if (!fds) return "out of memory preparing socket wait";
    size_t n = 1; fds[0] = (struct pollfd){runtime->wakeup[0], POLLIN, 0};
    for (CettaIoRequest *r = runtime->requests; r; r = r->next) {
        if (r->ready || r->ending) continue;
        if ((r->provider == IO_TIMER || r->interest) && r->timer_due < due) due = r->timer_due;
        if (r->ipc) {
            fds[n++] = (struct pollfd){cetta_ipc_client_fd(r->ipc), cetta_ipc_client_events(r->ipc), 0};
            if (cetta_ipc_client_deadline(r->ipc) < due) due = cetta_ipc_client_deadline(r->ipc);
        }
        if (r->provider == IO_FILE) fds[n++] = (struct pollfd){r->file_fd, POLLIN, 0};
        if (r->provider == IO_TCP_DIRECT) {
            if (r->direct_op == DIRECT_ACCEPT || r->direct_op == DIRECT_RECEIVE) {
                CettaIoDirectSocket *s = io_direct_find(runtime, r->direct_id);
                if (s && s->fd >= 0) fds[n++] = (struct pollfd){s->fd, POLLIN, 0};
            } else if (r->direct_op == DIRECT_SEND) {
                CettaIoDirectSocket *s = io_direct_find(runtime, r->direct_id);
                if (s && s->fd >= 0) fds[n++] = (struct pollfd){s->fd, POLLOUT, 0};
                if (r->direct_deadline_ms && r->direct_deadline_ms < due) due = r->direct_deadline_ms;
            } else if (r->direct_op == DIRECT_WATCH) {
                for (size_t i = 0; i < r->direct_watch_count; ++i) {
                    CettaIoDirectSocket *s = io_direct_find(runtime, r->direct_watch[i].handle_id);
                    if (s && s->fd >= 0)
                        fds[n++] = (struct pollfd){s->fd, r->direct_watch[i].events, 0};
                }
            }
        }
    }
    /* Listeners accept while the program waits on anything. */
    for (CettaIoWsListener *l = runtime->listeners; l; l = l->next) {
        uint64_t resume = 0;
        int fd = cetta_ws_listener_fd(l->listener, &resume);
        if (fd >= 0) fds[n++] = (struct pollfd){fd, POLLIN, 0};
        else if (resume && resume < due) due = resume;
    }
    uint64_t remaining = due > now ? due - now : 0;
    int left = remaining > INT_MAX ? INT_MAX : (int)remaining;
    if (sleeper->runtime) {
        runtime->watcher = sleeper;
        atomic_store_explicit(&runtime->polling, 1u, memory_order_relaxed);
    }
    CettaOutsideWait outside = cetta_outside_wait_begin();
    int status = poll(fds, n, left);
    int error = errno; free(fds);
    if (sleeper->runtime) {
        atomic_store_explicit(&runtime->polling, 0u, memory_order_release);
        cetta_outside_wake(&runtime->polling);
    }
    cetta_outside_wait_end(&outside);
    runtime->watcher = NULL;
    return status < 0 && error != EINTR ? "native I/O wait failed" : NULL;
}
#endif

#ifndef __EMSCRIPTEN__
/* Whoever watches this program is told now and then that it waits, at PROGRESS, for
 * something before DUE. */
static void io_observe(CettaIoRuntime *runtime, const char *progress,
                       uint64_t *observation, uint64_t now, uint64_t *due) {
    if (now >= *observation) {
        cetta_proc_observe_wait(progress, ++runtime->observation_sequence);
        *observation = now + 30000;
    }
    if (*observation < *due) *due = *observation;
}

/* Whether an answer that has not come yet is one a rule waits for. */
static bool io_awaited(const CettaIoRuntime *runtime) {
    Arena scratch;
    arena_init_detached(&scratch);
    bool awaited = false;
    for (const CettaIoRequest *r = runtime->requests; r && !awaited; r = r->next)
        awaited = r->to && !r->ready && space_look_awaited(r->to, io_event_of(&scratch, r->id));
    arena_free(&scratch);
    return awaited;
}
#endif

bool cetta_io_addressed(const CettaIoRuntime *runtime) {
    return runtime && atomic_load_explicit(&runtime->addressed, memory_order_relaxed) != 0u;
}

void cetta_io_look(CettaIoRuntime *runtime) {
#ifndef __EMSCRIPTEN__
    const CettaIoSleeper sleeper = { .mail = true };
    io_sleeper_pump(runtime, &sleeper);
#endif
    io_post(runtime);
}

bool cetta_io_rest(CettaIoRuntime *runtime) {
#ifndef __EMSCRIPTEN__
    uint64_t observation = 0;
    bool observed = cetta_service_notify_open();
    __attribute__((cleanup(io_sleeper_end))) CettaIoSleeper sleeper = { .mail = true };
    while (!eval_native_interrupted()) {
        uint32_t bell = atomic_load_explicit(&sleeper.bell, memory_order_acquire);
        io_sleeper_pump(runtime, &sleeper);
        io_post(runtime);
        if (runtime->mail_head) return true;
        if (!io_awaited(runtime)) return false;
        uint64_t now = io_now_ms(), due = UINT64_MAX;
        if (observed) io_observe(runtime, "", &observation, now, &due);
        if (io_sleep(runtime, &sleeper, bell, now, due)) return false;
    }
#else
    (void)runtime;
#endif
    return false;
}

static Atom *io_wait(CettaIoRuntime *runtime, Arena *arena,
                     Atom *head, Atom **args, uint32_t nargs, bool readiness) {
    int64_t timeout, selected_id = 0;
    const char *progress = "";
    bool selected = nargs == 3u || (nargs == 2u && !io_text_arg(args[1]));
    Atom *ids = readiness && nargs >= 2 && args[0] && args[0]->kind == ATOM_EXPR &&
        args[0]->expr.len && atom_is_symbol(args[0]->expr.elems[0], "io:ids") ? args[0] : NULL;
    if (ids) {
        for (size_t i = 1; i < ids->expr.len; ++i) {
            int64_t id;
            if (!io_nonnegative_int_arg(ids->expr.elems[i], &id) || !id)
                return io_error(arena, head, args, nargs, "readiness IDs must be positive integers");
        }
    }
    if (nargs < 1u || nargs > 3u ||
        !io_nonnegative_int_arg(args[selected ? 1u : 0u], &timeout) ||
        (selected && !ids && (!io_nonnegative_int_arg(args[0], &selected_id) || !selected_id)))
        return io_error(arena, head, args, nargs, "expected timeout-ms or id timeout-ms, with optional progress path");
    if (nargs == 3u || (nargs == 2u && !selected)) {
        progress = io_text_arg(args[nargs - 1]);
        if (!progress) return io_error(arena, head, args, nargs, "progress path must be text");
    }
#ifndef __EMSCRIPTEN__
    if (!runtime) return io_error(arena, head, args, nargs, "I/O runtime is unavailable");
    if (ids && eval_outside_asked) {
        for (size_t i = 1; i < ids->expr.len; ++i) {
            int64_t id = 0;
            (void)io_nonnegative_int_arg(ids->expr.elems[i], &id);
            (void)io_request_known(runtime, (uint64_t)id);
        }
    }
    uint64_t deadline = io_now_ms() + (uint64_t)timeout, observation = 0;
    bool observed = progress[0] || cetta_service_notify_open();
    __attribute__((cleanup(io_sleeper_end))) CettaIoSleeper sleeper = {
        .selected = selected, .id = (uint64_t)selected_id, .ids = ids };
    for (;;) {
        if (eval_native_interrupted())
            return atom_expr(arena, (Atom *[]){ atom_symbol(arena, "io:idle") }, 1);
        uint32_t bell = atomic_load_explicit(&sleeper.bell, memory_order_acquire);
        io_sleeper_pump(runtime, &sleeper);
        CettaIoRequest *target = selected && !ids ? io_request_known(runtime, selected_id) : runtime->ready_head;
        if (ids) {
            while (target && !io_selected(&sleeper, target)) target = target->ready_next;
        }
        if ((selected && !ids && !target) || (target && target->ready && !target->ending) ||
            io_now_ms() >= deadline) {
            if (readiness) {
                if (selected && !ids && !target) return atom_expr2(arena, atom_symbol(arena, "io:unknown"), atom_int(arena, selected_id));
                size_t count = 0;
                for (CettaIoRequest *r = runtime->ready_head; r; r = r->ready_next)
                    if (io_selected(&sleeper, r)) ++count;
                if (!count) return atom_expr(arena, (Atom *[]){ atom_symbol(arena, "io:idle") }, 1);
                Atom **ready_ids = cetta_malloc(count * sizeof(*ready_ids)); size_t n = 0;
                for (CettaIoRequest *r = runtime->ready_head; r; r = r->ready_next) {
                    if (!io_selected(&sleeper, r)) continue;
                    io_request_told(runtime, r->id, r);
                    ready_ids[n++] = atom_int(arena, (int64_t)r->id);
                }
                Atom *result = atom_expr2(arena, atom_symbol(arena, "io:ready"), atom_expr(arena, ready_ids, count));
                free(ready_ids); return result;
            }
            return io_poll(runtime, arena, head, selected ? args : NULL, selected ? 1u : 0u);
        }
        uint64_t now = io_now_ms(), due = deadline;
        if (observed) io_observe(runtime, progress, &observation, now, &due);
        const char *failed = io_sleep(runtime, &sleeper, bell, now, due);
        if (failed) return io_error(arena, head, args, nargs, failed);
    }
#else
    (void)runtime; (void)selected_id; (void)progress;
    return io_error(arena, head, args, nargs, "blocking I/O wait requires a native host");
#endif
}

static Atom *io_signal(CettaIoRuntime *runtime, Arena *arena, Atom *head, Atom **args, uint32_t nargs) {
    int64_t id, number;
    if (nargs != 2 || !io_nonnegative_int_arg(args[0], &id) ||
        !io_nonnegative_int_arg(args[1], &number) || number > INT_MAX)
        return io_error(arena, head, args, nargs, "expected (io:signal process-id signal-number)");
#ifndef __EMSCRIPTEN__
    CettaIoRequest *r = io_request_known(runtime, id);
    if (!r || r->provider != IO_PROCESS || !cetta_proc_owner_signal(runtime->process_owner, r->id, (int)number))
        return io_error(arena, head, args, nargs, "process signal failed or process already ended");
    return atom_unit(arena);
#else
    (void)runtime;
    return io_error(arena, head, args, nargs, "process signals require a native host");
#endif
}

static void io_request_drop(CettaIoRuntime *runtime, CettaIoRequest *request) {
#ifndef __EMSCRIPTEN__
    io_watch_pause(runtime);
#endif
    if (request->ready) io_ready_remove(runtime, request);
    io_request_unlink(runtime, request);
    io_request_free(runtime, request);
}

/* REQUEST, which a transaction has ended, ends if that STANDS, and goes on otherwise. */
static void io_end_now(void *context, uint64_t id, Space *none, bool stands) {
    (void)none;
    CettaIoRuntime *runtime = context;
    CETTA_SCOPED_OUTSIDE_OPERATION(telling);
    cetta_io_turn_take(runtime);
    CettaIoRequest *request = io_request_find(runtime, id);
    if (request && stands) io_request_drop(runtime, request);
    else if (request && !--request->ending) io_request_on(runtime, request);
}

static Atom *io_unknown(Arena *arena, int64_t id) {
    return atom_expr2(arena, atom_symbol(arena, "io:unknown"), atom_int(arena, id));
}

/* The request ID if its answer goes to SPACE, as the program has it here, or has come there
 * and was refused; or if SPACE is NULL.  A transaction rests on that. */
static CettaIoRequest *io_request_to(CettaIoRuntime *runtime, uint64_t id, const Space *space) {
    CettaIoRequest *request = io_request_known(runtime, id);
    if (!request || !space) return request;
    Space *to = request->to;
    if (eval_put_off) (void)eval_put_off(io_address_now, runtime, id, &to);
    return (to ? to == space : request->event != NULL) ? request : NULL;
}

/* In which transaction REQUEST has begun, if that is within the outermost one that the
 * program is in HERE, or 0. */
static uint64_t io_request_since(const CettaIoRequest *request, uint64_t *here) {
    uint64_t outermost = 0u;
    *here = eval_transaction_number ? eval_transaction_number(&outermost) : 0u;
    return *here && request->begun_around == outermost ? request->begun_in : 0u;
}

/* (io:cancel ID), or (io:cancel ID SPACE) where the answer goes to SPACE: the request ends
 * now, if it has begun in the transaction that the program is in, or if there is none.
 * Otherwise it ends with that, or it is unknown there, and io_retract follows. */
static Atom *io_cancel(CettaIoRuntime *runtime, Space *self, Arena *arena,
                       Atom *head, Atom **args, uint32_t nargs) {
    int64_t signed_id;
    if ((nargs != 1u && nargs != 2u) || !io_nonnegative_int_arg(args[0], &signed_id) ||
        signed_id == 0)
        return io_error(arena, head, args, nargs,
                        "expected a positive request ID");
    Space *to = nargs == 2u ? io_space_arg(runtime, self, arena, args[1]) : NULL;
    if (nargs == 2u && !to)
        return io_error(arena, head, args, nargs, "expected a space that can be written");
    cetta_io_turn_take(runtime);
    CettaIoRequest *request = io_request_to(runtime, (uint64_t)signed_id, to);
    uint64_t here;
    if (request && io_request_since(request, &here) < here)
        return atom_expr(arena, (Atom *[]){ atom_symbol(arena, "io:undecided") }, 1u);
    if (request) {
        io_request_drop(runtime, request);
        return atom_unit(arena);
    }
    return to ? io_unknown(arena, signed_id)
              : io_error(arena, head, args, nargs,
                         "unknown or already-consumed request ID");
}

/* The other half: the request ends if the transaction stands.  The answer of one that has
 * ended is taken from SPACE again; if somebody has already taken it, (io:unknown ID). */
static Atom *io_retract(CettaIoRuntime *runtime, Space *self, Arena *arena,
                        Atom *head, Atom **args, uint32_t nargs) {
    int64_t id;
    if ((nargs != 1u && nargs != 2u) || !io_nonnegative_int_arg(args[0], &id) || !id)
        return io_error(arena, head, args, nargs, "expected a positive request ID");
    Space *to = nargs == 2u ? io_space_arg(runtime, self, arena, args[1]) : NULL;
    if (nargs == 2u && !to)
        return io_error(arena, head, args, nargs, "expected a space that can be written");
    {
        CETTA_SCOPED_OUTSIDE_OPERATION(retracting);
        cetta_io_turn_take(runtime);
        CettaIoRequest *request = io_request_to(runtime, (uint64_t)id, to);
        if (request) {
            uint64_t here, since = io_request_since(request, &here);
            if (!eval_once_committed ||
                !eval_once_committed(io_end_now, io_turn(runtime), runtime, request->id, NULL,
                                     since)) {
                io_request_drop(runtime, request);
                return atom_unit(arena);
            }
            if (request->ready) {
                io_ready_remove(runtime, request);
                request->ready = true;
            }
            request->ending++;
            return atom_unit(arena);
        }
    }
    if (!to)
        return io_error(arena, head, args, nargs,
                        "unknown or already-consumed request ID");
    Atom *error = NULL;
    if (eval_space_take &&
        eval_space_take(self, arena, to, io_event_of(arena, (uint64_t)id), &error))
        return atom_unit(arena);
    return error ? error : io_unknown(arena, id);
}

/* The first half of (io:forward ID SPACE): nobody has read the answer yet, nor does
 * anybody get it until it is decided where it goes.  If somebody has, (io:unknown ID). */
static Atom *io_forward(CettaIoRuntime *runtime, Space *self, Arena *arena,
                        Atom *head, Atom **args, uint32_t nargs) {
    int64_t id;
    if (nargs != 2u || !io_nonnegative_int_arg(args[0], &id) || !id)
        return io_error(arena, head, args, nargs, "expected (io:forward positive-id space)");
    Space *to = io_space_arg(runtime, self, arena, args[1]);
    if (!to)
        return io_error(arena, head, args, nargs, "expected a space that can be written");
    cetta_io_turn_take(runtime);
    CettaIoRequest *request = io_request_to(runtime, (uint64_t)id, NULL);
    if (!request)
        return io_unknown(arena, id);
    bool ready = request->ready;
    if (ready) io_ready_remove(runtime, request);
    request->ready = ready;
    request->deciding++;
    if (!io_request_held(runtime, request, false)) {
        io_request_address(runtime, request, to);
        io_request_decided(runtime, request);
    }
    return atom_unit(arena);
}

void cetta_io_forget(CettaIoRuntime *runtime, uint64_t id) {
    CettaIoRequest *request = runtime ? io_request_find(runtime, id) : NULL;
    if (request)
        io_request_drop(runtime, request);
}

void cetta_io_turn_take(CettaIoRuntime *runtime) {
#ifndef __EMSCRIPTEN__
    if (runtime) cetta_turn_take(&runtime->turn);
#else
    (void)runtime;
#endif
}

Atom *cetta_io_dispatch(CettaIoRuntime *runtime, Space *space, Arena *arena,
                        Atom *head, Atom **args, uint32_t nargs) {
    if (!arena || !head || head->kind != ATOM_SYMBOL) return NULL;
    SymbolId id = atom_symbol_current_id(head);
    if (id == g_builtin_syms.lib_io_capabilities)
        return io_capabilities(runtime, arena, head, args, nargs);
    if (id == g_builtin_syms.lib_io_submit)
        return io_submit(runtime, space, arena, head, args, nargs);
    if (id == g_builtin_syms.lib_io_poll)
        return io_poll(runtime, arena, head, args, nargs);
    if (id == g_builtin_syms.lib_io_status)
        return io_status(runtime, arena, head, args, nargs);
    if (id == g_builtin_syms.lib_io_http_head)
        return io_http_head(runtime, arena, head, args, nargs);
    if (id == g_builtin_syms.lib_io_http_read)
        return io_http_read(runtime, arena, head, args, nargs);
    if (id == g_builtin_syms.lib_io_wait)
        return io_wait(runtime, arena, head, args, nargs, false);
    if (id == g_builtin_syms.lib_io_wait_ready)
        return io_wait(runtime, arena, head, args, nargs, true);
    if (id == g_builtin_syms.lib_io_cancel)
        return io_cancel(runtime, space, arena, head, args, nargs);
    if (id == g_builtin_syms.lib_io_address)
        return io_address(runtime, space, arena, head, args, nargs);
    if (id == g_builtin_syms.lib_io_retract)
        return io_retract(runtime, space, arena, head, args, nargs);
    if (id == g_builtin_syms.lib_io_forward)
        return io_forward(runtime, space, arena, head, args, nargs);
    if (id == g_builtin_syms.lib_io_deliver)
        return io_deliver(runtime, space, arena);
    if (id == g_builtin_syms.lib_io_signal)
        return io_signal(runtime, arena, head, args, nargs);
    return NULL;
}
