#ifndef CETTA_WS_H
#define CETTA_WS_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* WebSocket connections for the io runtime (RFC 6455): client connections
 * over libcurl's connect-only WebSockets, and server connections that a
 * listener accepts on a plain TCP socket.  Native bytes only: no arena atoms
 * or evaluator callbacks cross this API.  Each connection has one thread that
 * owns its transport, reads complete text messages into a queue, writes
 * queued text frames in order, and writes one byte to the runtime's wakeup
 * descriptor whenever its state, queue or send count changes.
 *
 * Reading stops while the queue holds max_message_bytes or more, so a peer
 * that sends faster than the evaluator consumes is held back by TCP flow
 * control instead of by unbounded memory.  A message longer than
 * max_message_bytes closes the connection with code 1009, a binary message
 * with 1003, text that is not UTF-8 with 1007. */
typedef struct CettaWsConnection CettaWsConnection;

typedef enum { CETTA_WS_CONNECTING, CETTA_WS_OPEN, CETTA_WS_CLOSED } CettaWsState;

typedef struct {
    /* The close code received from the peer, or sent by this side; 1006 when
     * the connection ended without a close frame. */
    int code;
    char reason[124];
    /* A CURLcode (or matching numeric code on direct POSIX transport) when a
     * client's transport failed, else 0.  os_errno carries a positive POSIX
     * errno when available, gai_errno carries a non-zero getaddrinfo EAI_*
     * error code when direct POSIX DNS resolution failed, and os_detail carries
     * curl's error buffer, gai_strerror, or strerror. */
    int transport_code;
    char transport_message[160];
    int os_errno;
    int gai_errno;
    char os_detail[256];
} CettaWsClosed;

typedef struct {
    uint32_t ping_interval_ms;     /* 0 = disabled (default) */
    uint32_t ping_timeout_ms;      /* 0 = no pong deadline (default) */
    uint32_t close_timeout_ms;     /* used when has_close_timeout && !close_timeout_unbounded */
    bool has_close_timeout;        /* false = stock 5000ms close wait default */
    bool close_timeout_unbounded;  /* true = wait for peer Close/EOF without deadline */
    bool accept_binary;            /* false = stock 1003 refusal; true = accept binary frames */
    const char *const *credential_guards; /* retained host secrets to guard against reflection */
    size_t credential_guard_count;        /* at most 16 */
} CettaWsOptions;

/* Starts connecting.  NULL when the provider is unavailable or out of memory.
 * A ca_file names the only certificates TLS trusts, in place of the default
 * store; NULL keeps the default.  headers[0..header_count) are preformatted
 * HTTP header lines added to the opening WebSocket upgrade request. */
CettaWsConnection *cetta_ws_open(const char *url, uint32_t connect_timeout_ms,
                                 size_t max_message_bytes, const char *ca_file,
                                 const char *const *headers, size_t header_count,
                                 int wakeup_fd);
CettaWsConnection *cetta_ws_open_ex(const char *url, uint32_t connect_timeout_ms,
                                    size_t max_message_bytes, const char *ca_file,
                                    const char *const *headers, size_t header_count,
                                    const CettaWsOptions *options, int wakeup_fd);
typedef enum {
    CETTA_TCP_PIECES = 0,
    CETTA_TCP_LINES = 1,
    CETTA_TCP_FRAMES_BE32 = 2,
    CETTA_TCP_BYTES = 3
} CettaTcpFraming;

typedef enum {
    CETTA_TCP_SHUT_RD = 1,
    CETTA_TCP_SHUT_WR = 2,
    CETTA_TCP_SHUT_RDWR = 3
} CettaTcpShutdownHow;

typedef enum {
    CETTA_TCP_SEND_PENDING = 0,
    CETTA_TCP_SEND_SENT = 1,
    CETTA_TCP_SEND_TIMED_OUT = 2,
    CETTA_TCP_SEND_WRITE_SHUT = 3
} CettaTcpSendStatus;

enum {
    CETTA_TCP_OPT_NO_PROXY = 1u << 0,
    CETTA_TCP_OPT_POSIX    = 1u << 1,
    CETTA_TCP_OPT_DIRECT   = 1u << 2
};

typedef enum {
    CETTA_TCP_FAMILY_UNSPEC = 0,
    CETTA_TCP_FAMILY_IPV4 = 1,
    CETTA_TCP_FAMILY_IPV6 = 2
} CettaTcpFamily;

/* A raw TCP client connection, tcp://host:port, or one over TLS,
 * tls://host:port, through libcurl's connect-only mode, or a direct POSIX
 * getaddrinfo/socket/connect stream for plain tcp:// when CETTA_TCP_OPT_POSIX
 * is set.  With CETTA_TCP_OPT_DIRECT (with CETTA_TCP_OPT_POSIX and
 * CETTA_TCP_BYTES), the async connect worker resolves and connects then hands
 * the non-blocking socket descriptor off via cetta_tcp_take_handoff_fd() and
 * exits so the evaluator owns direct kernel syscalls and poll(2) readiness. */
CettaWsConnection *cetta_tcp_open(const char *url, uint32_t connect_timeout_ms,
                                  size_t max_bytes, CettaTcpFraming framing,
                                  const char *ca_file, unsigned options, int wakeup_fd);
/* Direct POSIX getaddrinfo/socket/connect stream from raw host/port without URL
 * parsing.  host == NULL passes NULL to getaddrinfo(3) without AI_PASSIVE
 * (matching CPython socket.create_connection((None, port))).  Empty "" and
 * literal host bytes are passed verbatim. */
CettaWsConnection *cetta_tcp_open_host_port(const char *host, uint16_t port,
                                            CettaTcpFamily family,
                                            uint32_t connect_timeout_ms,
                                            size_t max_bytes, CettaTcpFraming framing,
                                            unsigned options, int wakeup_fd);
int cetta_tcp_take_handoff_fd(CettaWsConnection *connection);
bool cetta_tcp_valid_posix_url(const char *url);
CettaWsState cetta_ws_state(CettaWsConnection *connection, CettaWsClosed *closed);
/* Removes the oldest received message; the caller frees *text. */
bool cetta_ws_take(CettaWsConnection *connection, char **text, size_t *length);
bool cetta_ws_take_ex(CettaWsConnection *connection, char **text, size_t *length, bool *is_binary);
/* Removes up to max_bytes from the front of the inbox in raw-bytes mode; any
 * unread tail bytes of the front chunk remain at the front in FIFO order. */
bool cetta_ws_take_bytes(CettaWsConnection *connection, size_t max_bytes,
                         char **bytes, size_t *length);
/* Returns a taken message to the front of the queue, as when the request
 * it was assigned to is cancelled; the connection takes ownership of text. */
void cetta_ws_untake(CettaWsConnection *connection, char *text, size_t length);
void cetta_ws_untake_ex(CettaWsConnection *connection, char *text, size_t length, bool is_binary);
/* Requests shutdown(fd, SHUT_RD|SHUT_WR|SHUT_RDWR) on a raw TCP connection. */
bool cetta_tcp_shutdown(CettaWsConnection *connection, CettaTcpShutdownHow how);
bool cetta_tcp_shutdown_done(CettaWsConnection *connection, CettaTcpShutdownHow how);
/* Queues one text frame and returns its position in the send order, or 0
 * when the connection is closed or memory is exhausted. */
uint64_t cetta_ws_send(CettaWsConnection *connection, const char *text, size_t length);
/* Queues one binary frame (RFC 6455 opcode 0x2) and returns its send-order position. */
uint64_t cetta_ws_send_binary(CettaWsConnection *connection, const char *bytes, size_t length);
/* Queues one RFC 6455 Ping control frame (payload at most 125 bytes) and
 * returns its position in the send order, or 0 on refusal/closed/OOM. */
uint64_t cetta_ws_ping(CettaWsConnection *connection, const char *payload, size_t length);
/* Queues a raw TCP send with an optional positive timeout in milliseconds
 * (0 means no deadline).  Returns its send-order position, or 0 on refusal/OOM. */
uint64_t cetta_tcp_send(CettaWsConnection *connection, const char *bytes,
                        size_t length, uint32_t timeout_ms);
/* Inspects or consumes the completion state of a raw TCP send by position. */
CettaTcpSendStatus cetta_tcp_send_status(CettaWsConnection *connection,
                                         uint64_t position, size_t *bytes_sent);
CettaTcpSendStatus cetta_tcp_send_take_outcome(CettaWsConnection *connection,
                                               uint64_t position, size_t *bytes_sent);
/* Synchronously cancels any unsent tail of a queued raw TCP send before
 * returning, guaranteeing no further bytes of that send will be written. */
void cetta_tcp_cancel_send(CettaWsConnection *connection, uint64_t position);
/* Whether the frame at this position has been written. */
bool cetta_ws_sent(CettaWsConnection *connection, uint64_t position);
/* Sends a close frame once queued frames are written, then waits up to five
 * seconds for the peer's. */
void cetta_ws_close(CettaWsConnection *connection, int code, const char *reason);
/* Drops the caller's reference; an open connection is closed with 1001.  The
 * connection writes nothing to the wakeup descriptor afterwards, so the
 * runtime may close it. */
void cetta_ws_release(CettaWsConnection *connection);

/* A listener accepts TCP connections when the evaluator pumps it, and each
 * accepted connection's thread answers the opening handshake (RFC 6455
 * section 4.2) before it serves frames as above.  A server connection also
 * holds the client to the protocol: frames masked, reserved bits clear,
 * known opcodes, control frames whole and at most 125 bytes, continuation
 * frames only inside a message, valid close codes; a violation closes it
 * with 1002.  When nothing has arrived for idle_ms it sends a ping, and when
 * nothing has arrived for twice that it ends the connection (code 1006); the
 * handshake must complete within idle_ms.  idle_ms 0 means neither.  While
 * max_connections are live, the listener accepts nobody: further clients wait
 * in the kernel's queue until a connection ends. */
typedef struct CettaWsListener CettaWsListener;

/* Binds host and port (0 picks a free port) and listens.  NULL with a
 * description of the failure in error. */
CettaWsListener *cetta_ws_listen(const char *host, unsigned port, size_t max_message_bytes,
                                 unsigned max_connections, uint32_t idle_ms, int wakeup_fd,
                                 char *error, size_t error_size);
unsigned cetta_ws_listener_port(const CettaWsListener *listener);
/* The descriptor that becomes readable when a client is waiting, or -1
 * while the connections are at their limit (one that ends frees its place
 * before it wakes the runtime) or while accepting is paused, for lack of
 * descriptors, until *resume_ms on the monotonic clock. */
int cetta_ws_listener_fd(const CettaWsListener *listener, uint64_t *resume_ms);
/* Accepts waiting clients and collects finished handshakes.  Like the other
 * listener functions, only for the evaluator's thread. */
void cetta_ws_listener_pump(CettaWsListener *listener);
/* The connection whose handshake completed first among those not yet
 * taken, or NULL. */
CettaWsConnection *cetta_ws_listener_take(CettaWsListener *listener);
/* Returns a taken connection to the front, as when the request it was
 * assigned to is cancelled. */
void cetta_ws_listener_untake(CettaWsListener *listener, CettaWsConnection *connection);
/* Stops listening; connections not taken are released. */
void cetta_ws_listener_free(CettaWsListener *listener);

/* What a server connection's client sent in its opening handshake: the
 * request target, the peer's address and port, and the header fields in
 * order, names in lowercase.  NULL for a client connection. */
typedef struct {
    const char *target;
    const char *peer;
    size_t field_count;
    const char *const *names;
    const char *const *values;
} CettaWsRequest;
const CettaWsRequest *cetta_ws_request(CettaWsConnection *connection);

#endif
