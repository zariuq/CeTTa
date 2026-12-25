; The Prime spelling of lib/io.metta, maintained separately from
; the HE source, which follows HE's function rule.
(scope:profile lexical-fresh per-call reference)

; Portable, nonblocking host-I/O boundary.
;
; A provider may finish work between evaluator turns, but terminal completion
; enters MeTTa only through io:poll or the native blocking io:wait or, where the
; request names a space, as an atom of that space (docs/waiting.txt). The opt-in
; native io:http-read exposes inert provisional text without consuming that
; completion. Requests receive host-assigned correlation IDs; each completion
; is observed at most once.

(: io:capabilities (-> Expression))
(: io:submit (-> %Undefined% Expression))
(: io:submit (-> %Undefined% SpaceType Expression))
(: io:poll (-> Expression))
(: io:poll (-> Number Expression))
(: io:status (-> Number Expression))
(: io:http-read (-> Number Number Number Expression))
(: io:wait (-> Number Expression))
; The two-argument spelling is id/timeout or timeout/progress-path. One
; declaration describes both shapes; the native call validates the values.
(: io:wait (-> Number %Undefined% Expression))
(: io:wait (-> Number Number String Expression))
(: io:wait-ready (-> Number Expression))
(: io:wait-ready (-> %Undefined% Number Expression))
(: io:cancel (-> Number Expression))
(: io:cancel (-> Number SpaceType Expression))
(: io:forward (-> Number SpaceType Expression))
(: io:signal (-> Number Number Expression))


; The body is text or (http:multipart PART ...), each PART (http:field NAME
; VALUE), VALUE text or an integer, or (http:file NAME PATH [FILENAME
; [TYPE]]): a multipart/form-data body, a file read as it is sent.  After
; follow-redirects come (http:timeouts ...) and (http:save PATH), each at
; most once, in either order.
(: http:request (-> Atom Atom Expression %Undefined% Number Number Atom))
(: http:request (-> Atom Atom Expression %Undefined% Number Number Bool Atom))
(: http:request (-> Atom Atom Expression %Undefined% Number Number Bool Atom Atom))
(: http:request (-> Atom Atom Expression %Undefined% Number Number Bool Atom Atom Atom))
(: http:timeouts (-> Number Number Number Atom))
(: http:header (-> String String Atom))
; Host-authorized scoped credential header (accepted by both http:request and
; ws:connect (headers (...))):
; (http:credential ALIAS) or (http:credential ALIAS HEADER PUBLIC-PREFIX).
; Authorized strictly by process-environment CETTA_IO_AUTH_<ALIAS>_HEADER,
; CETTA_IO_AUTH_<ALIAS>_ENV, optional CETTA_IO_AUTH_<ALIAS>_PREFIX (default ""),
; optional CETTA_IO_AUTH_<ALIAS>_TRIM (none|python, default none; python trims
; ASCII and Unicode whitespace identically to crypto:env-trimmed-nonempty?
; before validation and reflection guarding), and one or more explicit trailing-
; slash scopes in CETTA_IO_AUTH_<ALIAS>_URL_PREFIX and/or whitespace-separated
; CETTA_IO_AUTH_<ALIAS>_URL_PREFIXES. For ws:connect, ws:// matches ws:// or
; http:// scopes and wss:// matches wss:// or https:// scopes on the exact same
; origin and path prefix (never downgrading TLS); http:request matches only
; http:// or https:// scopes of the same scheme. The 3-argument form verifies
; that HEADER matches the configured header name (case-insensitively) and
; PUBLIC-PREFIX matches the configured prefix exactly. Never follows redirects
; and guards responses, headers, incremental reads, saved bodies, WebSocket
; handshakes, close reasons, and returned frames against credential reflection.
(: http:credential (-> String Atom))
(: http:credential (-> String String String Atom))
; Host-authorized scoped credential URL for path-segment secrets:
; (http:credential-url ALIAS PUBLIC-SUFFIX) or
; (http:credential-url ALIAS PUBLIC-PREFIX PUBLIC-SUFFIX).
; Authorized strictly by process-environment CETTA_IO_AUTH_<ALIAS>_URL_CREDENTIAL=path-segment,
; CETTA_IO_AUTH_<ALIAS>_URL_PREFIX, CETTA_IO_AUTH_<ALIAS>_ENV, optional
; CETTA_IO_AUTH_<ALIAS>_URL_SUFFIX_PREFIX (default "/"), and optional
; CETTA_IO_AUTH_<ALIAS>_URL_TRIM (none|python, default none; python trims ASCII
; and Unicode whitespace identically to crypto:env-trimmed-nonempty? before
; validation and reflection guarding). Never follows redirects and guards
; responses, headers, incremental reads, and saved bodies against credential
; reflection.
(: http:credential-url (-> String String Atom))
(: http:credential-url (-> String String String Atom))
(: http:field (-> String %Undefined% Atom))
(: http:file (-> String String Atom))
(: http:file (-> String String String Atom))
(: http:file (-> String String String String Atom))
; (http:save PATH) writes a 2xx response's body, any bytes, to a new file
; beside PATH, which takes PATH only when the transfer completes; the answer
; is (http:saved STATUS HEADERS PATH BYTES), HEADERS the response's
; (http:header NAME VALUE) fields.  A response of another status answers as
; without the option, and leaves PATH as it was.
(: http:save (-> String Atom))
(: http:saved (-> Number Expression String Number Atom))
; (http:binary) opts into raw in-memory bytes (including embedded NUL) for a
; response body without changing request routing or credential reflection
; checks; the answer is (http:bytes-response STATUS BYTES).
(: http:binary (-> Atom))
(: http:bytes-response (-> Number String Atom))
(: http:response (-> Number String Atom))
(: http:chunk (-> Number String Atom Atom))
; Add retry-after after the three http:timeouts values to request metadata.
; The response carries Retry-After seconds, or -1 when the header is absent.
; Requests without that option retain the ordinary http:response shape.
(: http:response-with-metadata (-> Number String Atom Atom))
(: http:retry-after (-> Number Atom))

; Native outcomes cross as completed data. The shared value-handoff spelling
; prevents type alternatives from re-executing an effect in PeTTa.
(: __cetta_lib_io_capabilities (-> Atom Atom))
(: __cetta_lib_io_submit (-> Atom Atom))
(: __cetta_lib_io_submit (-> Atom Atom Atom))
(: __cetta_lib_io_poll (-> Atom Atom))
(: __cetta_lib_io_status (-> Atom Atom))
(: __cetta_lib_io_http_read (-> Atom Atom Atom Atom))
(: __cetta_lib_io_http_head (-> Atom Atom))
(: __cetta_lib_io_wait (-> Atom Atom))
(: __cetta_lib_io_wait (-> Atom Atom Atom))
(: __cetta_lib_io_wait (-> Atom Atom Atom Atom))
(: __cetta_lib_io_wait_ready (-> Atom Atom))
(: __cetta_lib_io_wait_ready (-> Atom Atom Atom))
(: __cetta_lib_io_cancel (-> Atom Atom))
(: __cetta_lib_io_cancel (-> Atom Atom Atom))
(: __cetta_lib_io_address (-> Atom Atom Atom))
(: __cetta_lib_io_retract (-> Atom Atom))
(: __cetta_lib_io_retract (-> Atom Atom Atom))
(: __cetta_lib_io_forward (-> Atom Atom Atom))
(: __cetta_lib_io_signal (-> Atom Atom Atom))

(= (io:capabilities)
   (function (chain (eval (__cetta_lib_io_capabilities ())) $result (return $result)){$result}))

(= (io:submit $request)
   (function (chain (eval (__cetta_lib_io_submit $request)) $result (return $result)){$result}))
; Where a space is named for the answer, what is done outside and what is done in the program
; are two calls: a transaction that starts again does the second again, and not the first.
(= (io:submit $request $space)
   (function (case (__cetta_lib_io_submit $request $space)
     (((io:pending $id)
       (chain (eval (__cetta_lib_io_address (io:pending $id) $space)) $told (return (io:pending $id))))
      ($other (return $other)))){$id $told $other}))

(= (io:poll)
   (function (chain (eval (__cetta_lib_io_poll ())) $result (return $result)){$result}))

; Owned polling leaves every other request's completion queued. A consumed or
; cancelled ID answers io:unknown; an existing unfinished request answers idle.
(= (io:poll $id)
   (function (chain (eval (__cetta_lib_io_poll $id)) $result (return $result)){$result}))

; Non-consuming metadata. Byte activity is not a completed provider answer.
(= (io:status $id)
   (function (chain (eval (__cetta_lib_io_status $id)) $result (return $result)){$result}))

; Opt-in, owned and non-consuming native response text. NEXT is a raw byte
; offset and TEXT contains only complete UTF-8 scalars:
; (http:chunk NEXT TEXT waiting|complete|failed).
; This provisional data never authorizes evaluation or replaces io:poll's
; complete response validation.
(= (io:http-read $id $offset $max-bytes)
   (function (chain (eval (__cetta_lib_io_http_read $id $offset $max-bytes)) $result (return $result)){$result}))

; Non-consuming response headers after they are established: (http:head
; STATUS ((http:header NAME VALUE) ...)), or (http:head-waiting). This is
; transport metadata, never evidence that a response body is complete.
(= (io:http-head $id)
   (function (chain (eval (__cetta_lib_io_http_head $id)) $result (return $result)){$result}))

; What a transaction has begun itself it ends at once.  Any other request ends when the
; transaction is committed, and goes on if it fails.
(= (io:cancel $id)
   (function (case (__cetta_lib_io_cancel $id)
     ((() (return ()))
      ($later (chain (eval (__cetta_lib_io_retract $id)) $told (return $told))))){$later $told}))
; An answer that has come is taken from the space again, if nobody has taken it yet.
(= (io:cancel $id $space)
   (function (case (__cetta_lib_io_cancel $id $space)
     ((() (return ()))
      ($later (chain (eval (__cetta_lib_io_retract $id $space)) $told (return $told))))){$later $told}))
(= (io:forward $id $space)
   (function (case (__cetta_lib_io_forward $id $space)
     ((() (chain (eval (__cetta_lib_io_address $id $space)) $told (return $told)))
      ($unknown (return $unknown)))){$told $unknown}))

; A signal leaves the completion observable. Cancel instead consumes the
; handle and stops its process group. Timers and processes work without HTTP.
(= (io:signal $id $signal)
   (function (chain (eval (__cetta_lib_io_signal $id $signal)) $result (return $result)){$result}))

; Native provider data, not a program to evaluate on the worker thread:
; (timer:after milliseconds)
; (proc:request argv cwd env timeout-ms stdout-file stderr-file)
; ENV is as for proc:run: an explicit list, inherit, or (inherit OVERRIDES).
; On Linux a request submitted from the main thread has its child killed when
; the engine ends, as proc:run's is.
; Process timeout 0 means no deadline. Output files remain after completion.
; Status is (proc:running pid elapsed-ms stdout-file stderr-file), then
; (proc:finished pid exited|signaled|timed-out|failed code stdout-file stderr-file).
; Timer completion is (timer:fired elapsed-ms).
;
; WebSocket client connections, each operation one request:
; (ws:connect url connect-timeout-ms max-message-bytes) opens a ws:// or wss://
; connection, named by this request's ID, and completes (ws:connected CONN);
; (ws:receive CONN) completes with the next text message, (ws:message CONN TEXT),
; or (ws:binary CONN BYTES) for binary frames when opened with (binary accept);
; (ws:send CONN TEXT) and (ws:send-binary CONN BYTES) complete (ws:sent CONN)
; once the frame is written;
; (ws:ping CONN [PAYLOAD]) writes an RFC 6455 Ping frame (payload at most 125
; bytes) and completes (ws:ping-sent CONN) once the frame is written;
; (ws:close CONN CODE REASON) completes (ws:closed CONN CODE REASON) and releases
; the connection, also after the peer closed. An operation on a closed
; connection completes (ws:closed CONN CODE REASON), or (ws:failed CONN
; CURLCODE TEXT) after a transport failure. Messages wait in order until
; received; while max-message-bytes of them wait, the connection reads nothing
; more. A longer message closes the connection with 1009, a binary one with
; 1003 unless (binary accept) was opted into, text that is not UTF-8 with 1007.
;
; WebSocket listeners, each operation one request:
; (ws:listen host port max-message-bytes max-connections idle-ms) listens (port 0
; picks a free one) and completes (ws:listening LISTENER PORT), the listener named
; by this request's ID, or (ws:listen-failed LISTENER TEXT). (ws:accept LISTENER)
; completes (ws:accepted CONN TARGET PEER ((NAME VALUE) ...)) with a connection,
; named by this request's ID, whose client finished the opening handshake: the
; request target, the client's address and port, and its header fields, names
; in lowercase. The connection takes ws:receive, ws:send and ws:close as above.
; A cancelled accept leaves its connection to the next one. (ws:stop LISTENER)
; stops listening and completes (ws:stopped LISTENER), as do the accepts still
; waiting; accepted connections stay open. A client's frames must be masked and
; keep to the protocol, or the connection closes with 1002. When nothing has
; arrived for idle-ms a connection sends a ping, and when nothing has arrived
; for twice that it ends (ws:closed CONN 1006 TEXT); the handshake must also
; finish within idle-ms. idle-ms 0 means neither. While max-connections are
; open, further clients wait for one to end. TLS belongs in a proxy in front.
;
; TCP client connections, each operation one request:
; (tcp:connect url connect-timeout-ms max-bytes lines|pieces|frames-be32|bytes)
; opens a raw tcp://host:port connection, tls://host:port over TLS, or
; unix:///absolute/path local connection, named by this request's ID, and
; completes (tcp:connected CONN). With lines or pieces, (tcp:receive CONN)
; completes with (tcp:received CONN TEXT): with lines, the next line without
; its LF or CRLF; with pieces, the text that has arrived, never splitting a
; character. Bytes that are not UTF-8 read as U+FFFD. (tcp:send CONN TEXT)
; completes (tcp:sent CONN) once the text is written; it adds no line ending.
; With frames-be32, each (tcp:send CONN BYTES) writes a 4-byte unsigned
; big-endian byte length followed by the raw rank-one U8 tensor payload, and
; (tcp:receive CONN) completes with (tcp:received CONN BYTES) once the full
; 4-byte length header and payload arrive without UTF-8 replacement; a frame
; longer than max-bytes ends the connection with a reason, and peer EOF with a
; partial header or payload ends it with "truncated frame" without delivering
; incomplete bytes. With bytes, (tcp:send CONN BYTES [TIMEOUT-MS]) writes a raw
; rank-one U8 tensor without framing or UTF-8 conversion; an optional positive
; TIMEOUT-MS sets an owned send deadline on the worker thread so an unexpired
; send completes (tcp:sent CONN) and a backpressured send that reaches its
; deadline drops its unsent tail immediately and completes
; (tcp:timed-out CONN SENT-BYTES) with the connection still open and owned
; (note: on TLS streams, cancelling or timing out a partial write leaves TLS
; record state unsuitable for further writes on that session).
; (tcp:receive CONN [MAX-BYTES]) completes with (tcp:received CONN BYTES) of up
; to MAX-BYTES (defaulting to the connection's max-bytes) raw bytes without
; UTF-8 replacement, leaving unread tail bytes queued in order. Cancelling a
; pending receive with io:cancel keeps the connection open and preserves unread
; bytes; cancelling a pending tcp:send with io:cancel synchronously drops its
; unsent tail before returning so no further bytes of that send are written.
; (tcp:shutdown CONN rd|wr|rdwr) shuts down the read half, write half, or both
; halves of an owned TCP connection, waking any pending receive or unsent write
; promptly, and completes (tcp:shut-down CONN) while leaving the connection
; owned until (tcp:close CONN).
; (tcp:close CONN) completes (tcp:closed CONN REASON) once queued output is
; written and releases the connection, also after the peer closed. When the
; peer ends a lines/pieces stream, the text left over arrives as a last item,
; and further operations complete (tcp:closed CONN ""). A line longer than
; max-bytes ends the connection with a reason; a transport failure completes
; (tcp:failed CONN CURLCODE TEXT), or (tcp:failed CONN CURLCODE TEXT
; (tcp:os-error ERRNO DETAIL)) / (tcp:failed CONN CURLCODE TEXT
; (tcp:gai-error EAI-CODE DETAIL)) when opened with (error-detail structured)
; (ERRNO is 0 when libcurl has no POSIX errno evidence, e.g. DNS/TLS/timeout;
; (transport posix) emits (tcp:gai-error EAI-CODE DETAIL) on getaddrinfo
; failures and exact POSIX errno on socket failures).
; While max-bytes of received items wait, nothing more is read.
;
; ws:connect and tcp:connect take an optional last argument of options.
; Both accept (ca-file PATH), which names the only certificates TLS trusts for
; that connection, in place of the default store, as for a private server or a
; test fixture. Verification itself is never turned off. tcp:connect also
; accepts (proxy none) to disable environment proxy lookup for direct raw TCP
; and TLS sockets, (error-detail structured) to include (tcp:os-error ERRNO
; DETAIL) or (tcp:gai-error EAI-CODE DETAIL) on tcp:failed, and (transport
; posix) for plain tcp://host:port connections using direct POSIX getaddrinfo
; (sequential address order, per-address connect-timeout-ms) and non-blocking
; socket I/O, or (transport posix-direct) (with bytes framing) to hand the
; connected non-blocking descriptor directly to the runtime with zero worker
; thread or userspace queues (each option at most once, in any order;
; (transport posix|posix-direct) refuses tls://, unix://, and ca-file).
;
; Raw host/port POSIX TCP client connect (no URL parsing):
; (tcp:connect-host none|host-string|host-bytes port connect-timeout-ms max-bytes lines|pieces|frames-be32|bytes
;   [((error-detail structured) (proxy none) (transport posix|posix-direct) (family ipv4|ipv6|unspec))])
; resolves host/port directly via POSIX getaddrinfo(3) without AI_PASSIVE
; (host none passes NULL to resolve local loopback addresses; empty "" and
; literal host strings or rank-1 U8 byte vectors are passed verbatim without
; URL parsing; embedded NUL bytes are refused), connects sequentially with
; per-address connect-timeout-ms, defaults to (transport posix), and completes
; (tcp:connected CONN) or (tcp:failed CONN CODE TEXT [(tcp:os-error ...)|(tcp:gai-error ...)]).
;
; Direct owned raw TCP listeners, kernel partial I/O, and readiness watch:
; (tcp:listen host port backlog [((error-detail structured) (family ipv4|ipv6|unspec) (reuse-addr true|false))])
; binds and listens immediately (host "" uses wildcard AI_PASSIVE; port 0 picks
; an ephemeral port; explicit backlog including 0 is passed through to listen(2)),
; completing (tcp:listening LID BOUND-PORT) or
; (tcp:listen-failed LID TEXT [(tcp:os-error ...)|(tcp:gai-error ...)]).
; (tcp:accept LID [nowait]) accepts an incoming connection into an owned direct
; raw TCP stream handle, completing (tcp:accepted CONN PEER-HOST PEER-PORT),
; (tcp:would-block LID) (with nowait), (tcp:listen-closed LID), or
; (tcp:listen-failed ...). (tcp:stop LID) synchronously closes the listener
; socket and detaches pending accepts/watches before completing (tcp:stopped LID).
; On direct raw TCP stream handles (from tcp:accept or (transport posix-direct)),
; (tcp:send CONN BYTES nowait) executes kernel send(..., MSG_DONTWAIT|MSG_NOSIGNAL)
; and completes (tcp:sent-some CONN COUNT) with the exact kernel-accepted byte
; count, (tcp:would-block CONN), or (tcp:failed ...); (tcp:receive CONN MAX-BYTES [nowait])
; executes kernel recv(..., MSG_DONTWAIT) and completes (tcp:received CONN BYTES),
; (tcp:eof CONN) (distinct read-EOF leaving the write half open until tcp:shutdown/tcp:close),
; (tcp:would-block CONN), or (tcp:failed ...).
; (tcp:receive-into CONN BUF OFFSET LEN nowait) and (tcp:send-from CONN BUF OFFSET LEN nowait)
; execute synchronous non-blocking kernel recv/send directly against a bounded slice
; [OFFSET, OFFSET+LEN) of an owned fixed host_io byte buffer (buffer:new-zeros),
; releasing the buffer borrow before io:submit returns and leaving BUF unchanged on
; EAGAIN, EOF, or error; receive-into completes (tcp:received-into CONN COUNT),
; (tcp:eof CONN), (tcp:would-block CONN), or (tcp:failed ...); send-from completes
; (tcp:sent-some CONN COUNT), (tcp:would-block CONN), or (tcp:failed ...).
; (tcp:watch ((HANDLE MASK) ...)) submits a cooperative kernel poll(2) readiness
; watch over owned direct TCP stream and listener handles, completing
; (tcp:watched ((HANDLE REVENTS) ...)) with kernel POLL* bitmasks (POLLNVAL=32
; for closed/unknown handles; empty watch list waits until cancelled/timed out).
; ws:connect also accepts
; (headers ((http:header NAME VALUE) | (http:credential ALIAS [HEADER PUBLIC-PREFIX]) ...))
; for custom and host-authorized credential HTTP upgrade headers (with
; http/https <-> ws/wss same-origin scope correspondence, redirect refusal,
; and reflection guarding across handshake headers/errors, close reasons, and
; returned text/binary frames),
; (ping-interval MS) and (ping-timeout MS) for periodic RFC 6455 keepalive
; pings and pong-timeout failure (1011 "keepalive ping timeout"),
; (close-timeout MS|none) for the closing-handshake deadline (default 5000 ms),
; and (binary accept|reject) to opt into receiving binary frames as
; (ws:binary CONN BYTES) instead of closing with 1003 (each option at most
; once, in any order); control characters and protocol-managed upgrade/framing
; headers (Upgrade, Connection, Sec-WebSocket-Key, Sec-WebSocket-Version,
; Sec-WebSocket-Accept, Content-Length, Transfer-Encoding) are refused.

(= (http:get $url)
   (io:submit (http:request "GET" $url () "" 30000 8388608)))

(= (http:get $url $headers)
   (io:submit (http:request "GET" $url $headers "" 30000 8388608)))

(= (http:post $url $headers $body)
   (io:submit (http:request "POST" $url $headers $body 60000 8388608)))

(= (io:wait $timeout-ms)
   (function (chain (eval (__cetta_lib_io_wait $timeout-ms)) $result (return $result)){$result}))

(= (io:wait $id $timeout-ms)
   (function (chain (eval (__cetta_lib_io_wait $id $timeout-ms)) $result (return $result)){$result}))

; Readiness leaves every completion available to its owner. It returns
; (io:ready (id ...)) or (io:idle); the consuming io:wait is unchanged.
(= (io:wait-ready $timeout-ms)
   (function (chain (eval (__cetta_lib_io_wait_ready $timeout-ms)) $result (return $result)){$result}))
(= (io:wait-ready $id $timeout-ms)
   (function (chain (eval (__cetta_lib_io_wait_ready $id $timeout-ms)) $result (return $result)){$result}))

; Optional progress observation uses the existing native process observer;
; it never changes execution or admits/refuses a command. The two-argument
; spelling also accepts timeout-ms and a text progress path (all providers).
(= (io:wait $id $timeout-ms $progress)
   (function (chain (eval (__cetta_lib_io_wait $id $timeout-ms $progress)) $result (return $result)){$result}))

; Explicit error boundaries for clients that retain a pending operation.
; The generated dialect spellings preserve these boundaries; an application
; must not implement HE's function/return using PeTTa-only catch syntax.
(: io:try-submit (-> Atom %Undefined%))
(= (io:try-submit $request)
   (function (case (io:submit $request)
     (((io:pending $id) (return (io:pending $id)))
      ((Error $source $reason) (return (io:failed)))
      ($other (return (io:failed))))){$id $source $reason $other}))

(: io:try-status (-> Number %Undefined%))
(= (io:try-status $id)
   (function (case (io:status $id)
     (((io:progress $handle $phase $age $bytes $quiet)
       (return (io:progress $handle $phase $age $bytes $quiet)))
      ((proc:running $pid $age $out $err)
       (return (proc:running $pid $age $out $err)))
      ((proc:finished $pid $state $code $out $err)
       (return (proc:finished $pid $state $code $out $err)))
      ((timer:status $phase $age) (return (timer:status $phase $age)))
      ((Error $source $reason) (return (io:no-progress)))
      ($other (return (io:no-progress))))){$handle $phase $age $bytes $quiet $pid $out $err $state $code $source $reason $other}))

(: io:try-wait (-> Number Number %Undefined%))
(= (io:try-wait $id $milliseconds)
   (function (case (io:wait $id $milliseconds)
     (((io:idle) (return (io:idle)))
      ((io:event $received $outcome) (return (io:event $received $outcome)))
      ((Error $source $reason) (return (io:failed)))
      ($other (return (io:failed))))){$received $outcome $source $reason $other}))

; () once the milliseconds have passed; other requests go on meanwhile, and it waits for none.
(: io:sleep (-> Number %Undefined%))
(= (io:sleep $milliseconds)
   (function (case (io:wait-ready (io:ids) $milliseconds)
     (((io:idle) (return ()))
      ($refused (return $refused)))){$refused}))
