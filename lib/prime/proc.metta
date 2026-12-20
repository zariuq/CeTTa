; The Prime spelling of lib/proc.metta, maintained separately from
; the HE source, which follows HE's function rule.
(scope:profile lexical-fresh per-call reference)

; Run a program as a child process. No shell is involved: ARGV is the
; program and its arguments. The child starts in CWD with ENV as its whole
; environment. ENV is an explicit list, `inherit` for the parent environment,
; or (inherit (("NAME" "value") ...)) for the parent environment with each
; NAME set to its value (in its place, or after the rest when the parent has
; no such name; each NAME once), and
; with only standard input (empty), output and error open. It runs in a
; process group of its own, and the whole group is killed when TIMEOUT-MS
; runs out. A zero timeout means no deadline. A zero MAX-BYTES keeps all output;
; otherwise excess output is drained and its loss is marked in the result.
; On Linux the child is killed when the engine ends, however it ends; what
; the child starts itself is left to the caller's scope, or to an owned job
; with lifetime owner.
;
;   (proc:run ("program" "argument" ...) "cwd" (("NAME" "value") ...)
;             timeout-ms max-bytes)
;   (proc:run argv cwd env timeout-ms max-bytes "merged")
;   (proc:run argv cwd env timeout-ms max-bytes
;             (proc:options "merged-file" "progress-file"))
;
; The optional mode is separate (the default), merged (one pipe for both
; streams), or merged-file. File capture returns when the direct child exits,
; even if a background descendant still has the output open. The snapshot
; does not disturb a descendant's output position. An optional progress file
; and the service watchdog are refreshed during a blocking wait; they observe
; work without changing its execution.
;
; A program named without a / is looked up on the PATH of ENV. The answer is
;   (proc:exited CODE "output" "error")
;   (proc:signaled SIGNAL "output" "error")
;   (proc:timed-out "output" "error")
;   (proc:failed "reason")          starting, waiting or capture failed
; Bytes that are not UTF-8 read as U+FFFD. Under speculative evaluation the
; operation is refused.

(= (proc:run $argv $cwd $env $timeout $max)
   (function
     (case (__cetta_lib_proc_run $argv $cwd $env $timeout $max)
       (($result (return $result)))){$result}))

(= (proc:run $argv $cwd $env $timeout $max $options)
   (function
     (case (__cetta_lib_proc_run $argv $cwd $env $timeout $max $options)
       (($result (return $result)))){$result}))

; Owned process jobs: (proc:run argv options) and its parts, each job a
; native handle its caller owns.
; Process observations preserve bytes and distinguish exit, signal, launch
; failure and interruption. Options are explicit (name value) pairs. A zero
; timeout or capture limit means no bound in capture mode (the default).
; (env ENV) takes ENV as above; inherit is the default.
; Text decoding is a separate policy.
; (credential-files (("NAME" "path") ...)) binds trusted credential files
; into the child's native environment after ENV, replacing matching names.
; Contents never become evaluator values or diagnostics. Files must be regular,
; at most 64 KiB, strict UTF-8 without NUL; surrounding Python whitespace is stripped.
; lifetime owner selects tree ownership through the Linux process companion;
; the default lifetime group retains process-group cancellation.
; lifetime run keeps that tree ownership while the command runs:
; cancellation, a timeout or the owner's end kill the whole tree, and what the
; command leaves running when it exits by itself is released, as a shell
; releases a background job. lifetime detached makes the child the leader of
; a session of its own, apart from the caller's terminal: closing its handle
; or the caller's end leaves it running, while proc:cancel and a timeout still
; end it. Its output must be inherit or null, and it shares neither the
; caller's input nor its group.
; Standard input is (stdin BYTES), empty by default, or (stdin inherit), the
; caller's own. Output and error are captured unless (stdout inherit),
; (stdout null), (stderr inherit) or (stderr null) says otherwise. A child
; leads a process group of its own unless (group caller) keeps it in the
; caller's, as a foreground job reading the caller's terminal must be: the
; terminal stops a background group that reads it. A child in the caller's
; group is signalled alone on cancellation and timeout, or its tree under
; lifetime owner or run.
(= (proc:spawn $argv $options)
   (__cetta_lib_proc_spawn $argv $options))
(= (proc:poll $owner)
   (__cetta_lib_proc_poll $owner))
(= (proc:wait $owner $milliseconds)
   (__cetta_lib_proc_wait $owner $milliseconds))
(= (proc:status $owner)
   (__cetta_lib_proc_status $owner))
(= (proc:cancel $owner)
   (__cetta_lib_proc_cancel $owner))
(= (proc:close $owner)
   (__cetta_lib_proc_close $owner))
(= (proc:abort-signal)
   (__cetta_lib_proc_abort_signal ()))

; proc:wait is bounded; pending neither consumes nor completes a process.
; Cooperative await and synchronous run retain the same owned job.
(= (proc:await $owner)
   (__cetta_lib_proc_await $owner))
(= (proc:run $argv $options)
   (__cetta_lib_proc_run $argv $options))

; (mode stream) requires a positive max-bytes. It bounds each pending pipe
; queue, not lifetime output: full output queues apply backpressure, not loss.
; stdin stays open until close-input; already queued bytes are sent first.
; write atomically queues the whole string or returns proc:backpressure.
; (proc:queued n) acknowledges ownership, not delivery to the child.
(= (proc:write $owner $bytes)
   (__cetta_lib_proc_write $owner $bytes))
(= (proc:close-input $owner)
   (__cetta_lib_proc_close_input $owner))
; read consumes available bytes as (proc:chunk bytes). A zero wait polls.
; proc:pending is not EOF; proc:eof means the pipe actually reached EOF.
; Callers frame messages and drain both stdout and stderr before awaiting
; completion. Cancellation/close remain available under backpressure.
; Final proc:stream-capture records pending/observed/delivered byte counts
; for stdout then stderr, their EOF states, and (proc:input sent queued).
(= (proc:read $owner $stream $milliseconds)
   (__cetta_lib_proc_read $owner $stream $milliseconds))
