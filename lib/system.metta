(: system:monotonic-ns (-> Number))
(: system:cwd (-> String))
(: system:platform (-> String))
(: system:runtime-root (-> String))

; time.time(): the wall clock's nanoseconds converted as CPython converts them.
(= (system:wall-time)
   (function (chain (eval (__cetta_lib_system_host wall-time)) $result
     (return $result))))
; time.time_ns(): the wall clock as an integer count of nanoseconds since the
; epoch.
(= (system:wall-time-ns)
   (function (chain (eval (__cetta_lib_system_host wall-time-ns)) $result
     (return $result))))
; time.process_time_ns(): the processor time this process has used, all its
; threads, as an integer count of nanoseconds. It stands still while the
; process waits, so a cost measured with it does not grow with the load on
; the machine.
(= (system:cpu-time-ns)
   (function (chain (eval (__cetta_lib_system_host cpu-time-ns)) $result
     (return $result))))
; The user-space instructions the calling thread has retired since its first
; reading, from the processor's own counter: a cost that load on the machine,
; clock frequency and a busy sibling hardware thread leave unchanged. Where
; the platform has no such counter, or forbids it, (system:os-error errno
; message).
(= (system:instructions)
   (function (chain (eval (__cetta_lib_system_host instructions)) $result
     (return $result))))
; sd_notify: TEXT, such as "READY=1", "WATCHDOG=1" or "STATUS=...", or several
; of these on lines of their own, as one datagram to the service manager's
; $NOTIFY_SOCKET (a socket path, or @ and an abstract name). True when sent;
; False when the variable is unset or empty, where no manager listens; or
; (system:os-error errno message) when the send is refused. It never waits
; for the manager. The engine reads the variable once at startup and removes
; it from its environment, so no program it starts inherits it, and reading
; it with system:getenv-or-default gives the default.
(= (system:notify $text)
   (function (chain (eval (__cetta_lib_system_host notify $text)) $result
     (return $result))))
(= (system:pid)
   (function (chain (eval (__cetta_lib_system_host pid)) $result
     (return $result))))
; The running executable with symbolic links resolved, for a program that
; starts another process of the same runtime, or (system:os-error errno
; message) when the platform cannot name it.
(= (system:executable)
   (function (chain (eval (__cetta_lib_system_host executable)) $result
     (return $result))))
; uuid.uuid4().hex: sixteen bytes from the kernel's random source, with the
; version 4 and RFC 4122 variant bits set, as 32 lowercase hexadecimal digits.
(= (system:uuid4-hex)
   (function (chain (eval (__cetta_lib_system_host uuid4-hex)) $result
     (return $result))))
(= (system:pid-alive? $pid)
   (function (chain (eval (__cetta_lib_system_host pid-alive $pid)) $result
     (return $result))))
; os.kill(pid, 0): True, or (system:os-error errno message) for every refusal,
; EPERM included. 0 and negative IDs address process groups, as kill(2) has it.
(= (system:signal-probe $pid)
   (function (chain (eval (__cetta_lib_system_host signal-probe $pid)) $result
     (return $result))))
; sys.platform: "linux", "darwin", "win32", else the system's name lowercased.
(= (system:platform)
   (function (chain (eval (__cetta_lib_system_host platform)) $result
     (return $result))))
; getattr(errno, name) for the names Python's errno module knows: the
; platform's value, or () where the platform has no such errno.
(= (system:errno-value $name)
   (function (chain (eval (__cetta_lib_system_host errno-value $name)) $result
     (return $result))))
; errno.errorcode: the name Python's errno module gives a value, or ().
(= (system:errno-name $value)
   (function (chain (eval (__cetta_lib_system_host errno-name $value)) $result
     (return $result))))
; os.path.expanduser: "~" alone or before "/" becomes $HOME when it is set
; (even empty), else the account's home from the account database; "~name"
; becomes that account's home. An account that cannot be found leaves the path
; unchanged. Trailing slashes of the home are dropped; an empty result is "/".
(= (system:expanduser $path)
   (function (chain (eval (__cetta_lib_system_host expanduser $path)) $result
     (return $result))))
; os.getcwd: the working directory at any length, or
; (system:os-error errno message) when the system cannot report it, for
; example a removed directory. system:cwd reports the same failure as an Error.
(= (system:getcwd)
   (function (chain (eval (__cetta_lib_system_host getcwd)) $result
     (return $result))))
; os.TMP_MAX: the C library's temporary-name bound, or 10000 if absent.
; Python tempfile retry policy is versioned; the Python 3.12 profile uses this.
(= (system:tmp-max)
   (function (chain (eval (__cetta_lib_system_host tmp-max)) $result
     (return $result))))
(= (system:format-time $format $timestamp $zone)
   (function (chain (eval (__cetta_lib_system_host format-time $format $timestamp $zone)) $result
     (return $result))))
; Zero-leak observation over effective env (process environ + native dotenv
; overlay): absent, empty, or nonempty.
(= (system:env-state $name)
   (function (chain (eval (__cetta_lib_system_host env-state $name)) $result
     (return $result))))
; Read an ordinary (non-protected, non-tainted) value from effective env;
; protected or interpolated-credential keys answer (system:env-protected NAME).
(= (system:env-ordinary $name $default)
   (function (chain (eval (__cetta_lib_system_host env-ordinary $name $default)) $result
     (return $result))))
; Load a .env file natively in C without materializing file or credential bytes
; in evaluator memory. Registers $protected-keys monotonically and propagates
; taint transitively across reloads.
(= (system:dotenv-load $path $override $interpolate $encoding $protected-keys)
   (function (chain (eval (__cetta_lib_system_host dotenv-load $path $override $interpolate $encoding $protected-keys)) $result
     (return $result))))
; Irreversibly seal the native overlay for production bootstrap so later work
; cannot reload or replace overlay values.
(= (system:env-seal)
   (function (chain (eval (__cetta_lib_system_host env-seal)) $result
     (return $result))))
(= (system:env-sealed?)
   (function (chain (eval (__cetta_lib_system_host env-sealed)) $result
     (return $result))))
; True when standard stream (stdin, stdout, or stderr) refers to a terminal.
(= (system:stream-isatty? $stream)
   (function (chain (eval (__cetta_lib_system_host stream-isatty $stream)) $result
     (return $result))))
; A line of standard input without its newline and one carriage return
; before it, or end_of_file after the last line. With a number of
; milliseconds, the read waits at most that long and answers () when no line
; has begun arriving; a line that has begun is read to its end, so () leaves
; no input buffered. Both forms share one buffer, never stdio's.
(= (system:read-line)
   (function (chain (eval (__cetta_lib_system_read_line ())) $result
     (return $result))))
(= (system:read-line $milliseconds)
   (function (chain (eval (__cetta_lib_system_read_line $milliseconds)) $result
     (return $result))))

(= (system:args) (__cetta_lib_system_args ()))
(= (system:arg $index) (__cetta_lib_system_arg $index))
(= (system:argc) (__cetta_lib_system_arg_count ()))
(= (system:has-args) (__cetta_lib_system_has_args ()))

(= (system:getenv-or-default $name $default)
   (function (chain (eval (__cetta_lib_system_getenv_or_default $name $default)) $result
     (return $result))))

; Presence only: credential bytes remain on the host side of the boundary.
(= (system:env-nonempty? $name)
   (function (chain (eval (__cetta_lib_system_env_nonempty $name)) $result
     (return $result))))
; Mask configured credential values in diagnostics without exporting them.
(= (system:redact-secrets $text)
   (function (chain (eval (__cetta_lib_system_redact_secrets $text)) $result
     (return $result))))

(= (system:is-flag $arg)
   (function (chain (eval (__cetta_lib_system_is_flag_arg $arg)) $result
     (return $result))))

(= (system:exit $code)
   (function (chain (eval (__cetta_lib_system_exit_with_code $code)) $result
     (return $result))))

(= (system:write $stream $bytes)
   (function (chain (eval (__cetta_lib_system_write $stream $bytes)) $result
     (return $result))))

; The working directory, or an Error. Its declared String is HE's: a PeTTa
; function that declares String has no answer for an Error, so the native
; answer is handed over as it is, and the PeTTa library declares no type.
(= (system:cwd)
   (function (chain (eval (__cetta_lib_system_cwd ())) $result
     (return $result))))

; the process: its environment as (NAME VALUE) pairs, its id, the processors
; online (() when unknown) and uname's (SYSNAME NODENAME RELEASE VERSION MACHINE)
(= (system:environ)
   (function
     (chain (eval (__cetta_lib_system_environ ())) $result (return $result))))

(= (system:getpid)
   (function
     (chain (eval (__cetta_lib_system_getpid ())) $result (return $result))))

(= (system:cpu-count)
   (function
     (chain (eval (__cetta_lib_system_cpu_count ())) $result (return $result))))

(= (system:uname)
   (function
     (chain (eval (__cetta_lib_system_uname ())) $result (return $result))))

; The canonical directory of the top-level entry file, independent of imports.
(= (system:entry-directory)
   (function (chain (eval (__cetta_lib_system_entry_directory ())) $result
     (return $result))))

; The runtime's library and language-data root, independent of the entry file,
; or an Error.
(= (system:runtime-root)
   (function (chain (eval (__cetta_lib_system_runtime_root ())) $result
     (return $result))))

(= (system:monotonic-ns) (__cetta_lib_system_monotonic_ns ()))

; Time one explicitly delayed Prime computation.  Each `case` is a demand
; boundary: the start clock is read before the suspension is forced, and the
; end clock is read only after its selected answer is available.
(= (system:timed $suspension)
   (case (system:monotonic-ns)
     (($start
       (case (force $suspension)
         (($value
           (case (system:monotonic-ns)
             (($end
               (system:timed-result (- $end $start) $value)))))))))))
