; Put failing commands first on PATH. The marker catches a tool that
; probes for a dependency and quietly carries on when that probe fails.
(= (standalone:trap $name)
   (let* (($path (ct:file (str:concat "tools/" $name)))
          ($_script (ct:write $path "#!/bin/sh\nprintf '%s\\n' \"$0\" >> \"$CESTA_UNEXPECTED_TOOL\"\nexit 99\n")))
     (ct:run ("chmod" "+x" $path) 0)))

(= (standalone:environment)
   (let* (($_tools (ct:mkdir (ct:file "tools")))
          ($_traps (map-atom ("lean" "lake" "python" "python3") $name (standalone:trap $name)))
          ($path (str:join ":" ((ct:file "tools") (system:getenv-or-default "PATH" ""))))
          ($keep (filter-atom (system:environ) ($name $value)
                   (not (ct:member $name ("PATH" "CESTA_UNEXPECTED_TOOL" "LEAN_PATH" "MAKEFLAGS"
                                           "MFLAGS" "MAKELEVEL" "MAKEOVERRIDES" "MAKEFILES"))))))
     (append (("PATH" $path) ("CESTA_UNEXPECTED_TOOL" (ct:file "unexpected"))
              ("LEAN_PATH" (ct:file "absent"))) $keep)))

(= (standalone:check)
   (if (fs:exists (ct:file "unexpected"))
       (ct:fail (UnexpectedTool (ct:read (ct:file "unexpected"))))
       true))

(= (standalone:run $dir $env $argv)
   (let ($out $_err) (ct:run-options $argv ((cwd $dir) (env $env)) 0) $out))
