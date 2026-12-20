; The PeTTa spelling of lib/cwp.metta, maintained separately from
; the HE source, which follows HE's function rule.

(= (cwp:call $path $code $name $body $timeout) (__cetta_lib_cwp_call $path $code $name $body $timeout))
(= (cwp:next $path $after) (cwp:call $path 1 $after "" 5000))
(= (cwp:result $path $task $body) (cwp:call $path 2 $task $body 5000))
(= (cwp:submit $path $key $body) (cwp:call $path 4 $key $body 5000))
