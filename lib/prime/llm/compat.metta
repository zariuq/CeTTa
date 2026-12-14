; The Prime spelling of lib/llm/compat.metta, maintained separately from
; the HE source, which follows HE's function rule.
(scope:profile lexical-fresh per-call reference)

; Deliberate projection for callers using a single Chat-shaped assistant turn.
; It flattens text, exposes tool IDs, and fails on unknown semantic items. Keep
; the original v1 result separately; this projection is not lossless history.
!(import! &self llm)

; A compatibility caller may execute projected tools. An unfinished tool item
; must never pass as a completed one merely because the outer response ended.
(: llm:v1:compat-ready (-> Atom %Undefined%))
(= (llm:v1:compat-ready $items)
   (if (== $items ()) True
     (let* (($head (car-atom $items)) ($tail (cdr-atom $items))
            ($kind (llm:v1:get $head "kind"))
            ($current
              (if (== $kind (JsonString "message"))
                (let* (($json (llm:v1:get $head "parts")) ($parts (llm:v1:array $json)))
                  (llm:v1:compat-ready $parts)){$json $parts}
                (if (== $kind (JsonString "tool-call"))
                  (let $status (llm:v1:get $head "status")
                    (if (== $status (JsonString "completed")) True
                      (llm:v1:failure unfinished-tool-call))){$status} True)))
            ($rest (llm:v1:compat-ready $tail)))
       (llm:v1:validated ($current $rest) True)){$head $tail $kind $current $rest}))

(: llm:v1:compat-call (-> Atom %Undefined%))
(= (llm:v1:compat-call $part)
   (let* (($id (llm:v1:required $part "call_id"))
           ($name (llm:v1:required $part "name"))
           ($arguments (llm:v1:required $part "arguments")))
     (JsonObject
       ((JsonPair "id" $id)
         (JsonPair "type" (JsonString "function"))
         (JsonPair "function" (JsonObject ((JsonPair "name" $name) (JsonPair "arguments" $arguments))))))))
(: llm:v1:compat-fold (-> Atom Atom Atom Atom Atom %Undefined%))
(= (llm:v1:compat-fold $parts $text $calls $reasoning $refusals)
   (if
     (== $parts ())
     (llm:v1:projection $text $calls $reasoning $refusals)
     (let* (($head (car-atom $parts))
             ($tail (cdr-atom $parts))
             ($kind (llm:v1:get $head "kind")))
       (case
         $kind
         (((JsonString "text") (let* (($value (llm:v1:get $head "text")) ($bytes (llm:v1:text $value)) ($next (str:concat $text $bytes))) (llm:v1:compat-fold $tail $next $calls $reasoning $refusals)){$value $bytes $next})
           ((JsonString "refusal")
             (let* (($value-1 (llm:v1:get $head "text"))
                     ($next-2 (llm:v1:append $refusals ($value-1))))
               (llm:v1:compat-fold $tail $text $calls $reasoning $next-2)){$value-1 $next-2})
           ((JsonString "tool-call")
             (let* (($call (llm:v1:compat-call $head))
                     ($next-3 (llm:v1:append $calls ($call))))
               (llm:v1:compat-fold $tail $text $next-3 $reasoning $refusals)){$call $next-3})
           ((JsonString "reasoning")
             (let* (($native (llm:v1:required $head "native"))
                     ($next-4 (llm:v1:append $reasoning ($native))))
               (llm:v1:compat-fold $tail $text $calls $next-4 $refusals)){$native $next-4})
           ((JsonString "message")
             (let* (($children (llm:v1:get $head "parts"))
                     ($items (llm:v1:array $children))
                     ($remaining (llm:v1:append $items $tail)))
               (llm:v1:compat-fold $remaining $text $calls $reasoning $refusals)){$children $items $remaining})
           ($other (llm:v1:failure unsupported-legacy-item)))){$other}){$head $tail $kind}))
; The phase the provider gave the reply's last message (Responses models:
; commentary or final_answer), JsonNull when it gave none. A replay sends it
; back: without it the model cannot tell an update from the end of its turn.
(: llm:v1:compat-phase (-> Atom Atom %Undefined%))
(= (llm:v1:compat-phase $items $found)
   (if (== $items ()) $found
     (let* (($head (car-atom $items)) ($tail (cdr-atom $items))
            ($kind (llm:v1:get $head "kind"))
            ($native (if (== $kind (JsonString "message")) (llm:v1:get $head "native") JsonNull))
            ($phase (if (== $native JsonNull) JsonNull (llm:v1:get $native "phase")))
            ($next (case $phase (((JsonString $text) $phase) ($other $found)))))
       (llm:v1:compat-phase $tail $next))))
(: llm:v1:compat-phased (-> Atom Atom %Undefined%))
(= (llm:v1:compat-phased $message $phase)
   (if (== $phase JsonNull) $message
     (case $message (((JsonObject $pairs) (llm:v1:with $message "phase" $phase)) ($other $message)))))
(: llm:v1:compat-message (-> Atom %Undefined%))
(= (llm:v1:compat-message $projection)
   (case
     $projection
     (((llm:v1:projection $text $calls $reasoning $refusals) (let* (($message (JsonObject ((JsonPair "role" (JsonString "assistant")) (JsonPair "content" (JsonString $text))))) ($with-calls (if (== $calls ()) $message (llm:v1:with $message "tool_calls" (JsonArray $calls)))) ($with-reasoning (if (== $reasoning ()) $with-calls (llm:v1:with $with-calls "reasoning_details" (JsonArray $reasoning)))) ($refusal-text (llm:v1:join-text "\n" $refusals))) (if (== $refusals ()) $with-reasoning (llm:v1:with $with-reasoning "refusal" (JsonString $refusal-text)))){$message $with-calls $with-reasoning $refusal-text})
       ((llm:v1:failure $code) (llm:v1:failure $code)))))
(: llm:v1:compat-usage (-> Atom %Undefined%))
(= (llm:v1:compat-usage $usage)
   (let
     $native
     (llm:v1:get $usage "native")
     (if
       (== $native JsonNull)
       (JsonObject ())
       (let* (($input (llm:v1:get $usage "input"))
               ($output (llm:v1:get $usage "output"))
               ($with-input
                 (if (== $input JsonNull) $native (llm:v1:with $native "prompt_tokens" $input))))
         (if (== $output JsonNull) $with-input (llm:v1:with $with-input "completion_tokens" $output))){$input $output $with-input})))
(: llm:v1:compat-result (-> Atom Atom Atom Atom Atom %Undefined%))
(= (llm:v1:compat-result $message $finish $raw $usage $id)
   (JsonObject
     ((JsonPair "choices" (JsonArray ((JsonObject ((JsonPair "message" $message) (JsonPair "finish_reason" $finish))))))
       (JsonPair "provider_stop" $raw)
       (JsonPair "usage" $usage)
       (JsonPair "response_id" $id))))
(: llm:v1:compat-value (-> Atom Atom %Undefined%))
(= (llm:v1:compat-value $result $index)
   (let* (($protocol-json (llm:v1:required $result "protocol"))
           ($protocol (llm:v1:text $protocol-json))
           ($schema (llm:v1:get $result "schema"))
           ($version-json (llm:v1:get $result "protocol_version"))
           ($version (llm:v1:version $protocol))
           ($valid
             (if
               (and (== $schema (JsonString "llm-result-v1")) (== $version-json (JsonString $version)))
               True
               (llm:v1:failure incompatible-result)))
           ($native (llm:v1:required $result "native"))
           ($id (llm:v1:get $result "response_id"))
           ($usage-json (llm:v1:get $result "usage"))
           ($usage (llm:v1:compat-usage $usage-json))
           ($value
             (if
               (== $protocol "chat-completions")
               (let* (($choices-json (llm:v1:required $native "choices"))
                       ($choices (llm:v1:array $choices-json))
                       ($selected (llm:v1:nth $choices $index))
                       ($message (llm:v1:required $selected "message"))
                       ($stop-json (llm:v1:get $selected "finish_reason"))
                       ($stop (if (== $stop-json JsonNull) (JsonString "unknown") $stop-json)))
                 (llm:v1:compat-result $message $stop $stop $usage $id)){$choices-json $choices $selected $message $stop-json $stop}
               (if
                 (not (== $index 0))
                 (llm:v1:failure missing-choice)
                 (let* (($items-json (llm:v1:required $result "items"))
                         ($items (llm:v1:array $items-json))
                         ($projection (llm:v1:compat-fold $items "" () () ()))
                         ($message-5 (llm:v1:compat-message $projection)) ($phase-5 (llm:v1:compat-phase $items JsonNull)) ($phased-5 (llm:v1:compat-phased $message-5 $phase-5))
                         ($termination (llm:v1:required $result "termination"))
                         ($normalized (llm:v1:get $termination "normalized"))
                         ($stop-json-6 (llm:v1:get $termination "raw"))
                         ($details (llm:v1:get $termination "details"))
                         ($reason (llm:v1:get $details "reason"))
                         ($raw
                           (if
                             (not (== $reason JsonNull))
                             $reason
                             (if (== $stop-json-6 JsonNull) (JsonString "unknown") $stop-json-6)))
                         ($refusal (llm:v1:get $message-5 "refusal"))
                         ($calls (llm:v1:get $message-5 "tool_calls"))
                         ($finish
                           (if
                             (== $protocol "anthropic")
                             (if (== $normalized (JsonString "unknown")) $raw $normalized)
                             (if
                               (== $normalized (JsonString "length"))
                               $normalized
                               (if
                                 (not (== $refusal JsonNull))
                                 (JsonString "refusal")
                                 (if
                                   (== $normalized (JsonString "stop"))
                                   (if
                                     (== $calls JsonNull)
                                     (JsonString "stop")
                                     (JsonString "tool_calls"))
                                   $stop-json-6))))))
                   (let* (($ready (if (== $finish (JsonString "length")) True
                                    (llm:v1:compat-ready $items)))
                          ($output (llm:v1:compat-result $phased-5 $finish $raw $usage $id)))
                     (llm:v1:validated ($ready) $output)){$ready $output}){$items-json $items $projection $message-5 $termination $normalized $stop-json-6 $details $reason $raw $refusal $calls $finish}))))
     (llm:v1:validated ($valid $version) $value)))
(: llm:v1:project-chat (-> %Undefined% Number %Undefined%))
(= (llm:v1:project-chat $text $choice)
   (let $parsed (llm:v1:parse $text) (llm:v1:project-chat-value $parsed $choice)))
; Retain the validated decoder's value between pure stages; avoid a wire trip.
(: llm:v1:project-chat-value (-> Atom Number %Undefined%))
(= (llm:v1:project-chat-value $parsed $choice)
   (function
     (case
       (let $value
                 (case
                   $parsed
                   (((llm:v1:failure $code-7) (llm:v1:failure $code-7))
                     ($result-8 (llm:v1:compat-value $result-8 $choice)))){$code-7 $result-8}
         (llm:v1:checked $value)){$value}
       (((llm:v1:failure $code) (return (llm:v1:error $code)))
         ((Error $source $reason) (return (llm:v1:error invalid-protocol-data)))
         ($result (return (llm:v1:ok $result))))){$code $source $reason $result}))
