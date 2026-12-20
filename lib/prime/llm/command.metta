; The Prime spelling of lib/llm/command.metta, maintained separately from
; the HE source, which follows HE's function rule.
(scope:profile lexical-fresh per-call reference)

; Explicit compatibility profile for command-text loops. Prompt splitting and
; cache identity belong to the caller. This module performs only wire encoding.
!(import! &self llm)

(: llm:v1:command-reasoning (-> Atom Atom Atom %Undefined%))
(= (llm:v1:command-reasoning $protocol $request $body)
   (let $profiled (llm:v1:with $request "chat_profile" (JsonString "compatible"))
     (llm:v1:reasoning-options $protocol $profiled $body)))

(: llm:v1:command-cache (-> Atom %Undefined%))
(= (llm:v1:command-cache $blocks)
   (if
     (== $blocks ())
     ()
     (let* (($head (car-atom $blocks))
             ($tail (cdr-atom $blocks))
             ($cached
               (llm:v1:with
                 $head
                 "cache_control"
                 (JsonObject ((JsonPair "type" (JsonString "ephemeral"))))))
             ($rest (llm:v1:command-cache $tail)))
       (cons-atom $cached $rest)){$head $tail $cached $rest}))
(: llm:v1:command-blocks (-> Atom %Undefined%))
(= (llm:v1:command-blocks $items)
   (if
     (== $items ())
     ()
     (let* (($head (car-atom $items))
             ($tail (cdr-atom $items))
             ($text (llm:v1:text $head))
             ($rest (llm:v1:command-blocks $tail))
             ($value (JsonObject ((JsonPair "type" (JsonString "text")) (JsonPair "text" $head))))
             ($result (cons-atom $value $rest)))
       (llm:v1:validated ($text) $result)){$head $tail $text $rest $value $result}))
(: llm:v1:command-wire (-> Atom Atom %Undefined%))
(= (llm:v1:command-wire $protocol $request)
   (let* (($fields
             (case
               $request
               (((JsonObject $pairs) (llm:v1:allowed-fields $pairs ("model" "max_tokens" "stable" "user" "reasoning" "cache_key")))
                 ($bad (llm:v1:failure expected-object)))){$pairs $bad})
           ($version (llm:v1:version $protocol))
           ($model (llm:v1:required $request "model"))
           ($model-text (llm:v1:text $model))
           ($tokens (llm:v1:required $request "max_tokens"))
           ($limit (llm:v1:output-limit $tokens))
           ($stable-json (llm:v1:required $request "stable"))
           ($stable (llm:v1:array $stable-json))
           ($blocks (llm:v1:command-blocks $stable))
           ($system (llm:v1:join-text "" $stable))
           ($user (llm:v1:required $request "user"))
           ($user-text (llm:v1:text $user))
           ($cache (llm:v1:get $request "cache_key"))
           ($message (JsonObject ((JsonPair "role" (JsonString "user")) (JsonPair "content" $user))))
           ($base
             (case
               $protocol
               (("anthropic" (let* (($body (JsonObject ((JsonPair "model" $model) (JsonPair "max_tokens" $tokens) (JsonPair "messages" (JsonArray ($message)))))) ($cached (llm:v1:command-cache $blocks))) (if (== $stable ()) $body (llm:v1:with $body "system" (JsonArray $cached)))){$body $cached})
                 ("responses"
                   (let
                     $response-base
                     (JsonObject
                       ((JsonPair "model" $model)
                         (JsonPair "input" $user)
                         (JsonPair "max_output_tokens" $tokens)
                         (JsonPair "store" (JsonBool False))))
                     (if
                       (== $stable ())
                       $response-base
                       (let
                         $with-system
                         (llm:v1:with $response-base "instructions" (JsonString $system))
                         (if
                           (== $cache JsonNull)
                           $with-system
                           (let* (($cache-text (llm:v1:text $cache))
                                   ($with-cache (llm:v1:with $with-system "prompt_cache_key" $cache)))
                             (llm:v1:validated ($cache-text) $with-cache)){$cache-text $with-cache})){$with-system})){$response-base})
                 ("chat-completions"
                   (let
                     $messages
                     (if
                       (== $stable ())
                       ($message)
                       ((JsonObject ((JsonPair "role" (JsonString "system")) (JsonPair "content" (JsonString $system))))
                         $message))
                     (JsonObject
                       ((JsonPair "model" $model)
                         (JsonPair "messages" (JsonArray $messages))
                         (JsonPair "max_tokens" $tokens)))){$messages}))))
           ($wire (llm:v1:command-reasoning $protocol $request $base))
           ($checked (llm:v1:checked $wire))
           ($path
             (case
               $protocol
               (("anthropic" "/messages")
                 ("responses" "/responses")
                 ("chat-completions" "/chat/completions")))))
     (llm:v1:validated
       ($fields $version $model-text $limit $blocks $user-text)
       (llm:v1:wire $path $checked))))
(: llm:v1:command-value (-> Atom Atom %Undefined%))
(= (llm:v1:command-value $protocol $request)
   (let $wire (llm:v1:command-wire $protocol $request) (llm:v1:rendered $wire)))
(: llm:v1:command-wire-parsed (-> Atom Atom %Undefined%))
(= (llm:v1:command-wire-parsed $protocol $value)
   (case
     $value
     (((llm:v1:failure $code) (llm:v1:failure $code))
       ($request (llm:v1:command-wire $protocol $request)))))
(: llm:v1:command-parsed (-> Atom Atom %Undefined%))
(= (llm:v1:command-parsed $protocol $value)
   (case
     $value
     (((llm:v1:failure $code) (llm:v1:failure $code))
       ($request (llm:v1:command-value $protocol $request)))))
(: llm:v1:encode-command (-> %Undefined% %Undefined% %Undefined%))
(= (llm:v1:encode-command $protocol $text)
   (function
     (case
       (let* (($name (llm:v1:protocol $protocol))
               ($request (llm:v1:parse $text))
               ($value (llm:v1:command-parsed $name $request)))
         (llm:v1:checked $value)){$name $request $value}
       (((llm:v1:failure $code) (return (llm:v1:error $code)))
         ((Error $source $reason) (return (llm:v1:error invalid-protocol-data)))
         ($encoded (return (llm:v1:ok $encoded))))){$code $source $reason $encoded}))
; The command wire of a request that is already a JSON value: checked, with
; its body unrendered for the caller to adjust and render once.
(: llm:v1:encode-command-wire (-> %Undefined% %Undefined% %Undefined%))
(= (llm:v1:encode-command-wire $protocol $value)
   (function
     (case
       (let* (($name (llm:v1:protocol $protocol))
               ($request (llm:v1:held $value))
               ($result (llm:v1:command-wire-parsed $name $request)))
         (llm:v1:wire-checked $result)){$name $request $result}
       (((llm:v1:failure $code) (return (llm:v1:error $code)))
         ((Error $source $reason) (return (llm:v1:error invalid-protocol-data)))
         ($wire (return (llm:v1:ok $wire))))){$code $source $reason $wire}))
