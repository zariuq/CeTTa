; The rules of a definition written to files: arguments MODULE RULES BINDINGS (tools/definition_build.sh).
!(import! &self system)
!(import! &self "../lib/definition_rules.metta")
!(let ($module $rules $bindings) (system:args)
   (println! (definition:write-rules (repr $module) (repr $rules) (repr $bindings))))
