!(import! &self system)

!(assertEqual (get-type (system:cwd)) String)
!(assertEqual (let $path (system:cwd) (get-type $path)) String)
!(assertEqual (system:has-args) False)
!(assertEqual (system:argc) 0)
!(assertEqual (system:args) ())
!(assertEqual (get-type (system:monotonic-ns)) Number)
!(assertEqual (let $tick (system:monotonic-ns) (> $tick 0)) True)
