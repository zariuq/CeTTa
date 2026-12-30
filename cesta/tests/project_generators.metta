; Cesta runs a MeTTa generator, compiles its outputs and exports the build.
!(import! &self "cesta_test.metta")
!(import! &self "generator_test.metta")
!(import! &self "generator_cache.metta")
!(import! &self "generator_snapshot.metta")

(= (gen:main)
   (let* (($_begin (ct:begin "generators"))
          ($_local (gen:local))
          ($_tools (gen:tools))
          ($_shared (cache:exercise))
          ($_snapshots (snapshot:exercise)))
     (Passed "Generator order, incremental C export, compiler identity, concurrent artifact recovery and snapshot isolation.")))
!(ct:check (collapse (gen:main)))
