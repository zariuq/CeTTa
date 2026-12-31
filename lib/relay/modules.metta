; The modules of Relay's library: each a name, and the files that make it.
;
;   (module NAME FILES... OPTIONS...)
;     (prefix P)          what the files write before the module's names; NAME
;     (exports NAMES...)  what an importer gets; all of the module's names
;       Explicitly listing receive also lets extended profiles send two
;       closed data operands to that entry and obtain one closed answer.
;     (open NAMES...)     what a program may give further equations; none
;   (own FILE WORDS...)   words of FILE that it uses without defining them
;
; A program can have such a list beside it, in a file of this name.

; Values, sequences and stored programs
(module relay relay)
(module pattern relay_pattern)
(module numerals relay_numerals (prefix nat))
(module image relay_image)
(module system system)
(module fs fs)
(module json json)
(module code-index code-index (exports read))
(module receiver receiver (exports ask))

; Families and functions that the checker knows
(module identity relay_identity)
(module empty relay_empty)
(module direction relay_direction)
(module hedberg relay_hedberg)
(module nat relay_numerals relay_nat)
(module course relay_course)
(module count-law relay_count_law)
(module depth relay_binary_depth)
(module lists relay_lists)
(module occurs relay_occurs (prefix hop))
(module tables relay_tables)
(module vectors relay_vectors)
(module vector-index relay_vector_index)
(module vmap relay_vector_map)
(module stream relay_stream)

; Judgments about them
(module mathematics relay_math (prefix math)
        (exports document freeze stamp question reviewer review compare-records recheck
                 pointwise agreement replay-agreement carry carry-all fibre-law respects
                 observer batch estimate break-even priced-batch row-claim replay-batch replay-calls receive))
(module algebra relay_math_algebra)
(module rewrite relay_math_rewrite)
(module level relay_levels)
(module conversion relay_conversion (prefix conv))
(module region relay_regions (exports freeze open derive reuse))
(module formation relay_formation)
(module path relay_paths)
(module view relay_views)
(module inference relay_inference (prefix il))
(module typing relay_typing)
(module beta relay_lambda)
(module receipts relay_receipts (prefix proof))

; Functions given by equations, and their proofs
(module equations relay_equations (prefix eqs))
(module develop relay_develop (prefix dev)
        (exports develop by-cases by-term by-refl auto by-family by-symmetry equation-scope))
(module affine relay_equation_method relay_equation_contract
               relay_equation_observation (prefix aff))
(module demand relay_equation_demand)
(module link relay_linked_method)
(module family-equations relay_family_equations (prefix ind))
(module memo relay_family_rebuild)
(module inspect relay_inspection relay_inspection_order)
(module mutual relay_mutual (prefix block))
(module family relay_family)
(module induction relay_induction)
(module sketch relay_sketch)
(module stage relay_stage)
(module orbit relay_orbit)

; Programs that ask, and their possible answers
(module effects relay_effects (prefix program))
(module open relay_open (exports run resume revise common view save retain cut repair rows))
(module fd relay_fd (exports project hall refine))
(module census relay_census (exports bounds ask survey))
(module results relay_results relay_decide_results)
(module port relay_channels)
(module history relay_history)
(module metadata relay_metadata
                 (exports laws valid-channel? normalize-channel merge-channel
                          new space audit-sync insert set-occ-channel remove-occ-channel
                          retract-occ replace-occ set-atom-channel occurrences all-occurrences
                          live-count occ-channel occ-channels atom-channel atom-channels
                          evidence-at annotate-matches merge-stores open-gate grant-read
                          grant-share revoke-grant authorized-read propose-share commit-share))
(module policy relay_gates relay_vote_results)
(module session relay_sessions)
(module rotation relay_rotation (exports run open advance))
(module intent relay_intent (exports start order ask stop pursue authorize launch commission))
(module outcome relay_outcomes)
(module trail relay_trails)
(module rank relay_reply_rank)
(module frontier relay_path_frontier)
(module live relay_live_paths)
(module wave relay_waves)
(module cover relay_coverage)

; Choosing the next test, and reporting
(module science relay_science)
(module care relay_care)
(module consult relay_consultation)
(module study relay_study)
(module adaptive relay_adaptive)
(module readiness relay_readiness)
(module diagnose relay_diagnosis)
(module report relay_report)
(module repair relay_revision_study relay_study_series)

; Evidence and chance
(module evidence relay_evidence (prefix ev))
(module probability relay_probability (prefix dm))
(module revision relay_revision (prefix rev))
(module share relay_sharing)
(module race relay_race)
(module coherence relay_coherence (prefix qc))
(module recall relay_recall)
(module learn relay_learn
        (exports study slice snoc dot clear rows solve solve-order exact order formed next
                 advance extend forecast check discover search fit affine generate))
(module skill relay_skill)

; Graphs and sets
(module graph relay_graph)
(module set relay_sets relay_perspectives relay_compact relay_extensions
            relay_material_vectors relay_tail relay_view_revision
            relay_ambient_proofs relay_set_queries relay_set_edges)
(module relation relay_relations)
(module list-graph relay_list_graph (prefix seq))
(module port-paths relay_port_paths (prefix hop))
(module stream-view relay_stream_graph relay_stream_view (prefix stream))
(module twin relay_trace_pairs relay_trace_fibres)

; Theories and derivations in them
(module theory relay_theories relay_theory relay_synthesis)
(module modal relay_modal
              (exports frontier targets articles for-target some every build uniform
                       closed? diamond box forward-box image check))
(module oslf-evidence relay_oslf_evidence (exports propose check replay))
(module syntax relay_syntax
               (exports identity describe scheme prove replay fold folder checker ports goals watch bodies revision))
(module derive relay_displayed
               (exports fragment goals check prove replay prover reader))
(module routes relay_routes
               (exports Route GoLeft GoRight OnLeft disjoint directions))
(module judgment relay_judgments)
(module principle relay_principle (exports derive ordered equations slice compile))
(module interface relay_interface relay_instances relay_layer relay_courses relay_models relay_alignment
                  relay_course_groups relay_portfolio relay_proof_slice
                  (exports abstract written replay-written translate translate-one replay carry carrier batch runner instances plan visible
                           prefix replay-prefix carry-prefix
                           prepare-prefix open-prefix replay-application course replay-course carry-course
                           courses replay-courses carry-courses retain-courses open-courses
                           portfolio open-portfolio
                           layer replay-layer carry-layer prepare-layer retain-layer method-body model align))
(module cuts relay_exclusions (exports begin via gap revise))
(module reasons relay_reasons (exports search carry value-claim retain))
(module article relay_article
                (exports rules body rows context walk labelled fold read use-step usage excluding
                         index columns locals field names record write-at premises expand question
                         certify export publish derive receive))
(module checker relay_proof_programs relay_checker (exports open image check infer receive))
(module transform-checker relay_transform_checkers relay_checker
                          (prefix checker) (exports open image check infer receive))
(module compact relay_descriptions)
(module stock relay_stocks)
(module hotg relay_hotg)
(module egal relay_egal)
(module set-reading relay_set_reading (prefix reading))
(module set-laws relay_set_laws)
(module set-transport relay_set_transport (prefix transport))

; Proving and refuting clauses
(module superposition relay_proof relay_prover (prefix sp))
(module clauses relay_clauses (prefix cl))
(module clause-check relay_clause_check (prefix check))
(module saturation relay_clause_steps relay_saturation (prefix gc))
(module finite-model relay_model relay_finite (prefix fm))
(module duel relay_duel)
(module cnf relay_cnf)
(module refute relay_superposition)
(module mixed relay_mixed)
(module model-reading relay_model_reading (prefix reading))

; Observing, and what a memory may forget
(module observed-types relay_observed_types (prefix obs))
(module observed-evidence relay_observed_evidence (prefix obs-proof))
(module finite-memory relay_memory (prefix mem))
(module detect relay_detector)
(module observe relay_observation)
(module why relay_support)
(module period relay_period (prefix wave))
(module reach relay_reach)
(module minds relay_minds)
(module bonds relay_bonds)
(module funded relay_funded)
(module keep relay_keep)
(module soup relay_soup)
(module alike relay_alike)
(module memory memory)

; A watch over a job log
(module watch relay_watch_price relay_watch)
(module desk relay_watch_desk)

; Languages, and CeTTa's libraries for other systems
(module language relay_language (prefix lang))
(module reader relay_language_reader)
(module guest gslt_source relay_guest (exports book compile firings open scoped program equation invoke project readings replies frontier visit))
(module experiment relay_experiment (exports book))
(module build relay_rebuild)
(module metamath relay_metamath (prefix mm))
(module langdef langdef)
(module lib_module lib_module (prefix module))
(module lib_tptp lib_tptp (prefix tptp))
(module tcalc tcalc)
(module dk_source dk_source relay_dedukti (prefix dk))
(module lib_lean lib_lean relay_lean_evidence (prefix lean))
(module lean-terms relay_lean_terms (prefix out) (exports proposition extend receiver from-module))
(module megalodon megalodon (prefix mg))
(module holkernel holkernel (prefix hol))
(module hol-beta relay_hol_beta (prefix beta) (exports step check))
(module let-laws relay_let_laws (prefix law) (exports meaning prove check receive))
(module mm0kernel mm0kernel (prefix mm0))

; Equality between the terms of a clause.
(own relay_clauses eq)
