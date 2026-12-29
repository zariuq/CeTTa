; Self-contained suite of 24 independently authored Lean kernel controls (Q1-Q7).
; Run in its own directory with the compiled Transform Lean program and the cetta binary:
;
;   cetta --no-results --lang petta kernel_controls.metta PROGRAM CETTA
;
; Each control records separately:
;   - mathematical/Lean-4-kernel derivability (valid | invalid)
;   - stock leanchecker behavior on v4.36.0 and v4.37.1 (accept | reject)
;   - split classification (agreement | stock-unsoundness | edition-completeness |
;     level-completeness)
;   - exact live expectations for native (--lang lean --profile open --explain) and
;     computed Transform checking (tools/check_lean_export.metta --policy open)
;     under both the default transform reader and the json reader.
!(import! &self fs)
!(import! &self json)
!(import! &self proc)
!(import! &self str)
!(import! &self system)
!(import! &self "../statements/changes.metta")

!(bind! &arguments (new-state ()))
!(let* (((cons $first (cons $second ())) (system:args))
        ($program (str:concat $first "")) ($cetta (str:concat $second "")))
   (change-state! &arguments ($program $cetta)))

; (FILE QUESTION ROLE MATH STOCK436 STOCK4371 SPLIT
;  NAT-RC NAT-VERDICT NAT-CHECKED NAT-LINE NAT-REASON NAT-AXIOMS
;  TCALC-RC TCALC-KIND TCALC-CHECKED TCALC-LINE TCALC-WHY TCALC-AXIOMS)
;
; NAT-AXIOMS is checked on accepted exports (native reports [] on rejected files).
; TCALC-WHY is none on acceptance, or the head symbol of the invalid declaration reason (NotAdmitted | Flags | HiddenUniverse).
(= (controls) (
   ("q1_pos_nat_add_open_436.ndjson" Q1 positive valid accept accept agreement
    0 "accepted" 3 76 "checked" ()
    0 Stated 3 none none ())
   ("q1_sep_nat_add_ctor_436.ndjson" Q1 separating invalid accept accept stock-unsoundness
    1 "rejected" 3 81 "conversion: function type required on both sides" ()
    1 Invalid 3 81 NotAdmitted ())
   ("q1_sep_nat_add_lit_436.ndjson" Q1 separating invalid accept accept stock-unsoundness
    1 "rejected" 3 82 "conversion: function type required on both sides" ()
    1 Invalid 3 82 NotAdmitted ())
   ("q1_sep_custom_add_ctor_436.ndjson" Q1 separating invalid reject reject agreement
    1 "rejected" 3 82 "conversion: function type required on both sides" ()
    1 Invalid 3 82 NotAdmitted ())

   ("q2_pos_direct_eta_436.ndjson" Q2 positive valid accept accept agreement
    0 "accepted" 5 147 "checked" ()
    0 Stated 5 none none ())
   ("q2_pos_masked_decl_436.ndjson" Q2 positive valid accept accept agreement
    0 "accepted" 8 165 "checked" ()
    0 Stated 8 none none ())
   ("q2_sep_masked_eta_436.ndjson" Q2 separating invalid reject reject agreement
    1 "rejected" 8 169 "conversion: local variable does not reduce to constructor" ()
    1 Invalid 8 169 NotAdmitted ())
   ("q2_sep_masked_tampered_isRec_436.ndjson" Q2 separating invalid reject reject agreement
    1 "rejected" 2 87 "inductive flags" ()
    1 Invalid 2 87 Flags ())

   ("q3_pos_nested_param_436.ndjson" Q3 positive valid accept accept agreement
    0 "accepted" 5 253 "checked" ()
    0 Stated 5 none none ())
   ("q3_sep_nested_negative_436.ndjson" Q3 separating invalid reject reject agreement
    1 "rejected" 4 249 "strict positivity" ()
    1 Invalid 4 249 NotAdmitted ())

   ("q4_pos_punit_poly_436.ndjson" Q4 positive valid accept accept agreement
    0 "accepted" 3 115 "checked" ()
    0 Stated 3 none none ())
   ("q4_mid_punit_zero_436.ndjson" Q4 edition-split valid reject accept edition-completeness
    0 "accepted" 2 109 "checked" ()
    0 Stated 2 none none ())
   ("q4_mid_punit_zero_437.ndjson" Q4 edition-split valid reject accept edition-completeness
    0 "accepted" 2 109 "checked" ()
    0 Stated 2 none none ())
   ("q4_sep_stuck_bool_436.ndjson" Q4 separating invalid reject reject agreement
    1 "rejected" 1 86 "strict positivity" ()
    1 Invalid 1 86 NotAdmitted ())

   ("q5_pos_imax_fwd_436.ndjson" Q5 positive valid reject reject level-completeness
    0 "accepted" 1 15 "checked" ()
    0 Stated 1 none none ())
   ("q5_pos_imax_fwd_437.ndjson" Q5 positive valid reject reject level-completeness
    0 "accepted" 1 15 "checked" ()
    0 Stated 1 none none ())
   ("q5_pos_imax_rev_436.ndjson" Q5 positive valid reject reject level-completeness
    0 "accepted" 1 15 "checked" ()
    0 Stated 1 none none ())
   ("q5_sep_imax_swap_436.ndjson" Q5 separating invalid reject reject agreement
    1 "rejected" 0 15 "conversion: different universes" ()
    1 Invalid 0 15 NotAdmitted ())

   ("q6_pos_pair_thm_436.ndjson" Q6 positive valid accept accept agreement
    0 "accepted" 6 143 "checked" ()
    0 Stated 6 none none ())
   ("q6_mid_pair_ax_436.ndjson" Q6 edition-split valid reject accept edition-completeness
    0 "accepted" 5 136 "checked" ("pairAxiom")
    0 Stated 5 none none ("pairAxiom"))
   ("q6_mid_pair_ax_437.ndjson" Q6 edition-split valid reject accept edition-completeness
    0 "accepted" 5 136 "checked" ("pairAxiom")
    0 Stated 5 none none ("pairAxiom"))
   ("q6_sep_two_ctor_ax_437.ndjson" Q6 separating invalid reject reject agreement
    1 "rejected" 3 73 "strict positivity" ()
    1 Invalid 3 73 NotAdmitted ("coinAxiom"))

   ("q7_pos_alias_sig_436.ndjson" Q7 positive valid accept accept agreement
    0 "accepted" 3 82 "checked" ()
    0 Stated 3 none none ())
   ("q7_sep_non_sort_alias_436.ndjson" Q7 separating invalid reject reject agreement
    1 "rejected" 2 63 "family telescope" ()
    1 Invalid 2 63 HiddenUniverse ())))

; ---- JSON field lookup for native --explain output.
(= (json-field $obj $key)
   (case $obj
     (((JsonObject $pairs) (pair-value $pairs $key))
      ($_ missing))))
(= (pair-value () $_key) missing)
(= (pair-value (cons (JsonPair $k $v) $more) $key)
   (if (== $k $key) $v (pair-value $more $key)))
(= (json-items $val)
   (case $val
     (((JsonArray $xs) $xs)
      ($_ invalid))))

; ---- Subprocess helpers.
(= (file-path $file) (str:concat "files/" $file))

(= (run-native $file)
   (let* ((($_program $cetta) (get-state &arguments))
          ($path (file-path $file))
          ($cmd ($cetta "--lang" "lean" "--profile" "open" "--explain" $path))
          ((proc:result (proc:exited $status) $_cause $printed $_errors $_capture) (proc:run $cmd ()))
          ((cons $line $_rest) (str:split "\n" $printed))
          ($obj (json:parse $line)))
     ($status
      (json-field $obj "verdict")
      (json-field $obj "checked")
      (json-field $obj "line")
      (json-field $obj "reason")
      (json-items (json-field $obj "axioms")))))

(= (why-head $why)
   (case $why
     (((cons $tag $_rest) $tag)
      ($tag $tag))))

(= (parse-tcalc $status $printed)
   (let* (((cons $line (cons "" ())) (str:split "\n" $printed))
          ((Checked $verdict $_asked $_computed (axioms $axioms) (aside $aside)) (sread $line)))
     (case $verdict
       (((Stated $n) ($status Stated $n none none $axioms $aside))
        ((Invalid $n $ln $why) ($status Invalid $n $ln (why-head $why) $axioms $aside))
        ($_ ($status Other $verdict $axioms $aside))))))

(= (run-tcalc $reader $file)
   (let* ((($program $cetta) (get-state &arguments))
          ($path (file-path $file))
          ($cmd ($cetta "--no-results" "--lang" "petta" "../../../tools/check_lean_export.metta"
                        "--reader" $reader "--policy" "open" "--budget" "5000000" $program $path))
          ((proc:result (proc:exited $status) $_cause $printed $_errors $_capture) (proc:run $cmd ())))
     (parse-tcalc $status $printed)))

; ---- 1. Metadata table and controls.tsv consistency.
(= (count-where $want)
   (let $table (controls)
     (size-atom (collapse (let $row (superpose $table)
                            (if ($want $row) ok (empty)))))))

(= (is-valid ($_f $_q $_r $m $_s436 $_s437 $_sp $_nr $_nv $_nc $_nl $_nre $_na $_tr $_tk $_tc $_tl $_tw $_ta))
   (== $m valid))
(= (is-invalid ($_f $_q $_r $m $_s436 $_s437 $_sp $_nr $_nv $_nc $_nl $_nre $_na $_tr $_tk $_tc $_tl $_tw $_ta))
   (== $m invalid))
(= (split-is $tag ($_f $_q $_r $_m $_s436 $_s437 $sp $_nr $_nv $_nc $_nl $_nre $_na $_tr $_tk $_tc $_tl $_tw $_ta))
   (== $sp $tag))

!(test (size-atom (controls)) 24)
!(test (count-where is-valid) 14)
!(test (count-where is-invalid) 10)
!(test (count-where (split-is stock-unsoundness)) 2)
!(test (count-where (split-is edition-completeness)) 4)
!(test (count-where (split-is level-completeness)) 3)
!(test (count-where (split-is agreement)) 15)

; Every row in controls.tsv matches the corresponding control entry's file, question, role,
; mathematical status, stock leanchecker 4.36/4.37.1 behavior, and split class.
(= (sym-text $s) (str:concat $s ""))
(= (tsv-rows)
   (let (cons $_header $data) (rows (fs:read-lines "controls.tsv")) $data))
(= (tsv-key $row)
   (let ($file $q $role $_ver $math $s436 $s437 $_nat $_tc $_mm0 $split $_reason) $row
     ($file $q $role $math $s436 $s437 $split)))
(= (spec-key ($file $q $role $math $s436 $s437 $split $_nr $_nv $_nc $_nl $_nre $_na $_tr $_tk $_tc $_tl $_tw $_ta))
   ($file (sym-text $q) (sym-text $role) (sym-text $math) (sym-text $s436) (sym-text $s437) (sym-text $split)))
!(test (map-atom (tsv-rows) $r (tsv-key $r))
       (map-atom (controls) $c (spec-key $c)))

; The independent translation records absence of evidence separately.
; Its live check is available as test-lean-kernel-controls-mm0.
(= (recorded-mm0 ($file $_q $_role $_ver $math $_436 $_437 $_native $_computed $result $_split $_why))
   (case ($math $result)
     ((("valid" "accept") right)
      (("invalid" "reject") right)
      (("invalid" "decline") right)
      ($other ($file $other)))))
!(test (tally (map-atom (tsv-rows) $r (recorded-mm0 $r))) (24 ()))

; ---- 2. Live check of all 24 controls on native (--lang lean --profile open --explain).
(= (check-native-one ($file $_q $_r $_m $_s436 $_s437 $_sp
                      $nr $nv $nc $nl $nre $na
                      $_tr $_tk $_tc $_tl $_tw $_ta))
   (let $got (run-native $file)
     (if (== $got ($nr $nv $nc $nl $nre $na))
         right
         ($file native $got))))

!(test (let $table (controls)
         (tally (collapse (let $row (superpose $table) (check-native-one $row)))))
       (24 ()))

; ---- 3. Live check of all 24 controls on computed Transform kernel (default transform reader).
(= (check-tcalc-one $reader ($file $_q $_r $_m $_s436 $_s437 $_sp
                             $_nr $_nv $_nc $_nl $_nre $_na
                             $tr $tk $tc $tl $tw $ta))
   (let $got (run-tcalc $reader $file)
     (if (== $got ($tr $tk $tc $tl $tw $ta ()))
         right
         ($file $reader $got))))

!(test (let $table (controls)
         (tally (collapse (let $row (superpose $table) (check-tcalc-one "transform" $row)))))
       (24 ()))

; ---- 4. Exact reader parity between transform reader and json reader across all 24 controls.
!(test (let $table (controls)
         (tally (collapse (let $row (superpose $table) (check-tcalc-one "json" $row)))))
       (24 ()))
