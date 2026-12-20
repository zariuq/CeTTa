; Generic SQLite-free byte storage. MeTTa owns record encodings, indexes,
; queries, transitions and durable application receipts.
; The directory already exists durably and is private to the owner.
(: __cetta_lib_store_open (-> String String Atom))
(: __cetta_lib_store_snapshot (-> Atom Atom))
(: __cetta_lib_store_view_info (-> Atom Atom))
(: __cetta_lib_store_view_clone (-> Atom Atom))
(: __cetta_lib_store_check_view (-> Atom Atom Atom))
(: __cetta_lib_store_program_watch_open (-> Atom))
(: __cetta_lib_store_program_watch_clone (-> Atom Atom))
(: __cetta_lib_store_program_watch_check (-> Atom Atom))
(: __cetta_lib_store_commit_guarded (-> Atom Atom Atom Atom Atom))
(: __cetta_lib_store_space_view (-> Atom String Atom))
(: __cetta_lib_store_space_workspace (-> Atom String Atom))
(: __cetta_lib_store_space_edit (-> Atom String Atom Atom Atom))
(: __cetta_lib_store_space_changes (-> Atom Atom String Atom))
(: __cetta_lib_store_space_query_open (-> Atom String Atom Atom Atom))
(: __cetta_lib_store_space_point_query_open (-> Atom String Atom Atom Atom))
(: __cetta_lib_store_space_query_next (-> Atom Number Number Number Atom))
(: __cetta_lib_store_space_query_checkpoint (-> Atom Atom))
(: __cetta_lib_store_space_query_cancel (-> Atom Atom))
(: __cetta_lib_store_space_query_info (-> Atom Atom))
(: __cetta_lib_store_commit (-> Atom Atom Atom Atom))
(: __cetta_lib_store_batch_open (-> Atom Atom Number Atom))
(: __cetta_lib_store_batch_add (-> Atom Atom Atom))
(: __cetta_lib_store_batch_info (-> Atom Atom))
(: __cetta_lib_store_commit_batch (-> Atom Atom Atom Atom))
(: __cetta_lib_store_commit_scoped (-> Atom Atom Atom Atom Atom Atom))
(: __cetta_lib_store_get (-> Atom String Number Atom))
(: __cetta_lib_store_blob_open (-> Atom String Atom))
(: __cetta_lib_store_blob_read (-> Atom Number Number Atom))
(: __cetta_lib_store_scan_open (-> Atom Atom Atom Atom))
(: __cetta_lib_store_scan_reverse_open (-> Atom Atom Atom Atom))
(: __cetta_lib_store_scan_next (-> Atom Number Atom))
(: __cetta_lib_store_recover (-> Atom Atom))
(: __cetta_lib_store_compact (-> Atom Atom))
(: __cetta_lib_store_collect (-> Atom Atom))
(: __cetta_lib_store_backup (-> Atom String Atom))
(: __cetta_lib_store_close (-> Atom Atom))
(: __cetta_lib_store_value_byte_limit (-> Atom Atom))
(: __cetta_lib_store_encode (-> Atom Atom))
(: __cetta_lib_store_decode (-> String Atom))
(: __cetta_lib_store_key_i64 (-> Number Atom))
(: __cetta_lib_store_key_to_i64 (-> String Atom))
(: __cetta_lib_store_scalar_order (-> Atom Atom Atom))
(: __cetta_lib_store_scalar_range (-> Atom Atom Atom Atom))
(: __cetta_lib_store_integer_window (-> Atom Atom Atom))

(= (store:scalar-order $left $right)
   (__cetta_lib_store_scalar_order $left $right))
(= (store:scalar-range $value $lower $upper)
   (__cetta_lib_store_scalar_range $value $lower $upper))
(= (store:integer-window $lower $upper)
   (__cetta_lib_store_integer_window $lower $upper))

(= (store:open $path $mode)
   (__cetta_lib_store_open $path $mode))
(= (store:snapshot $store)
   (__cetta_lib_store_snapshot $store))
; Captured coordinates only; this neither takes a new snapshot nor validates
; a publisher or a later transaction's read dependencies.
(= (store:view-info $view)
   (__cetta_lib_store_view_info $view))
; Independent owning handle to this captured root, not a newer snapshot.
(= (store:view-clone $view)
   (__cetta_lib_store_view_clone $view))
(= (store:check-view $store $view)
   (__cetta_lib_store_check_view $store $view))
(= (store:space-point-query-open $view $key $pattern $template)
   (__cetta_lib_store_space_point_query_open $view $key $pattern $template))
(= (store:program-watch-open)
   (__cetta_lib_store_program_watch_open))
(= (store:program-watch-clone $watch)
   (__cetta_lib_store_program_watch_clone $watch))
(= (store:program-watch-check $watch)
   (__cetta_lib_store_program_watch_check $watch))
(= (store:commit-guarded $store $view $watch $ops)
   (__cetta_lib_store_commit_guarded $store $view $watch $ops))
; The named metadata record is (StoreSpaceV1 prefix occurrence-count), encoded
; with store:encode in the same captured store as the atom rows. Each value
; under prefix is one CAV1 atom and its key is the occurrence identity. The
; resulting read-only Space owns its snapshot independently of the handles.
(= (store:space-view $view $metadata-key)
   (__cetta_lib_store_space_view $view $metadata-key))
; A local editable Space over the same captured root. Ordinary add/remove and
; match operate on its workspace; publication still uses the MeTTa commit path.
; Copies retain storage through their arenas. store:close revokes aliases.
(= (store:space-workspace $view $metadata-key)
   (__cetta_lib_store_space_workspace $view $metadata-key))
; Call BODY once with an ordinary edit Space. Only a complete answer bag can
; yield a delta. The temporary Space is closed before returning on every path.
; WATCH is sealed to the completed influencing reads for guarded publication.
(= (store:space-edit $view $metadata-key $body $watch)
   (__cetta_lib_store_space_edit $view $metadata-key $body $watch))
(= (store:space-changes $space $view $metadata-key)
   (__cetta_lib_store_space_changes $space $view $metadata-key))
; A request-owned cursor over that same captured Space/matcher. Query syntax
; is held data; row templates are instantiated without evaluation. Sequence
; retries replay the last offered row until the next sequence is requested.
; Checkpoint between pages/work quanta to retire earlier arena allocations.
(: store:space-query-open (-> %Undefined% String Atom Atom %Undefined%))
(= (store:space-query-open $view $metadata-key $pattern $template)
   (__cetta_lib_store_space_query_open $view $metadata-key $pattern $template))
(= (store:space-query-next $query $sequence $transitions $maximum-bytes)
   (__cetta_lib_store_space_query_next $query $sequence $transitions $maximum-bytes))
(= (store:space-query-checkpoint $query)
   (__cetta_lib_store_space_query_checkpoint $query))
(= (store:space-query-cancel $query)
   (__cetta_lib_store_space_query_cancel $query))
(= (store:space-query-info $query)
   (__cetta_lib_store_space_query_info $query))
(= (store:commit $store $view $ops)
   (__cetta_lib_store_commit $store $view $ops))
; Volatile operation data, staged through bounded messages, then published
; once through the same captured-view owner. Close discards an uncommitted batch.
(= (store:batch-open $store $view $maximum-bytes)
   (__cetta_lib_store_batch_open $store $view $maximum-bytes))
(: store:batch-add (-> %Undefined% Atom %Undefined%))
(= (store:batch-add $batch $ops)
   (__cetta_lib_store_batch_add $batch $ops))
(= (store:batch-info $batch)
   (__cetta_lib_store_batch_info $batch))
(= (store:commit-batch $store $view $batch)
   (__cetta_lib_store_commit_batch $store $view $batch))
(= (store:commit-scoped $store $view $reads $writes $ops)
   (__cetta_lib_store_commit_scoped $store $view $reads $writes $ops))
(= (store:get $view $key $bytes)
   (__cetta_lib_store_get $view $key $bytes))
(= (store:blob-open $view $key)
   (__cetta_lib_store_blob_open $view $key))
(= (store:blob-read $reader $offset $count)
   (__cetta_lib_store_blob_read $reader $offset $count))
(= (store:scan-open $view $lower $upper)
   (__cetta_lib_store_scan_open $view $lower $upper))
(= (store:scan-reverse-open $view $lower $upper)
   (__cetta_lib_store_scan_reverse_open $view $lower $upper))
(= (store:scan-next $scan $position)
   (__cetta_lib_store_scan_next $scan $position))
(= (store:recover $store)
   (__cetta_lib_store_recover $store))
(= (store:compact $store)
   (__cetta_lib_store_compact $store))
(= (store:collect $store)
   (__cetta_lib_store_collect $store))
; Captured revision -> self-contained store in an empty private directory.
; UNKNOWN needs destination recovery; never overwrite or silently retry.
(= (store:backup $view $destination)
   (__cetta_lib_store_backup $view $destination))
(= (store:close $handle)
   (__cetta_lib_store_close $handle))
; CAV1 convenience codec, with the existing portable-wire bounds. Large
; payloads stay available through raw byte values and verified blob readers.
(= (store:encode $value)
   (__cetta_lib_store_encode $value))
(= (store:decode $bytes)
   (__cetta_lib_store_decode $bytes))
; Fixed-width signed integer order embedding; schema/layout belongs to callers.
(= (store:key-i64 $integer)
   (__cetta_lib_store_key_i64 $integer))
(= (store:key->i64 $bytes)
   (__cetta_lib_store_key_to_i64 $bytes))

; Older engines have no byte-policy primitive; their historical policy stays
; usable. The host selects a newer policy before loading the program.
(: store:value-byte-limit (-> Number))
(= (store:value-byte-limit)
   (let $limit (__cetta_lib_store_value_byte_limit ())
     (if (== (get-metatype $limit) Grounded) $limit 1048576)))

(: __cetta_lib_store_space_query_source (-> Atom Atom Atom Atom))
(: store:space-query-source (-> %Undefined% Atom Atom %Undefined%))
(= (store:space-query-source $space $pattern $template)
  (__cetta_lib_store_space_query_source $space $pattern $template))

(: __cetta_lib_store_compact_act (-> Atom Atom))
(: __cetta_lib_store_storage_info (-> Atom Atom))
(: __cetta_lib_store_compact_act_open (-> Atom Number Atom))
(: __cetta_lib_store_compact_act_step (-> Atom Number Atom))
(: __cetta_lib_store_compact_act_info (-> Atom Atom))
(= (store:compact-act $owner) (__cetta_lib_store_compact_act $owner))
(= (store:storage-info $view) (__cetta_lib_store_storage_info $view))
(= (store:compact-act-open $owner $memory) (__cetta_lib_store_compact_act_open $owner $memory))
(= (store:compact-act-step $job $work) (__cetta_lib_store_compact_act_step $job $work))
(= (store:compact-act-info $job) (__cetta_lib_store_compact_act_info $job))

(: __cetta_lib_store_source_open (-> Atom Atom))
(: store:source-open (-> %Undefined% %Undefined%))
(= (store:source-open $space) (__cetta_lib_store_source_open $space))

(: __cetta_lib_store_source_info (-> Atom Atom))
(: store:source-info (-> %Undefined% %Undefined%))
(= (store:source-info $source) (__cetta_lib_store_source_info $source))

(: __cetta_lib_store_source_scan (-> Atom Atom))
(: store:source-scan (-> %Undefined% %Undefined%))
(= (store:source-scan $source) (__cetta_lib_store_source_scan $source))

(: __cetta_lib_store_source_candidates (-> Atom Atom Atom))
(: store:source-candidates (-> %Undefined% Atom %Undefined%))
(= (store:source-candidates $source $pattern) (__cetta_lib_store_source_candidates $source $pattern))

(: __cetta_lib_store_candidate_clone (-> Atom Atom Atom))
(: store:candidate-clone (-> %Undefined% Atom %Undefined%))
(= (store:candidate-clone $cursor $mode) (__cetta_lib_store_candidate_clone $cursor $mode))

(: __cetta_lib_store_candidate_next (-> Atom Atom Atom Atom))
(: store:candidate-next (-> %Undefined% Atom Atom %Undefined%))
(= (store:candidate-next $cursor $sequence $work) (__cetta_lib_store_candidate_next $cursor $sequence $work))

(: __cetta_lib_store_candidate_read (-> Atom Atom Atom Atom Atom Atom))
(: store:candidate-read (-> %Undefined% Atom Atom Atom Atom %Undefined%))
(= (store:candidate-read $cursor $sequence $part $offset $bytes) (__cetta_lib_store_candidate_read $cursor $sequence $part $offset $bytes))

(: __cetta_lib_store_candidate_cancel (-> Atom Atom))
(: store:candidate-cancel (-> %Undefined% %Undefined%))
(= (store:candidate-cancel $cursor) (__cetta_lib_store_candidate_cancel $cursor))

(: __cetta_lib_store_source_open_view (-> Atom Atom Atom))
(: store:source-open-view (-> %Undefined% %Undefined% %Undefined%))
(= (store:source-open-view $view $metadata) (__cetta_lib_store_source_open_view $view $metadata))

(: __cetta_lib_store_source_view (-> Atom Atom))
(: store:source-view (-> %Undefined% %Undefined%))
(= (store:source-view $source) (__cetta_lib_store_source_view $source))

(: __cetta_lib_store_source_space (-> Atom Atom))
(: store:source-space (-> %Undefined% %Undefined%))
(= (store:source-space $source) (__cetta_lib_store_source_space $source))

(: __cetta_lib_store_source_context (-> Atom Atom))
(: store:source-context (-> %Undefined% %Undefined%))
(= (store:source-context $source) (__cetta_lib_store_source_context $source))

(: __cetta_lib_store_remote_adopt (-> Atom Atom Atom))
(: store:remote-adopt (-> %Undefined% %Undefined% %Undefined%))
(= (store:remote-adopt $connection $timeout) (__cetta_lib_store_remote_adopt $connection $timeout))

(: __cetta_lib_store_remote_capture (-> Atom Atom Atom))
(: store:remote-capture (-> %Undefined% %Undefined% %Undefined%))
(= (store:remote-capture $owner $collection) (__cetta_lib_store_remote_capture $owner $collection))

(: __cetta_lib_store_remote_context (-> Atom Atom))
(: store:remote-context (-> %Undefined% %Undefined%))
(= (store:remote-context $owner) (__cetta_lib_store_remote_context $owner))

(: __cetta_lib_store_remote_call (-> Atom Atom Atom Atom))
(: store:remote-call (-> %Undefined% %Undefined% %Undefined% %Undefined%))
(= (store:remote-call $owner $operation $arguments) (__cetta_lib_store_remote_call $owner $operation $arguments))

(: __cetta_lib_store_source_edit (-> Atom Atom Atom Atom))
(: store:source-edit (-> %Undefined% %Undefined% %Undefined% %Undefined%))
(= (store:source-edit $source $body $watch) (__cetta_lib_store_source_edit $source $body $watch))

(: __cetta_lib_store_remote_publish (-> Atom Atom Atom Atom))
(: store:remote-publish (-> %Undefined% %Undefined% %Undefined% %Undefined%))
(= (store:remote-publish $source $proposal $watch) (__cetta_lib_store_remote_publish $source $proposal $watch))

(: __cetta_lib_store_remote_related (-> Atom Atom Atom))
(: store:remote-related (-> %Undefined% %Undefined% %Undefined%))
(= (store:remote-related $source $collection) (__cetta_lib_store_remote_related $source $collection))
(: __cetta_lib_store_remote_observation (-> Atom Atom))
(: store:remote-observation (-> %Undefined% %Undefined%))
(= (store:remote-observation $source) (__cetta_lib_store_remote_observation $source))

(: __cetta_lib_store_remote_start (-> Atom Atom Atom Atom))
(: store:remote-start (-> %Undefined% %Undefined% %Undefined% %Undefined%))
(= (store:remote-start $owner $operation $arguments) (__cetta_lib_store_remote_start $owner $operation $arguments))
(: __cetta_lib_store_remote_use (-> Atom Atom Atom Atom))
(: store:remote-use (-> %Undefined% %Undefined% %Undefined% %Undefined%))
(= (store:remote-use $resource $operation $arguments) (__cetta_lib_store_remote_use $resource $operation $arguments))

(: __cetta_lib_store_owner_clone (-> Atom Atom))
(: store:owner-clone (-> %Undefined% %Undefined%))
(= (store:owner-clone $owner) (__cetta_lib_store_owner_clone $owner))
(: __cetta_lib_store_candidate_packet (-> Atom Number Atom Atom))
(: store:candidate-packet (-> %Undefined% Number Atom %Undefined%))
(= (store:candidate-packet $cursor $sequence $part) (__cetta_lib_store_candidate_packet $cursor $sequence $part))
(: __cetta_lib_store_commit_batch_guarded (-> Atom Atom Atom Atom Atom))
(: store:commit-batch-guarded (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined%))
(= (store:commit-batch-guarded $owner $view $watch $batch) (__cetta_lib_store_commit_batch_guarded $owner $view $watch $batch))

(: __cetta_lib_store_remote_start_from (-> Atom Atom Atom Atom))
(: store:remote-start-from (-> %Undefined% Atom Atom %Undefined%))
(= (store:remote-start-from $resource $operation $arguments) (__cetta_lib_store_remote_start_from $resource $operation $arguments))

(: __cetta_lib_store_source_single (-> Atom Atom Atom))
(: store:source-single (-> Atom Atom %Undefined%))
(= (store:source-single $fact $identity) (__cetta_lib_store_source_single $fact $identity))

(: __cetta_lib_store_remote_source_start (-> Atom Atom Atom Atom))
(: store:remote-source-start (-> %Undefined% Atom Atom %Undefined%))
(= (store:remote-source-start $source $operation $arguments) (__cetta_lib_store_remote_source_start $source $operation $arguments))

(: __cetta_lib_store_view_domain (-> Atom Atom))
(: store:view-domain (-> %Undefined% %Undefined%))
(= (store:view-domain $view) (__cetta_lib_store_view_domain $view))

(: __cetta_lib_store_index_operations (-> Atom Atom Atom Atom Atom Atom))
(: store:index-operations (-> %Undefined% Atom Atom Atom Atom %Undefined%))
(= (store:index-operations $view $indexes $key $delta $operation)
  (__cetta_lib_store_index_operations $view $indexes $key $delta $operation))

(: __cetta_lib_store_verify (-> Atom Atom))
(: store:verify (-> %Undefined% %Undefined%))
(= (store:verify $store) (__cetta_lib_store_verify $store))

(: __cetta_lib_store_bulk_open (-> Atom Number Atom))
(: store:bulk-open (-> %Undefined% Number %Undefined%))
(= (store:bulk-open $store $budget) (__cetta_lib_store_bulk_open $store $budget))

(: __cetta_lib_store_bulk_put (-> Atom String String Atom))
(: store:bulk-put (-> %Undefined% String String %Undefined%))
(= (store:bulk-put $bulk $key $value) (__cetta_lib_store_bulk_put $bulk $key $value))

(: __cetta_lib_store_bulk_import_kv_file (-> Atom String Atom))
(: store:bulk-import-kv-file (-> %Undefined% String %Undefined%))
(= (store:bulk-import-kv-file $bulk $path) (__cetta_lib_store_bulk_import_kv_file $bulk $path))

(: __cetta_lib_store_bulk_publish (-> Atom Atom Atom))
(: store:bulk-publish (-> %Undefined% %Undefined% %Undefined%))
(= (store:bulk-publish $bulk $verify) (__cetta_lib_store_bulk_publish $bulk $verify))

(: __cetta_lib_store_delta_count (-> String Atom))
(: store:delta-count (-> String %Undefined%))
(= (store:delta-count $bytes) (__cetta_lib_store_delta_count $bytes))

(: __cetta_lib_store_delta_pack (-> Number Atom Atom))
(: store:delta-pack (-> Number %Undefined% %Undefined%))
(= (store:delta-pack $flags $items) (__cetta_lib_store_delta_pack $flags $items))

(: __cetta_lib_store_delta_unpack (-> String Number Atom))
(: store:delta-unpack (-> String Number %Undefined%))
(= (store:delta-unpack $bytes $limit) (__cetta_lib_store_delta_unpack $bytes $limit))

(: __cetta_lib_store_postings_bm25 (-> Atom String Atom Atom Number Number Atom))
(: store:postings-bm25 (-> %Undefined% String %Undefined% %Undefined% Number Number %Undefined%))
(= (store:postings-bm25 $view $prefix $terms $weights $total-docs $limit)
  (__cetta_lib_store_postings_bm25 $view $prefix $terms $weights $total-docs $limit))

