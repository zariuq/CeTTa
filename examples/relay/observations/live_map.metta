!(include "live_stations.metta")

; A proposal is private to the owner. Check the stations before
; resuming the proof and again at publication. An editor starting
; after the last check makes the ticket stale before writing.
(= (finish-at $east $west $world $study $proposal)
   (case ((status $east) (status $west))
     (((current current)
       (let (Proposal $_m $_claim $job $g $ticket) $proposal
         (case (guest:visit $job 2000000)
           (((Report ((accepted)) (Unproved $n) (Withheld 0) (Waiting 0))
             (deliver $east $west $world $study $g $ticket))
            ($other $other)))))
      ($changed (Withheld $changed)))))

(= (deliver $east $west $world $study $g $ticket)
   (case ((status $east) (status $west) (request $study (At (samples $world))))
     (((current current (Selected $winner))
       (let $installed (filter-atom (world:facts $world) $row (== (car-atom $row) Using))
         (if (== $installed (quote ((Using $winner))))
             (commit $g $ticket) (Withheld changed-program))))
      ($why (Withheld $why)))))

!(bind! &base (learn:study &before &trials matches-map (By instrument)))
!(request &base Comparisons)
!(bind! &chosen (let (Selected $m) (request &base (At (seed west))) $m))
!(bind! &hall (let $m &chosen (world:recorded (quote ((Samples (seed west)) (Slot 3) (Using $m))))))
!(bind! &old (prepare-east &hall &base 3))
!(summary &old)

; No observation, proof or west equation changes.
!(edit-helper &hall &chosen &east twice step)
!(edit-helper &hall &chosen &west twice step)
!(finish-at &left &right &hall &base &old)
!(bind! &next (let (Read $c) (refresh &left) $c))
!(bind! &still (let (Kept $c) (refresh &right) $c))
!(bind! &after (let (Resolved $xs) (resolve-pair &next &still &ambiguous) $xs))
!(bind! &revised (update-one &base &before &after))
!(request &revised Comparisons)
!(chosen (request &revised (Why (seed west))))

; Compare at every withdrawal, using new station queries as well.
!(bind! &a (listen-to &east &names))
!(bind! &b (listen-to &west &names))
!(bind! &fresh (let (Resolved $xs) (resolve-pair &a &b &ambiguous)
   (learn:study $xs &trials matches-map (By instrument))))
!(request &fresh Comparisons)
!(map-atom (quote (() (seed) (west) (seed west))) $ids
    (== (request &fresh (Why $ids)) (request &revised (Why $ids))))
!(bind! &winner (let (Selected $m) (request &revised (At (seed west))) $m))
!(switch-phase &hall (Editing) (Using &winner))
!(let (Proposal $_m $_claim $job $_g $_ticket) &old
    (Earlier (publish &old) (work:cancel $job)))
!(bind! &new (prepare-east &hall &revised 3))
!(summary &new)
!(finish-at &next &still &hall &revised &new)
!(let (Proposal $_m $_claim $job $_g $_ticket) &new (work:cancel $job))
!(filter-atom (world:facts &hall) $row (not (== (car-atom $row) Using)))
!(map-atom (&next &still &a &b) $col (release $col))
!(map-atom (&fresh &revised &base) $study (request $study Close))
