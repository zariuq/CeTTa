; Night watch: should we open a local investigation on Ada's behalf?
; All jobs, records, mailboxes and actions in this example are simulated.
!(import! &self watch)
!(import! &self desk)
!(import! &self desk (watch:document watch:order))
!(import! &self relay (reverse))
!(import! &self image)
!(import-as! &self evidence ev)
!(import! &self skill)
!(import! &self set)
!(import! &self relation)
!(import! &self theory)
!(import-as! &self superposition sp)
!(import-as! &self language lang)

; A sparse record and a record with its job pointer look the same
; at depth one. At depth three we can also see a commit ticket.
!(bind! &log (() (0) (1) (2) (4)))
!(bind! &sent (Monitor 0 ((1 2) (1) (3) (1)) (0 3 4 3)))
!(bind! &lost (Monitor 0 ((1 2) (1) (3) (1)) (0 1 2 2)))
!(bind! &scene (Models &log &sent &lost))
!(bind! &menu (watch:menu &scene))

; Change the tariff program. Keeping the same prices does not give a
; new implementation the old program's identity or an old permission.
!(bind! &alt (watch:invoice))
; Two simply typed programs. Their pointwise identity is a judgment
; in the dependent language; a line needs the named path reading.
!(let* (($t (quote (Pi i Nat Nat))) ($f (watch:upfront)) ($g &alt))
   (map-atom (quote ($f $g)) $p
      (theory:check SimpleFunctions (quote (simpleHas $p $t)) 60000)))
!(bind! &art (watch:derive &alt 1500000))
!(bind! &revised (watch:review &alt &art 1500000))
!(TariffChange (car-atom &revised)
   (== (watch:upfront) &alt)
   (watch:review (watch:upfront) &art 1500000))
; This derivation uses induction, J and the function line, not reversal.
!(let (Tariff $code $why (Rules $rules)) &revised
    (Uses (ev:has $rules NatElim) (ev:has $rules Eliminate)
          (ev:has $rules FunctionLine) (ev:has $rules ReverseLine)))
!(watch:review-without &alt &art 1500000 (FunctionLine))

; An affine conjecture is fitted from six examples of the old tariff,
; tested on length six, stored as a module and checked at use on the new tariff.
!(bind! &learned (watch:learn (watch:upfront) 6))
!(bind! &fast (watch:prepare &learned))
!(bind! &source (image:read (skill:image &learned)))
!(bind! &named (image:named &source))
!(bind! &archive (new-space))
!(bind! &hash (image:store &archive (image:pack &named)))
!(Learned (skill:evidence &learned)
    (module:query (image:lookup &archive &hash) (quote (sequence 6)))
    (watch:price &alt 6))
!(map-atom (metta pystyle spoken atoms) $view (watch:roundtrip &named $view))

!(bind! &proposals (watch:offers &revised &fast &menu))

; A draft pricing language reads the same fields twice. A fresh draw
; at each use produces a fictitious shallow, five-tick plan. Correct
; the demand rule and rerun the identical question before ranking.
!(bind! &guest (lang:compile (desk:language)))
!(bind! &ask (desk:estimates &proposals))
!(bind! &draft (answers:values (reify (lang:run &guest &ask))))
!(Draft (sort-atom &draft) (desk:aligned &proposals &draft))
!(lang:change &guest (quote (Demand Consult (seq fn))) (quote (Demand Consult (seq fn arg))))
!(bind! &actual (answers:values (reify (lang:run &guest &ask))))
!(Corrected (sort-atom &actual))
!(bind! &plans (desk:aligned &proposals &actual))

; A local appraisal changes the order of experiments. Both histories
; contain two reports of distress. Neither supplies Ada's approval.
!(bind! &ordinary (watch:appraise Mina Ada quiet (Pain Joy Pain)))
!(bind! &prompt (watch:appraise Mina Ada quiet (Pain Pain Joy)))
!(bind! &choice (watch:choose &plans 3 10 (watch:strategy &ordinary)))
!(Appraisals &ordinary &prompt)
!(Agenda (watch:summary &choice)
         (watch:summary (watch:choose &plans 3 10 (watch:strategy &prompt)))
         (watch:summary (watch:choose &plans 2 6 (watch:strategy &prompt))))

; Recover compatible states at this depth as an ordered-pair relation.
; The request checks their dependent witnesses in the same order.
!(let (Slice $pairs $relation) (watch:relation &choice 128)
    (Pairs $pairs (set:member (relation:pair 1 2) $relation)
                  (set:member (relation:pair 2 1) $relation)))

; A representation of a choice, not a live grant. Start two reviews
; of the same request; the second must get its own permission.
!(let (Mailbox $k $a) (mail:new) (let $_ (bind! &ada $k) (bind! &to-ada $a)))
(= (ask-ada $plan)
   (watch:open Ada &scene (Limits 3 10) $plan &alt &art 1500000 &to-ada (0 2 2 1)))
!(bind! &first (ask-ada &choice))
!(watch:propose &first)
!(watch:reply &first &ada Yes)
!(bind! &selected (watch:propose &first))
!(watch:reply &first &ada Withdraw)
!(watch:commit &first &selected)
!(let $events (cdr-atom (watch:history &first))
    (let (Event $step $parents $note) (car-atom (reverse $events)) (LastAttempt $note)))
!(bind! &second (ask-ada &choice))
!(watch:propose &second)
!(watch:reply &second &ada Yes)
!(bind! &approved (watch:propose &second))
!(bind! &result (watch:commit &second &approved))
!(Receipt &result (watch:commit &second &approved))

; The same report keeps coming from the timer. Forward the actual
; contribution, not a threshold count of indistinguishable reminders.
!(bind! &feed (search (desk:stream &result)))
!(work:schedule &feed dfs)
!(let (Page $messages $status) (take &feed 4 300)
    (Earlier (map-atom $messages (From $origin $data) $origin) $status))
!(work:schedule &feed fifo)
!(bind! &contribution (let (Page ((From contributor $claim)) $more) (take &feed 1 300) $claim))
!(Contributor (== &contribution &result))
!(work:cancel &feed)
; A review request crosses vocabularies. Searching only the positive
; literal misses the proof. Rescheduling the same work preserves both
; rewrite orders here.
!(bind! &desk (watch:document &contribution))
!(bind! &order (watch:order Ada))
!(count (reify (sp:search &desk &order sp:positive)))
!(bind! &work (search (sp:search &desk &order sp:keep)))
!(take &work 1 1)
!(work:view &work)
!(work:schedule &work dfs)
!(bind! &one (take &work 1 60000))
!(work:schedule &work fifo)
!(bind! &two (take &work 1 60000))
!(let* (((Page ($a) $x) &one) ((Page ($b) $y) &two))
    (Reviews $x $y (desk:compare &desk &order $a $b)))
; Two slots. Any two tasks can coexist; three cannot. An alternative
; schedule can be explored on a copy, using only the copy's grants.
!(bind! &hall (let (Page ($a) $x) &one (desk:publish &desk &contribution $a)))
!(bind! &a (desk:assign &hall &contribution review))
!(bind! &b (desk:assign &hall &contribution translate))
!(bind! &c (desk:assign &hall &contribution audit))
!(preview (propose (Joint 4 &a &b)))
!(preview (propose (Joint 4 &a &c)))
!(preview (propose (Joint 4 &b &c)))
!(propose (Joint 12 &a &b &c))
!(bind! &pair (Joint 4 &a &b))
!(bind! &ticket (propose &pair))
!(bind! &copy (world:fork &hall))
!(bind! &z (desk:assign &copy &contribution audit))
!(bind! &sim-a (desk:assign &copy &contribution review))
!(bind! &sim-b (desk:assign &copy &contribution translate))
!(commit (Joint 4 &sim-a &sim-b) &ticket)
!(let (Offers $t) (propose &z) (commit &z $t))
!(commit &pair &ticket)
!(commit &pair &ticket)
!(remove-atom &desk (quote (Equation translate (Wire $x) (Local $x))))
!(let* (((Page ($a) $x) &one) ((Page ($b) $y) &two))
    (Withdrawn (sp:verify &desk &order $a) (sp:verify &desk &order $b)
               (match &desk (Pos inbox $claim) $claim)))

; The worker changes: it may now retry indefinitely. The closest
; remembered method no longer works. Keep the surviving method, but
; do not silently authorize a more intrusive scan.
!(bind! &retry (Models &log &sent (Monitor 0 ((1 2) (1) (2 3) (1)) (0 1 2 2))))
!(bind! &hits (watch:recall 2 (Limits 2 9) &plans))
!(let (Ranked $xs $no) &hits
     (map-atom $xs (Hit $distance $slot $key $offer)
        (Suggestion $distance $key (watch:applicable &scene $offer) (watch:applicable &retry $offer))))
!(watch:request Ada &retry (Limits 3 10) &choice &alt &art 1500000)
!(bind! &current (watch:offers &revised &fast (watch:menu &retry)))
!(watch:summary (watch:choose &current 2 9 (watch:strategy &prompt)))
!(watch:summary (watch:choose &current 3 9 (watch:strategy &prompt)))
