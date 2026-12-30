; A printer has a queue of requests. A different office determines
; when its operator may print. Either one can change while we wait.
!(import! &self port)

; First wait for the office. Give out the worker only after installing
; a watch on that exact approval. An interrupted worker keeps its old
; watch even when the office issues another approval.
(= (listen $office $request $queue $step)
   (case (port:proposal $office $request)
     ((unauthorized unauthorized)
      (revoked revoked)
      (changed-theory changed-theory)
      ($permit
        (let $job (work:live (port:await $queue $step))
          (case (work:watch $job $request $permit)
            ((watching (Armed $job))
             ($why (let $_ (work:cancel $job) $why)))))))))

(= (post $where $what)
   (let $grant (world:grant $where (quote (Rule (read (gate)) $what)))
     (commit $grant (propose $grant))))
(= (operator $job)
   (let (Page ((Armed $next)) complete) (take $job 1) $next))

!(bind! &hall (world:new (quote ((gate)))))
!(bind! &queue (world:new (quote
  ((gate) (whenever (n. (clauses (take (print n)) (make (printed n)))))))))
!(bind! &permission (world:grant &hall (quote (Rule (read (open)) (,)))))
!(bind! &fire (world:grant &queue (quote (Transform ((step one)) (observe printed)))))
!(bind! &a (work:live (listen &hall &permission &queue &fire)))
!(bind! &b (work:live (listen &hall &permission &queue &fire)))
!(take &a 1)
!(take &b 1)
!(post &queue (print 7))
!(take &b 1)
!(post &hall (open))

; Two workers, one request. The one visited first gets the first job.
!(bind! &y (operator &b))
!(bind! &x (operator &a))
!(take &x 1 (Dispatches tree 512))
!(take &y 1 (Dispatches tree 512))

; Revoke permission after the next message but before the next visit.
!(post &queue (print 9))
!(world:revoke &hall &permission)
!(take &y 1 (Dispatches tree 512))
!(world:facts &queue)

; A newly authorized operator can use the same standing handler.
!(bind! &next (world:grant &hall (quote (Rule (read (open)) (,)))))
!(bind! &c (work:live (listen &hall &next &queue &fire)))
!(bind! &z (operator &c))
!(take &z 1 (Dispatches tree 512))
!(take &y 1)
!(work:cancel &y)
!(world:facts &queue)
