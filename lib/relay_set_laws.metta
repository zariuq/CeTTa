; The operations receive the particular region's evidence. Importing
; them gives no decision for other propositions or section for other maps.
!(import! &self set-reading (Subsingleton))
!(import! &self identity (cong sym trans))
!(import! &self empty (Void))
!(import! &self hedberg (Decision Found Excluded absurd UIP))

; Local representatives, with a proof at every requested class.
(: Section (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q) (Sort 0))))
   (fn X (fn Q (fn project
     (Sigma choose (Pi y Q X)
       (Pi y Q (Id Q (App project (App choose y)) y))))))))
(: Respects (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
      (Pi Y (Sort 0) (Pi f (Pi x X Y) (Sort 0))))))
   (fn X (fn Q (fn project (fn Y (fn f
      (Pi x X (Pi y X (Pi same (Id Q (App project x) (App project y))
         (Id Y (App f x) (App f y))))))))))))
(: Factors (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
      (Pi Y (Sort 0) (Pi f (Pi x X Y) (Pi g (Pi y Q Y) (Sort 0)))))))
   (fn X (fn Q (fn project (fn Y (fn f (fn g
      (Pi x X (Id Y (App g (App project x)) (App f x)))))))))))
(: Descent (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
      (Pi Y (Sort 0) (Pi f (Pi x X Y) (Sort 0))))))
   (fn X (fn Q (fn project (fn Y (fn f
     (Sigma g (Pi y Q Y)
       (Sigma law (Ref Factors X Q project Y f g)
          (Pi h (Pi y Q Y) (Pi other (Ref Factors X Q project Y f h)
             (Pi y Q (Id Y (App g y) (App h y))))))))))))))
; Universal property for the kernel relation of the projection.
; Equality of extensions is pointwise.
(: Quotient (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q) (Sort 1))))
   (fn X (fn Q (fn project
     (Pi Y (Sort 0) (Pi f (Pi x X Y) (Pi respects (Ref Respects X Q project Y f)
       (Ref Descent X Q project Y f)))))))))
(: split-quotient (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
     (Pi s (Ref Section X Q project) (Ref Quotient X Q project)))))
   (fn X (fn Q (fn project (fn s (fn Y (fn f (fn respects
     (Pair (fn y (App f (App (Fst s) y)))
       (Pair
         (fn x (App (App (App respects (App (Fst s) (App project x))) x)
                      (App (Snd s) (App project x))))
         (fn h (fn other (fn y
           (Ref trans Y (App f (App (Fst s) y))
              (App h (App project (App (Fst s) y))) (App h y)
              (Ref sym Y (App h (App project (App (Fst s) y))) (App f (App (Fst s) y))
                (App other (App (Fst s) y)))
              (Ref cong Q Y h (App project (App (Fst s) y)) y (App (Snd s) y)))))))))))))))))
(: Squash (Definition
   (Pi X (Sort 0) (Pi S (Sort 0) (Pi hide (Pi x X S) (Sort 1))))
   (fn X (fn S (fn hide
     (Sigma mere (Ref Subsingleton S)
       (Pi P (Sort 0) (Pi unique (Ref Subsingleton P) (Pi f (Pi x X P)
          (Ref Descent X S hide P f))))))))))
(: squash-by-quotient (Definition
   (Pi X (Sort 0) (Pi S (Sort 0) (Pi hide (Pi x X S)
      (Pi mere (Ref Subsingleton S) (Pi q (Ref Quotient X S hide)
         (Ref Squash X S hide))))))
   (fn X (fn S (fn hide (fn mere (fn q
     (Pair mere (fn P (fn unique (fn f
        (App (App (App q P) f)
          (fn x (fn y (fn same (App (App unique (App f x)) (App f y)))))))))))))))))
; The law is supplied only for propositions in the indicated family.
(: Decides (Definition
   (Pi I (Sort 0) (Pi P (Pi i I (Sort 0)) (Sort 0)))
   (fn I (fn P (Pi i I (Decision (App P i)))))))
(: classical-at (Definition
   (Pi I (Sort 0) (Pi P (Pi i I (Sort 0)) (Pi d (Ref Decides I P)
      (Pi i I (Pi nn (Pi no (Pi p (App P i) Void) Void) (App P i))))))
   (fn I (fn P (fn d (fn i (fn nn
      (IndG Decision (Params (App P i)) (fn decision (App P i))
        (Cases (Case Found (fn p p)) (Case Excluded (fn no (Ref absurd (App P i) (App nn no)))))
        (Indices) (App d i)))))))))

; Dependent transport and path action built directly from J.
(: transport (Definition
   (Pi A (Sort 0) (Pi B (Pi a A (Sort 0))
      (Pi x A (Pi y A (Pi p (Id A x y) (Pi u (App B x) (App B y)))))))
   (fn A (fn B (fn x (fn y (fn p (fn u
      (J A x (fn z A (fn h (Id A x z) (App B z))) u y p)))))))))
(: apd (Definition
   (Pi A (Sort 0) (Pi B (Pi a A (Sort 0))
      (Pi h (Pi a A (App B a))
         (Pi x A (Pi y A (Pi p (Id A x y)
            (Id (App B y) (Ref transport A B x y p (App h x)) (App h y))))))))
   (fn A (fn B (fn h (fn x (fn y (fn p
      (J A x
         (fn z A (fn r (Id A x z)
            (Id (App B z) (Ref transport A B x z r (App h x)) (App h z))))
         (Refl (App h x)) y p)))))))))
(: transport-const (Definition
   (Pi A (Sort 0) (Pi Y (Sort 0)
      (Pi x A (Pi y A (Pi p (Id A x y) (Pi u Y
         (Id Y (Ref transport A (fn a Y) x y p u) u)))))))
   (fn A (fn Y (fn x (fn y (fn p (fn u
      (J A x
         (fn z A (fn r (Id A x z)
            (Id Y (Ref transport A (fn a Y) x z r u) u)))
         (Refl u) y p)))))))))

; Dependent quotient descent for a family B over the classes Q.
; Preservation transports along each kernel path by J; factorization and
; uniqueness are pointwise and require no UIP, extensionality, or choice.
(: DependentRespects (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
      (Pi B (Pi y Q (Sort 0)) (Pi f (Pi x X (App B (App project x))) (Sort 0))))))
   (fn X (fn Q (fn project (fn B (fn f
      (Pi x X (Pi y X (Pi same (Id Q (App project x) (App project y))
         (Id (App B (App project y))
             (Ref transport Q B (App project x) (App project y) same (App f x))
             (App f y))))))))))))
(: DependentFactors (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
      (Pi B (Pi y Q (Sort 0))
         (Pi f (Pi x X (App B (App project x)))
            (Pi g (Pi y Q (App B y)) (Sort 0)))))))
   (fn X (fn Q (fn project (fn B (fn f (fn g
      (Pi x X (Id (App B (App project x)) (App g (App project x)) (App f x)))))))))))
(: DependentDescent (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
      (Pi B (Pi y Q (Sort 0)) (Pi f (Pi x X (App B (App project x))) (Sort 0))))))
   (fn X (fn Q (fn project (fn B (fn f
      (Sigma g (Pi y Q (App B y))
         (Sigma law (Ref DependentFactors X Q project B f g)
            (Pi h (Pi y Q (App B y)) (Pi other (Ref DependentFactors X Q project B f h)
               (Pi y Q (Id (App B y) (App g y) (App h y))))))))))))))
(: DependentQuotient (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q) (Sort 1))))
   (fn X (fn Q (fn project
      (Pi B (Pi y Q (Sort 0))
         (Pi f (Pi x X (App B (App project x)))
            (Pi respects (Ref DependentRespects X Q project B f)
               (Ref DependentDescent X Q project B f)))))))))
(: split-quotient-dependent (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
      (Pi s (Ref Section X Q project) (Ref DependentQuotient X Q project)))))
   (fn X (fn Q (fn project (fn s (fn B (fn f (fn respects
      (Pair
         (fn y
            (Ref transport Q B (App project (App (Fst s) y)) y
                 (App (Snd s) y) (App f (App (Fst s) y))))
         (Pair
            (fn x
               (App (App (App respects (App (Fst s) (App project x))) x)
                    (App (Snd s) (App project x))))
            (fn h (fn other (fn y
               (Ref trans (App B y)
                  (Ref transport Q B (App project (App (Fst s) y)) y
                       (App (Snd s) y) (App f (App (Fst s) y)))
                  (Ref transport Q B (App project (App (Fst s) y)) y
                       (App (Snd s) y) (App h (App project (App (Fst s) y))))
                  (App h y)
                  (Ref cong (App B (App project (App (Fst s) y))) (App B y)
                     (fn u (Ref transport Q B (App project (App (Fst s) y)) y
                                (App (Snd s) y) u))
                     (App f (App (Fst s) y))
                     (App h (App project (App (Fst s) y)))
                     (Ref sym (App B (App project (App (Fst s) y)))
                        (App h (App project (App (Fst s) y)))
                        (App f (App (Fst s) y))
                        (App other (App (Fst s) y))))
                  (Ref apd Q B h (App project (App (Fst s) y)) y
                       (App (Snd s) y)))))))))))))))))
(: dependent-descent-unique (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
      (Pi B (Pi y Q (Sort 0)) (Pi f (Pi x X (App B (App project x)))
         (Pi d1 (Ref DependentDescent X Q project B f)
            (Pi d2 (Ref DependentDescent X Q project B f)
               (Pi y Q (Id (App B y) (App (Fst d1) y) (App (Fst d2) y))))))))))
   (fn X (fn Q (fn project (fn B (fn f (fn d1 (fn d2
      (App (App (Snd (Snd d1)) (Fst d2)) (Fst (Snd d2))))))))))))
(: dependent-factors-respects (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
      (Pi B (Pi y Q (Sort 0)) (Pi f (Pi x X (App B (App project x)))
         (Pi g (Pi y Q (App B y))
            (Pi law (Ref DependentFactors X Q project B f g)
               (Ref DependentRespects X Q project B f))))))))
   (fn X (fn Q (fn project (fn B (fn f (fn g (fn law (fn x (fn y (fn same
      (Ref trans (App B (App project y))
         (Ref transport Q B (App project x) (App project y) same (App f x))
         (Ref transport Q B (App project x) (App project y) same (App g (App project x)))
         (App f y)
         (Ref cong (App B (App project x)) (App B (App project y))
            (fn u (Ref transport Q B (App project x) (App project y) same u))
            (App f x)
            (App g (App project x))
            (Ref sym (App B (App project x)) (App g (App project x)) (App f x) (App law x)))
         (Ref trans (App B (App project y))
            (Ref transport Q B (App project x) (App project y) same (App g (App project x)))
            (App g (App project y))
            (App f y)
            (Ref apd Q B g (App project x) (App project y) same)
            (App law y)))))))))))))))
; A constant result family needs only ordinary equality. Remove the
; transport introduced by dependent descent using its path law.
(: factors-respects (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
      (Pi Y (Sort 0) (Pi f (Pi x X Y) (Pi g (Pi y Q Y)
         (Pi law (Ref Factors X Q project Y f g) (Ref Respects X Q project Y f))))))))
   (fn X (fn Q (fn project (fn Y (fn f (fn g (fn law (fn x (fn y (fn same
     (Ref trans Y (App f x)
        (Ref transport Q (fn i Y) (App project x) (App project y) same (App f x))
        (App f y)
        (Ref sym Y (Ref transport Q (fn i Y) (App project x) (App project y) same (App f x))
           (App f x) (Ref transport-const Q Y (App project x) (App project y) same (App f x)))
        (Ref dependent-factors-respects X Q project (fn i Y) f g law x y same))))))))))))))

(: quotient-from-dependent (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
      (Pi dq (Ref DependentQuotient X Q project) (Ref Quotient X Q project)))))
   (fn X (fn Q (fn project (fn dq (fn Y (fn f (fn respects
      (App (App (App dq (fn y Y)) f)
         (fn x (fn y (fn same
            (Ref trans Y
               (Ref transport Q (fn a Y) (App project x) (App project y) same (App f x))
               (App f x)
               (App f y)
               (Ref transport-const Q Y (App project x) (App project y) same (App f x))
               (App (App (App respects x) y) same)))))))))))))))
(: DependentSquash (Definition
   (Pi X (Sort 0) (Pi S (Sort 0) (Pi hide (Pi x X S) (Sort 1))))
   (fn X (fn S (fn hide
      (Sigma mere (Ref Subsingleton S)
         (Pi P (Pi y S (Sort 0))
            (Pi unique (Pi y S (Ref Subsingleton (App P y)))
               (Pi f (Pi x X (App P (App hide x)))
                  (Ref DependentDescent X S hide P f))))))))))
(: dependent-squash-by-quotient (Definition
   (Pi X (Sort 0) (Pi S (Sort 0) (Pi hide (Pi x X S)
      (Pi mere (Ref Subsingleton S)
         (Pi q (Ref DependentQuotient X S hide)
            (Ref DependentSquash X S hide))))))
   (fn X (fn S (fn hide (fn mere (fn q
      (Pair mere (fn P (fn unique (fn f
         (App (App (App q P) f)
            (fn x (fn y (fn same
               (App (App (App unique (App hide y))
                         (Ref transport S P (App hide x) (App hide y) same (App f x)))
                    (App f y)))))))))))))))))

; Total-pair path introduction and elimination, transport composition,
; and local path alignment (used only when local UIP on Q is supplied).
(: sigma-eq (Definition
   (Pi A (Sort 0) (Pi B (Pi a A (Sort 0))
      (Pi a1 A (Pi a2 A (Pi b1 (App B a1) (Pi b2 (App B a2)
         (Pi p (Id A a1 a2)
            (Pi q (Id (App B a2) (Ref transport A B a1 a2 p b1) b2)
               (Id (Sigma a A (App B a)) (Pair a1 b1) (Pair a2 b2))))))))))
   (fn A (fn B (fn a1 (fn a2 (fn b1 (fn b2 (fn p (fn q
      (App (App (J A a1
         (fn z A (fn r (Id A a1 z)
            (Pi w (App B z)
               (Pi e (Id (App B z) (Ref transport A B a1 z r b1) w)
                  (Id (Sigma a A (App B a)) (Pair a1 b1) (Pair z w))))))
         (fn w (fn e
            (Ref cong (App B a1) (Sigma a A (App B a)) (fn v (Pair a1 v)) b1 w e)))
         a2 p) b2) q)))))))))))
(: sigma-snd-eq (Definition
   (Pi A (Sort 0) (Pi B (Pi a A (Sort 0))
      (Pi u (Sigma a A (App B a)) (Pi v (Sigma a A (App B a))
         (Pi e (Id (Sigma a A (App B a)) u v)
            (Id (App B (Fst v))
                (Ref transport A B (Fst u) (Fst v)
                     (Ref cong (Sigma a A (App B a)) A (fn w (Fst w)) u v e)
                     (Snd u))
                (Snd v)))))))
   (fn A (fn B (fn u (fn v (fn e
      (J (Sigma a A (App B a)) u
         (fn w (Sigma a A (App B a)) (fn r (Id (Sigma a A (App B a)) u w)
            (Id (App B (Fst w))
                (Ref transport A B (Fst u) (Fst w)
                     (Ref cong (Sigma a A (App B a)) A (fn t (Fst t)) u w r)
                     (Snd u))
                (Snd w))))
         (Refl (Snd u)) v e))))))))
(: transport-trans (Definition
   (Pi A (Sort 0) (Pi B (Pi a A (Sort 0))
      (Pi x A (Pi y A (Pi z A (Pi p (Id A x y) (Pi q (Id A y z) (Pi u (App B x)
         (Id (App B z)
             (Ref transport A B y z q (Ref transport A B x y p u))
             (Ref transport A B x z (Ref trans A x y z p q) u))))))))))
   (fn A (fn B (fn x (fn y (fn z (fn p (fn q (fn u
      (J A y
         (fn w A (fn r (Id A y w)
            (Id (App B w)
                (Ref transport A B y w r (Ref transport A B x y p u))
                (Ref transport A B x w (Ref trans A x y w p r) u))))
         (Refl (Ref transport A B x y p u)) z q)))))))))))
(: transport-align (Definition
   (Pi A (Sort 0) (Pi uip (Ref UIP A) (Pi B (Pi a A (Sort 0))
      (Pi x A (Pi y A (Pi p (Id A x y) (Pi q (Id A x y) (Pi u (App B x)
         (Id (App B y) (Ref transport A B x y p u) (Ref transport A B x y q u))))))))))
   (fn A (fn uip (fn B (fn x (fn y (fn p (fn q (fn u
      (Ref cong (Id A x y) (App B y) (fn r (Ref transport A B x y r u))
           p q (App (App (App (App uip x) y) p) q))))))))))))
(: sigma-transport-eq (Definition
   (Pi A (Sort 0) (Pi uip (Ref UIP A) (Pi B (Pi a A (Sort 0))
      (Pi u (Sigma a A (App B a)) (Pi v (Sigma a A (App B a))
         (Pi e (Id (Sigma a A (App B a)) u v)
            (Pi y A (Pi alpha (Id A (Fst u) y) (Pi beta (Id A (Fst v) y)
               (Id (App B y)
                   (Ref transport A B (Fst u) y alpha (Snd u))
                   (Ref transport A B (Fst v) y beta (Snd v))))))))))))
   (fn A (fn uip (fn B (fn u (fn v (fn e (fn y (fn alpha (fn beta
      (Ref trans (App B y)
         (Ref transport A B (Fst u) y alpha (Snd u))
         (Ref transport A B (Fst u) y
              (Ref trans A (Fst u) (Fst v) y
                   (Ref cong (Sigma a A (App B a)) A (fn w (Fst w)) u v e) beta)
              (Snd u))
         (Ref transport A B (Fst v) y beta (Snd v))
         (Ref transport-align A uip B (Fst u) y alpha
              (Ref trans A (Fst u) (Fst v) y
                   (Ref cong (Sigma a A (App B a)) A (fn w (Fst w)) u v e) beta)
              (Snd u))
         (Ref trans (App B y)
            (Ref transport A B (Fst u) y
                 (Ref trans A (Fst u) (Fst v) y
                      (Ref cong (Sigma a A (App B a)) A (fn w (Fst w)) u v e) beta)
                 (Snd u))
            (Ref transport A B (Fst v) y beta
                 (Ref transport A B (Fst u) (Fst v)
                      (Ref cong (Sigma a A (App B a)) A (fn w (Fst w)) u v e)
                      (Snd u)))
            (Ref transport A B (Fst v) y beta (Snd v))
            (Ref sym (App B y)
               (Ref transport A B (Fst v) y beta
                    (Ref transport A B (Fst u) (Fst v)
                         (Ref cong (Sigma a A (App B a)) A (fn w (Fst w)) u v e)
                         (Snd u)))
               (Ref transport A B (Fst u) y
                    (Ref trans A (Fst u) (Fst v) y
                         (Ref cong (Sigma a A (App B a)) A (fn w (Fst w)) u v e) beta)
                    (Snd u))
               (Ref transport-trans A B (Fst u) (Fst v) y
                    (Ref cong (Sigma a A (App B a)) A (fn w (Fst w)) u v e) beta (Snd u)))
            (Ref cong (App B (Fst v)) (App B y)
               (fn t (Ref transport A B (Fst v) y beta t))
               (Ref transport A B (Fst u) (Fst v)
                    (Ref cong (Sigma a A (App B a)) A (fn w (Fst w)) u v e)
                    (Snd u))
               (Snd v)
               (Ref sigma-snd-eq A B u v e)))))))))))))))

; Any self-map on Q factoring the projection agrees pointwise with the identity.
(: quotient-factors-id-from (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
      (Pi id-d (Ref Descent X Q project Q project)
         (Pi h (Pi y Q Q) (Pi law (Ref Factors X Q project Q project h)
            (Pi y Q (Id Q (App h y) y))))))))
   (fn X (fn Q (fn project (fn id-d (fn h (fn law (fn y
      (Ref trans Q (App h y) (App (Fst id-d) y) y
         (Ref sym Q (App (Fst id-d) y) (App h y)
            (App (App (App (Snd (Snd id-d)) h) law) y))
         (App (App (App (Snd (Snd id-d)) (fn z z))
                   (fn x (Refl (App project x)))) y)))))))))))
(: quotient-factors-id (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
      (Pi q (Ref Quotient X Q project)
         (Pi h (Pi y Q Q) (Pi law (Ref Factors X Q project Q project h)
            (Pi y Q (Id Q (App h y) y))))))))
   (fn X (fn Q (fn project (fn q
      (Ref quotient-factors-id-from X Q project
         (App (App (App q Q) project) (fn a (fn b (fn s s)))))))))))

; A representative chosen on the source descends exactly when it is
; constant on each fibre. The quotient law then gives a section at
; every class, including classes presented without a chosen representative.
(: section-of-descent (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi q (Pi x X Q)
      (Pi quotient (Ref Quotient X Q q)
         (Pi f (Pi x X X) (Pi stays (Pi x X (Id Q (App q (App f x)) (App q x)))
            (Pi d (Ref Descent X Q q X f) (Ref Section X Q q))))))))
   (fn X (fn Q (fn q (fn quotient (fn f (fn stays (fn d
      (Pair (Fst d)
         (Ref quotient-factors-id X Q q quotient (fn y (App q (App (Fst d) y)))
            (fn x (Ref trans Q (App q (App (Fst d) (App q x))) (App q (App f x)) (App q x)
               (Ref cong X Q q (App (Fst d) (App q x)) (App f x) (App (Fst (Snd d)) x))
               (App stays x))))))))))))))
(: section-by-representatives (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi q (Pi x X Q)
      (Pi quotient (Ref Quotient X Q q)
         (Pi f (Pi x X X) (Pi stays (Pi x X (Id Q (App q (App f x)) (App q x)))
            (Pi same (Ref Respects X Q q X f) (Ref Section X Q q))))))))
   (fn X (fn Q (fn q (fn quotient (fn f (fn stays (fn same
     (Ref section-of-descent X Q q quotient f stays (App (App (App quotient X) f) same)))))))))))

; Dependent quotient descent from ordinary Quotient plus local UIP on Q alone
; (no chosen section, global UIP, or function extensionality).
; Descends the graph x |-> (project x, f x) into Sigma y:Q, B y, proves its
; first projection is pointwise the identity, and aligns transported paths by uip.
(: quotient-dependent-by-uip-at (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
      (Pi uip (Ref UIP Q)
         (Pi B (Pi y Q (Sort 0)) (Pi f (Pi x X (App B (App project x)))
            (Pi d (Ref Descent X Q project (Sigma y Q (App B y)) (fn x (Pair (App project x) (App f x))))
               (Pi fst-id (Pi y Q (Id Q (Fst (App (Fst d) y)) y))
                  (Ref DependentDescent X Q project B f)))))))))
   (fn X (fn Q (fn project (fn uip (fn B (fn f (fn d (fn fst-id
      (Pair
         (fn y (Ref transport Q B (Fst (App (Fst d) y)) y (App fst-id y) (Snd (App (Fst d) y))))
         (Pair
            (fn x
               (Ref sigma-transport-eq Q uip B
                    (App (Fst d) (App project x))
                    (Pair (App project x) (App f x))
                    (App (Fst (Snd d)) x)
                    (App project x)
                    (App fst-id (App project x))
                    (Refl (App project x))))
            (fn h (fn other (fn y
               (Ref sigma-transport-eq Q uip B
                    (App (Fst d) y)
                    (Pair y (App h y))
                    (App (App (App (Snd (Snd d)) (fn z (Pair z (App h z))))
                              (fn x (Ref cong (App B (App project x)) (Sigma z Q (App B z))
                                         (fn w (Pair (App project x) w))
                                         (App h (App project x)) (App f x) (App other x))))
                         y)
                    y
                    (App fst-id y)
                    (Refl y)))))))))))))))))
(: quotient-dependent-by-uip-graph (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
      (Pi q (Ref Quotient X Q project) (Pi uip (Ref UIP Q)
         (Pi B (Pi y Q (Sort 0)) (Pi f (Pi x X (App B (App project x)))
            (Pi d (Ref Descent X Q project (Sigma y Q (App B y)) (fn x (Pair (App project x) (App f x))))
               (Ref DependentDescent X Q project B f)))))))))
   (fn X (fn Q (fn project (fn q (fn uip (fn B (fn f (fn d
      (Ref quotient-dependent-by-uip-at X Q project uip B f d
         (Ref quotient-factors-id X Q project q
              (fn z (Fst (App (Fst d) z)))
              (fn x (Ref cong (Sigma z Q (App B z)) Q (fn w (Fst w))
                         (App (Fst d) (App project x))
                         (Pair (App project x) (App f x))
                         (App (Fst (Snd d)) x)))))))))))))))
(: quotient-dependent-by-uip (Definition
   (Pi X (Sort 0) (Pi Q (Sort 0) (Pi project (Pi x X Q)
      (Pi q (Ref Quotient X Q project) (Pi uip (Ref UIP Q)
         (Ref DependentQuotient X Q project))))))
   (fn X (fn Q (fn project (fn q (fn uip (fn B (fn f (fn respects
      (Ref quotient-dependent-by-uip-graph X Q project q uip B f
         (App (App (App q (Sigma y Q (App B y))) (fn x (Pair (App project x) (App f x))))
              (fn x (fn y (fn same
                 (Ref sigma-eq Q B (App project x) (App project y) (App f x) (App f y)
                      same (App (App (App respects x) y) same)))))))))))))))))
