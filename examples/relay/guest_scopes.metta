; Which letters can cross the boundary? Two writers send the same
; closed term. The third refers to a binder outside both seals.
!(import! &self guest)
!(bind! &letters "Module Letters {
  Theory Notes() {
    Types { Term; }
    Terms {
      Ink . |- \"ink\" : Term;
      Paper . |- \"paper\" : Term;
      Posted . |- \"posted\" : Term;
      Abs . ^x.p:[Term -> Term] |- \"abstract\" p : Term;
      Seal . p:Term |- \"seal\" p : Term;
    }
    Judgments { copy(Term) -> (Term); write(Term) -> (Term); }
    Inferences {
      Copy . t:Term |- copy(t,t);
      Enclose . |- write(\"Ink\",\"Seal\"(\"Abs\"(^x.x)));
      Capture . |- write(\"Ink\",\"Abs\"(^x.\"Seal\"(\"Seal\"(x))));
      Again . |- write(\"Ink\",\"Seal\"(\"Abs\"(^x.x)));
    }
    Rewrites {
      Bad . |- \"Ink\" ~> \"Abs\"(^x.\"Seal\"(\"Seal\"(x)));
      Good . |- \"Ink\" ~> \"Seal\"(\"Abs\"(^x.x));
      Forget . |- \"Abs\"(^x.\"Seal\"(\"Seal\"(x))) ~> \"Paper\";
      Save . |- \"Seal\"(\"Abs\"(^x.x)) ~> \"Paper\";
      Post . |- \"Seal\"(\"Abs\"(^x.x)) ~> \"Posted\";
    }
  }
}")
!(bind! &service (guest:scoped &letters "Notes" (quote (("Seal" 0)))))
(= (ask $q) (let (Guest $id $v $f) &service ($f $q)))

; Each occurrence keeps its own article. Even a genuine guest proof
; must satisfy the receiver's scope rule.
!(case (ask (quote (Query Infer (write Ink) 60000)))
   (((Inferred $id $claim $proof)
      (let $review (ask (quote (Query (Replay $proof) $claim 60000)))
        (Letter (index-atom $claim 2) (== $review (Checked $id)))))
    ($other $other)))

!(bind! &outside (quote (Abs (fn x (Seal (Seal x))))))
!(bind! &inside (quote (Seal (Abs (fn y y)))))
!(let $t &outside (ask (quote (Query Infer (copy $t) 60000))))
!(let $t &outside (ask (quote (Proof Find "Term" Ink ~> $t 60000))))
!(let* (($t &inside)
        ((Proved $id $w) (ask (quote (Proof Find "Term" Ink ~> $t 60000)))))
   (== (ask (quote (Proof (Replay $w) "Term" Ink ~> $t 60000))) (Checked $id)))

; The first route goes through the captured letter. The receiver finds
; another route to Paper and can show why it skipped the first one.
!(let (Search (Proved $id $w) (Avoided $why) (Work $n))
      (ask (quote (Proof Explore "Term" Ink ~>* Paper 60000)))
   (Route $why (== (ask (quote (Proof (Replay $w) "Term" Ink ~>* Paper 60000))) (Checked $id))))
!(car-atom (ask (quote (Proof Find "Term" Ink ~>* Posted 60000))))
