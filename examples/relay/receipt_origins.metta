; Two independent theories, each with a host-supplied MM0 library.
; Reject an unrelated specification before loading the right one.
; Compare statements and declaration identities separately. The shared
; name here denotes an axiom in the source theory, not a derived proof.
!(import-as! &self mm0kernel mm0)

(= (probe $theory $bits $wrong $spec)
   (let* (($failed (mm0:load-mmb $theory $bits $wrong))
          ($after (mm0:stats $theory))
          ($loaded (mm0:load-mmb $theory $bits $spec)))
     (case ($failed $after $loaded)
       ((((mm0:refused "REFUSED" $why $where) (Mm0Stats 0 0 0 $bytes)
          (mm0:loaded $sorts $terms $statements))
         (Loaded $sorts $terms $statements))
        ($bad (Unexpected $bad))))))

!(let* (($left (mm0:theory))
        ($right (mm0:theory))
        ($a (probe $left &left-bits &left-wrong &left-spec))
        ($b (probe $right &right-bits &right-wrong &right-spec))
        ($x (mm0:theorem $left strLitRefl))
        ($y (mm0:theorem $right strLitRefl)))
   (Origins $a $b
     (EqualStatements (== (mm0:statement $x) (mm0:statement $y)))
     (SameDeclaration (mm0:same-declaration $x $y))
     (Repeat (mm0:same-declaration $x (mm0:theorem $left strLitRefl)))))
