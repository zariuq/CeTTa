; Reading the release and the permissions of a block are separate steps.
!(import! &self "lean_kernel_writer.metta")
!(start)

(= (compiler $version) (JsonPair "lean" (JsonObject ((JsonPair "version" $version)))))
!(refused "compiler labels disagree"
  (collapse (kernel:select-format "3.1.0" ((compiler "4.36.0") (compiler "4.37.1")))))
!(answers "the historical quotient uses its parameter"
  (collapse (kernel:do (WrittenLevel (kernel:u-v)) QuotLevel)) (Param 0))
!(answers "a historical version" (collapse (kernel:do Release "4.36.0")) Historical)
!(refused "a prefix without a build" (collapse (kernel:do Release "4.37.")))
!(refused "an unsupported build" (collapse (kernel:do Release "4.37.12")))
!(answers "a release with a commit"
  (collapse (kernel:do Release "4.37.1, commit 0123456789abcdef0123456789abcdef01234567")) Intermediate)
!(refused "short commit" (collapse (kernel:do Release "4.37.1, commit 0123456789abcdef0123456789abcdef0123456")))
!(refused "long commit" (collapse (kernel:do Release "4.37.1, commit 0123456789abcdef0123456789abcdef012345678")))
!(refused "wrong separator" (collapse (kernel:do Release "4.37.1, permit 0123456789abcdef0123456789abcdef01234567")))
!(refused "not hexadecimal" (collapse (kernel:do Release "4.37.1, commit 0123456789abcdef0123456789abcdef0123456z")))
!(answers "absent permissions" (collapse (kernel:reader ((JsonObject ())))) ReadType)
(= (bearing) ((JsonObject ((JsonPair "hasLargeElim" false)))))
!(add-atom &kernel:constants (Constant 10 () 11))
!(refused "the edition cannot change after publication" (collapse (kernel:reader (bearing))))
!(remove-atom &kernel:constants (Constant 10 () 11))
!(answers "the first block selects permissions" (collapse (kernel:reader (bearing))) ReadFeatures)
!(answers "the selection persists" (collapse (kernel:revision)) Declared)
!(answers "the declared quotient has a lower bound of one"
  (collapse (kernel:do (WrittenLevel (kernel:u-v)) QuotLevel)) (Max (Succ Zero) (Param 0)))

!(hear-entry "in" 1 "str" (JsonObject ((JsonPair "pre" 0) (JsonPair "str" "F"))))
!(hear-entry "ie" 0 "sort" 0)
(= (read-features $eta) (kernel:do ReadFeatures (feature-record $eta)))
(= (feature-record $eta)
   (JsonObject
     ((JsonPair "name" 1) (JsonPair "levelParams" (JsonArray ())) (JsonPair "type" 0)
      (JsonPair "all" (JsonArray (1))) (JsonPair "ctors" (JsonArray ()))
      (JsonPair "numParams" 0) (JsonPair "numIndices" 0) (JsonPair "numNested" 0)
      (JsonPair "isRec" false) (JsonPair "isImpredicative" false) (JsonPair "isK" false)
      (JsonPair "hasProjections" false) (JsonPair "hasEta" $eta)
      (JsonPair "hasLargeElim" true) (JsonPair "isUnsafe" false))))
!(refused "a block without its recursor fails before any Types witness"
  (collapse (kernel:families (JsonObject
    ((JsonPair "types" (JsonArray ((feature-record false))))
     (JsonPair "ctors" (JsonArray ())) (JsonPair "recs" (JsonArray ())))))))
!(holds "read the actual bits"
   (collapse (let (Type $_n $_d () (Says $_cs 0 0 0 false (Features false false false false true)))
               (read-features false) true)))
!(refused "a feature flag must be Boolean" (collapse (read-features 1)))

(= (bits $imp $k $proj $eta $large) (Features $imp $k $proj $eta $large))
(= (plain) (bits false false false false false))
(= (row $props) (Type 1 constant (2) (Says (1) 0 0 0 false $props)))
(= (test-member $props $rec)
   (kernel:do (MemberFeatures false false false $rec) (row $props)))
!(refused "a disabled projection has no result" (collapse (kernel:projection (plain) false 0)))
!(answers "a historical recursive family" (collapse (kernel:projection false true 0)) false)
!(refused "a historical reflexivity claim must match the computed flag"
   (collapse (kernel:attribute false true)))
!(answers "a historical index" (collapse (kernel:projection false false 1)) false)
!(refused "impredicative types live in Prop"
   (collapse (kernel:ceiling (Succ Zero) (bits true false false false false))))
!(answers "projection in an impredicative type" (collapse (kernel:can-project true true (2) 0)) false)
!(answers "an indexed projection" (collapse (kernel:can-project false true (2) 1)) false)
!(answers "two constructors" (collapse (kernel:can-project false true (2 3) 0)) false)
!(refused "mixed impredicativity" (collapse (test-member (bits true false false false false) false)))
!(refused "mixed K" (collapse (test-member (bits false true false false false) false)))
!(refused "mixed elimination" (collapse (test-member (bits false false false false true) false)))
!(answers "projection checks the member's constructors"
   (collapse (kernel:do (MemberFeatures false false false false)
              (Type 1 constant () (Says (1) 0 0 0 false (bits false false true false false))))) false)
!(answers "recursive eta" (collapse (test-member (bits false false true true false) true)) false)
!(answers "eta without projections" (collapse (test-member (bits false false false true false) false)) false)
!(answers "record eta" (collapse (test-member (bits false false true true false) false)) true)

; The auxiliary family gets its K and projection permissions from the
; earlier container. Its own type position selects the computation test.
(= (container) (kernel:node (Const 21 ())))
!(add-atom &kernel:inductives (Inductive 21 (Says (21) 0 0 0 false (Features false true false false false)) (22)))
!(answers "a primary family" (collapse (kernel:computes (10) 0 (container))) true)
!(answers "the first nested family is already guarded" (collapse (kernel:computes (10) 1 (container))) false)
!(answers "a container must agree about K"
   (collapse (kernel:do (ContainerFeatures (plain)) (Family h (container) 0 Zero))) false)
!(holds "matching K" (collapse (kernel:do (ContainerFeatures (bits false true false false false))
                                        (Family h (container) 0 Zero))))
!(add-atom &kernel:inductives (Inductive 25 (Says (25) 1 0 0 false (Features false false true true true)) (26)))
!(answers "the restored projection cannot observe an impredicative block"
   (collapse (kernel:container-allows (bits true false false false false) 25 0)) false)
!(answers "the same projection at an ordinary data block"
   (collapse (kernel:container-allows (plain) 25 0)) true)
!(answers "the restored projection needs an unindexed type"
   (collapse (kernel:container-allows (plain) 25 1)) false)
!(answers "the historical check has no declared permissions"
   (collapse (kernel:container-allows false 25 1)) true)
(= (one) (Built 0 0 () () () () ()))
(= (test-permissions $families $built $flags)
   (kernel:permissions Zero $families ((row $flags)) () $built false $flags))
!(refused "all members are checked"
   (collapse (kernel:permissions Zero (f) ((row (bits false false false true false))) () () false (plain))))
!(refused "all auxiliary permissions are checked"
   (collapse (kernel:permissions Zero (f g) ((row (plain))) ((Family h (container) 0 Zero)) () false (plain))))
!(refused "K needs a constructor" (collapse (test-permissions (f) () (bits false true false false false))))
!(refused "impredicative elimination" (collapse (test-permissions (f) () (bits true false false false true))))
!(refused "several types cannot eliminate this way"
   (collapse (test-permissions (f g) () (bits false false false false true))))
!(refused "several constructors" (collapse (test-permissions (f) ((one) (one)) (bits false false false false true))))
!(refused "a singleton still needs K or eta" (collapse (test-permissions (f) ((one)) (bits false false false false true))))
!(answers "elimination through K"
   (collapse (test-permissions (f) ((one)) (bits false true false false true))) (Permissions true true true))
!(answers "elimination through eta"
   (collapse (test-permissions (f) ((one)) (bits false false true true true))) (Permissions true false true))

; Even if a malformed catalog says an indexed family has eta, a local
; Rebuild step must still check that the index count is zero.
(= (indexed)
   (let* (($p (kernel:node (Sort Zero))) ($t (kernel:node (Pi $p $p)))
          ($q (kernel:node (Const 31 ()))) ($a (kernel:node (App $q $p)))
          ($c (kernel:node (Const 32 ()))) ($x (kernel:node (Const 33 ())))
          ($_type (add-atom &kernel:constants (Constant 31 () $t)))
          ($_ctor (add-atom &kernel:constants (Constant 32 () $a)))
          ($_row (add-atom &kernel:inductives
             (Inductive 31 (Says (31) 0 1 0 false (Features false false true true true)) (32))))
          ($_left (add-atom &kernel:lines (Line 11 () $x $x $a)))
          ($_right (add-atom &kernel:lines (Line 12 () $c $c $a))))
     (kernel:derive (Rebuild 11 12))))
!(refused "Rebuild requires zero indices" (collapse (indexed)))
; Structural refusals do not depend on a particular candidate proof.
(= (shape $flags $ctors $recs)
   (let true (kernel:block-shape ((row $flags)) $ctors $recs) true))
(= (descriptor $nt) (Recursor 3 text () (Says (1) 0 $nt 1 0 false)))
!(holds "consistent block" (collapse (shape (plain) (ctor) ((descriptor 1)))))
!(refused "orphan constructor" (collapse (shape (plain) (ctor extra) ((descriptor 1)))))
!(refused "missing recursor" (collapse (shape (plain) (ctor) ())))
!(refused "wrong motive count" (collapse (shape (plain) (ctor) ((descriptor 2)))))
!(refused "large and impredicative" (collapse (shape (bits true false false false true) (ctor) ((descriptor 1)))))
!(refused "eta without projections" (collapse (shape (bits false false false true false) (ctor) ((descriptor 1)))))
!(holds "nested family adds a motive and a recursor"
  (collapse (kernel:block-shape ((Type 1 constant (2) (Says (1) 0 0 1 true false))) (ctor)
    ((descriptor 2) (Recursor 4 text () (Says (1) 0 2 2 0 false))))))
!(refused "K needs one constructor record"
   (collapse (let true (kernel:block-shape
      ((Type 1 constant () (Says (1) 0 0 0 false (bits false true false false false))))
      () ((descriptor 1))) true)))
!(refused "K excludes nested families"
   (collapse (let true (kernel:block-shape
      ((Type 1 constant (2) (Says (1) 0 0 1 true (bits false true false false false))))
      (ctor) ((descriptor 2) (descriptor 2))) true)))
(= (pair-shape $names $np $nested $flag)
   (kernel:block-shape ((Type 1 c () (Says (1 2) 1 0 0 true false))
                        (Type 2 d () (Says $names $np 0 $nested $flag false)))
      () ((Recursor 3 t () (Says (1 2) 1 2 0 0 false)) (Recursor 4 t () (Says (1 2) 1 2 0 0 false)))))
!(holds "common metadata in a mutual block" (collapse (pair-shape (1 2) 1 0 true)))
!(refused "inconsistent order" (collapse (pair-shape (2 1) 1 0 true)))
!(refused "inconsistent parameters" (collapse (pair-shape (1 2) 0 0 true)))
!(refused "inconsistent nested count" (collapse (pair-shape (1 2) 1 1 true)))
!(refused "inconsistent recursion flag" (collapse (pair-shape (1 2) 1 0 false)))
!(refused "recursor names a different block"
   (collapse (shape (plain) (ctor) ((Recursor 3 text () (Says (2) 0 1 1 0 false))))))
!(refused "recursor and block disagree on parameter count"
   (collapse (shape (plain) (ctor) ((Recursor 3 text () (Says (1) 1 1 1 0 false))))))
!(summary permissions)
