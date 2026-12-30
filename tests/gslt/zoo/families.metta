; Each family names the source theory followed by its unchanged copy and
; the extra inferences or rewrites in each variant, in declaration order.
(= (zoo:families)
   ("Choice" "Evaluation" "Aliases" "Movement" "Scopes" "Binders" "Ledgers" "Mimics" "Limits"))

(= (zoo:path $family)
   (let $name (if (== $family "Aliases") "Evaluation" $family)
     (str:join "" ("tests/gslt/zoo/" $name ".module"))))

(= (zoo:family "Limits")
   ("tests/tcalc/modules/gslt/LocalFacts.module" "After"
    (("Flip" ()) ("Mirror" ("Copy")) ("Shadow" ("Negate")))))
(= (zoo:family "Choice")
   ("tests/gslt/petta/Answers.module" "Answers"
    (("Choices" ()) ("Accountant" ("CarbonCopy")) ("Optimist" ("Consolation"))
     ("Understudy" ("Encore")) ("Pickpocket" ("Loot")) ("Bureaucrat" ("Permit")))))
(= (zoo:family "Evaluation")
   ("tests/gslt/petta/SmallPeTTa.module" "Small"
    (("Small" ()) ("Shredder" ("Unseal")) ("Sleepwalker" ("Drowse")) ("Gambler" ("Guess")))))
(= (zoo:family "Aliases")
   ("tests/gslt/zoo/Evaluation.module" "Backwards"
    (("Backwards" ()) ("Forgery" ("Spoof")))))
(= (zoo:family "Movement")
   ("tests/gslt/petta/Steps.module" "Steps"
    (("Steps" ()) ("Lenient" ("AlsoB")) ("Shortcut" ("Express"))
     ("Both" ("Express" "AlsoB")) ("Stutter" ("EchoBA")))))
(= (zoo:family "Scopes")
   ("tests/tcalc/modules/gslt/LocalFacts.module" "ScopeChoice"
    (("Notebook" ()) ("Graffiti" ("Public")) ("Amnesiac" ("Guess")) ("Gossip" ("Stay")))))
(= (zoo:family "Binders")
   ("tests/tcalc/modules/gslt/FullLambda.module" "FullLambda"
    (("Lambda" ()) ("Brood" ("Hatch")) ("Narcissus" ("Mirror")))))
(= (zoo:family "Ledgers")
   ("tests/gslt/petta/Names.module" "Bags"
    (("Books" ()) ("Overpaid" ("AgainL")) ("Overdrawn" ("AgainR"))
     ("Balanced" ("AgainR" "AgainL")) ("Laundered" ("AgainL" "AgainB")))))
(= (zoo:family "Mimics")
   ("langdef/basis/SmallPeTTaExtended.module" "SmallPeTTaValue"
    (("Stock" ()) ("Echo" ("EchoHead")) ("Diet" ("Swallow"))
     ("Food" ("Leak")) ("Fed" ("Swallow" "Leak")))))
