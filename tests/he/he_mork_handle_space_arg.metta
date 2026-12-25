; HE generic space operations accept MORK space handles when mork-space-sugar is enabled.
!(import! &self (library mork))
!(pragma! mork-space-sugar on)
!(let $h (mork:new-space)
  (let $_ (add-atom $h (fact 1))
    (collapse (match $h (fact $x) $x))))
