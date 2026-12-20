prelude
set_option inductive.autoPromoteIndices false
universe u

-- All three arguments are indices. Quotient initialization depends
-- on the reflexivity type, independently of the recursor telescope.
inductive Eq : {α : Sort u} → α → α → Prop where
  | diagonal {α : Sort u} (a : α) : Eq a a

init_quot
