import Lean

set_option Elab.async false

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

open Lean Meta

-- Lean's own kernel stops here after a little work. Ours computes on and refuses.
set_option maxHeartbeats 500

run_meta do
  let type ← mkEq (← mkAppM ``fib #[mkNatLit 10000]) (mkNatLit 100000)
  addDecl <| .thmDecl { name := `wrong, levelParams := [], type, value := ← mkEqRefl (mkNatLit 100000) }
