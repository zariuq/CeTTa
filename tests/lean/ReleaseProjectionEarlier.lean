import Lean.Elab.BuiltinEvalCommand

/-! The 4.36 and 4.37 elaborators require an inductive's sort to be
uniformly Prop or uniformly a data sort. Their kernels also allow
these declarations whose fields become proofs with the receiver.
The second projection needs the sort of the first one. -/

open Lean in
run_meta do
  let u := Level.param `u
  let pi (n : Name) (A B : Expr) := Expr.forallE n A B .default
  let lam (n : Name) (A B : Expr) := Expr.lam n A B .default
  let box (a : Expr) := Expr.app (.const `Guard.Box [u]) a
  let mk : Constructor := ⟨`Guard.Box.mk, pi `a (.sort u)
    (pi `x (.bvar 0) (box (.bvar 1)))⟩
  let type : InductiveType := ⟨`Guard.Box, pi `a (.sort u) (.sort u), [mk]⟩
  addDecl (.inductDecl [`u] 1 [type] false)
  let t := pi `a (.sort u) (pi `p (box (.bvar 0)) (.bvar 1))
  let v := lam `a (.sort u) (lam `p (box (.bvar 0)) (.proj `Guard.Box 0 (.bvar 0)))
  addDecl (.defnDecl {
    name := `Guard.unbox, levelParams := [`u], type := t, value := v,
    hints := .regular 1, safety := .safe})

open Lean in
run_meta do
  let u := Level.param `u
  let pi (n : Name) (A B : Expr) := Expr.forallE n A B .default
  let lam (n : Name) (A B : Expr) := Expr.lam n A B .default
  let fiber (a b : Expr) := Expr.app (.app (.const `Guard.Fiber [u]) a) b
  let family := pi `x (.bvar 0) (.sort u)
  let params (b : Expr) := pi `a (.sort u) (pi `b family b)
  let mk : Constructor := ⟨`Guard.Fiber.mk, params (pi `x (.bvar 1)
    (pi `y (.app (.bvar 1) (.bvar 0)) (fiber (.bvar 3) (.bvar 2))))⟩
  let type : InductiveType := ⟨`Guard.Fiber, params (.sort u), [mk]⟩
  addDecl (.inductDecl [`u] 2 [type] false)
  let p := fiber (.bvar 1) (.bvar 0)
  let t := params (pi `p p (.app (.bvar 1) (.proj `Guard.Fiber 0 (.bvar 0))))
  let v := lam `a (.sort u) (lam `b family (lam `p p (.proj `Guard.Fiber 1 (.bvar 0))))
  addDecl (.defnDecl {
    name := `Guard.second, levelParams := [`u], type := t, value := v,
    hints := .regular 1, safety := .safe})

theorem Guard.take (P : Prop) (h : Guard.Box P) : P :=
  Guard.unbox P h

-- This field also occurs as the result index. Both the computation
-- on a constructor and the instance at Prop must have a derivation.
open Lean in
run_meta do
  let u := Level.param `u
  let pi (n : Name) (A B : Expr) := Expr.forallE n A B .default
  let lam (n : Name) (A B : Expr) := Expr.lam n A B .default
  let box (a i : Expr) := Expr.app (.app (.const `Guard.Point [u]) a) i
  let mk : Constructor := ⟨`Guard.Point.mk, pi `a (.sort u)
    (pi `x (.bvar 0) (box (.bvar 1) (.bvar 0)))⟩
  let type : InductiveType := ⟨`Guard.Point, pi `a (.sort u) (pi `i (.bvar 0) (.sort u)), [mk]⟩
  addDecl (.inductDecl [`u] 1 [type] false)
  let t := pi `a (.sort u) (pi `i (.bvar 0) (pi `p (box (.bvar 1) (.bvar 0)) (.bvar 2)))
  let v := lam `a (.sort u) (lam `i (.bvar 0) (lam `p (box (.bvar 1) (.bvar 0))
    (.proj `Guard.Point 0 (.bvar 0))))
  addDecl (.defnDecl {
    name := `Guard.point, levelParams := [`u], type := t, value := v,
    hints := .regular 1, safety := .safe})

theorem Guard.pick (P : Prop) (i : P) (h : Guard.Point P i) : P :=
  Guard.point P i h

theorem Guard.compute.{u} (A : Sort u) (x : A) : Guard.point A x (Guard.Point.mk A x) = x :=
  Eq.refl x

namespace Guard

set_option inductive.autoPromoteIndices false in
inductive Protected (A : Type) : A → Prop where
  | hold (x : A) : Protected A x

def keep (A : Type) (x : A) (_h : Protected A x) : A :=
  x

end Guard

-- The first field determines the type of the second, even when
-- those fields live in different universes.
open Lean in
run_meta do
  let u := Level.param `u
  let v := Level.param `v
  let pi (n : Name) (A B : Expr) := Expr.forallE n A B .default
  let lam (n : Name) (A B : Expr) := Expr.lam n A B .default
  let pack (a b : Expr) := Expr.app (.app (.const `Guard.Pack [u,v]) a) b
  let family := pi `x (.bvar 0) (.sort v)
  let params (b : Expr) := pi `a (.sort u) (pi `b family b)
  let mk : Constructor := ⟨`Guard.Pack.mk, params (pi `x (.bvar 1)
    (pi `y (.app (.bvar 1) (.bvar 0)) (pack (.bvar 3) (.bvar 2))))⟩
  let type : InductiveType := ⟨`Guard.Pack, params (.sort (.max u v)), [mk]⟩
  addDecl (.inductDecl [`u,`v] 2 [type] false)
  let p := pack (.bvar 1) (.bvar 0)
  let t := params (pi `p p (.app (.bvar 1) (.proj `Guard.Pack 0 (.bvar 0))))
  let value := lam `a (.sort u) (lam `b family (lam `p p (.proj `Guard.Pack 1 (.bvar 0))))
  addDecl (.defnDecl {
    name := `Guard.unpack, levelParams := [`u,`v], type := t, value,
    hints := .regular 1, safety := .safe})

theorem Guard.computePair.{u,v} (A : Sort u) (B : A → Sort v) (x : A) (y : B x) :
    Guard.unpack A B (Guard.Pack.mk A B x y) = y :=
  Eq.refl y

-- An unused proposition is itself data. Only the proof of the
-- parameter may be projected. Keep a beta redex in its domain.
open Lean in
run_meta do
  let pi (n : Name) (A B : Expr) := Expr.forallE n A B .default
  let lam (n : Name) (A B : Expr) := Expr.lam n A B .default
  let prop := Expr.sort .zero
  let hidden (a : Expr) := Expr.app (.const `Guard.Hidden []) a
  let viaId := Expr.app (lam `x prop (.bvar 0)) (.bvar 1)
  let mk : Constructor := ⟨`Guard.Hidden.mk, pi `p prop
    (pi `q prop (pi `h viaId (hidden (.bvar 2))))⟩
  let type : InductiveType := ⟨`Guard.Hidden, pi `p prop prop, [mk]⟩
  addDecl (.inductDecl [] 1 [type] false)
  let t := pi `p prop (pi `s (hidden (.bvar 0)) (.bvar 1))
  let v := lam `p prop (lam `s (hidden (.bvar 0)) (.proj `Guard.Hidden 1 (.bvar 0)))
  addDecl (.defnDecl {
    name := `Guard.revealProof, levelParams := [], type := t, value := v,
    hints := .regular 1, safety := .safe})
  addDecl (.defnDecl {
    name := `Guard.keepProp, levelParams := [], type := pi `p prop (pi `s (hidden (.bvar 0)) prop),
    value := lam `p prop (lam `s (hidden (.bvar 0)) (.bvar 1)),
    hints := .regular 1, safety := .safe})
