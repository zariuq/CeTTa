#!/usr/bin/env python3
"""Differential verification, algebraic laws (1-6), and negative soundness suite
for Generic GSLT -> Transform modal observation and proof transport.

Default run covers:
  - Representative sample across all 7 authored feature rows (plain/ops,
    freshness/apartness, collections/HashBag/HashSet/Vec/rest, equations,
    higher-order/multi-binders, judgments/inferences, sort parameters) and
    structural + operator-image map columns under declared & compatible frames.
  - Every shrunk regression by name.
  - Laws 1-6 (Identity, Composition, Frames, Signs & Replay,
    rewrites_resp_left, and Hygiene).
  - Negative soundness checks for gslt:check-transform-map (steps & paths)
    covering implicit higher-order binders, universal-vs-fresh (forall/nabla)
    freshness and apartness across rewrites/equations/congruences, collection
    remainders/multiplicity, sort-parameter specialization, and premise swaps.

Pass --full for the expanded matrix, extended mutations, and full hygiene sweep.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field, replace
import json
from pathlib import Path
import re
import subprocess
import sys
import time

from check_authored_judgments import compile_theory
from check_contextual_gslt import run as run_cetta
from guest_derivations import display, execute, forms

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODAL_LIB = ROOT / "lib/tcalc_gslt_modal_maps.metta"
COMP_LIB = ROOT / "lib/tcalc_gslt_transform.metta"


# ---------------------------------------------------------------------------
# Authored self-contained modules (covering all 7 rows + shrunk regressions)
# ---------------------------------------------------------------------------

OP_IMG_CORE = """Module OpImgCore {
  Theory Src() {
    Types { T; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      C . |- "c" : T;
      Wrap . x:T |- "wrap" x : T;
      Pair . x:T, y:T |- "pair" x y : T;
      Trig . x:T |- "trig" x : T;
      Done . |- "done" : T;
    }
    Rewrites {
      Step . |- "A"() ~> "B"();
      WrapCong . x:T, y:T | x ~> y |- "Wrap"(x) ~> "Wrap"(y);
      PickLeft . x:T, y:T |- "Pair"(x, y) ~> x;
      FireTrig . x:T | x ~> "B"() |- "Trig"(x) ~> "Done"();
    }
  }
  Theory Tgt() {
    Types { T; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      C . |- "c" : T;
      Seed . |- "seed" : T;
      Wrap . x:T |- "wrap" x : T;
      Pair . x:T, y:T |- "pair" x y : T;
      Keep . u:T, v:T |- "keep" u v : T;
      Redex . x:T |- "redex" x : T;
      Trig . x:T |- "trig" x : T;
      Done . |- "done" : T;
    }
    Rewrites {
      Step . |- "A"() ~> "B"();
      WrapCong . x:T, y:T | x ~> y |- "Wrap"(x) ~> "Wrap"(y);
      PickLeft . x:T, y:T |- "Pair"(x, y) ~> x;
      PairL . x:T, y:T, z:T | x ~> y |- "Pair"(x, z) ~> "Pair"(y, z);
      PairR . x:T, y:T, z:T | x ~> y |- "Pair"(z, x) ~> "Pair"(z, y);
      KeepRight . u:T, v:T |- "Keep"(u, v) ~> v;
      KeepR . u:T, x:T, y:T | x ~> y |- "Keep"(u, x) ~> "Keep"(u, y);
      RedexCong . x:T, y:T | x ~> y |- "Redex"(x) ~> "Redex"(y);
      FireRedex . x:T |- "Redex"(x) ~> "C"();
      FireTrig . x:T | x ~> "B"() |- "Trig"(x) ~> "Done"();
    }
  }
  Theory PathTarget() {
    Tgt()
    Rewrites {
      FireAlong . x:T | x ~>* "B"() |- "Trig"(x) ~> "Done"();
    }
  }
  theory Src()
}
"""

COPY_TRIGGER = r'(interpret (sorts) (operators ("Trig" "\"Pair\"(\"Trig\"(x), \"Trig\"(x))") ("Done" "\"Pair\"(\"Done\"(), \"Done\"())")) (judgments))'
OP_DUP = '(interpret (sorts) (operators ("Wrap" "\\"Pair\\"(\\"Wrap\\"(x), \\"Wrap\\"(x))")) (judgments))'

FRESH_OP_MOD = """Module FreshOpImg {
  Theory Src() {
    Types { Name; Term; }
    Terms {
      Var . x:Name |- "v" x : Term;
      Lam . ^x.body:[Name -> Term] |- "lam" body : Term;
      Pair . x:Name, t:Term |- "pair" x t : Term;
      Ok . |- "ok" : Term;
      Wrap . t:Term |- "wrap" t : Term;
    }
    Rewrites {
      Apart . a:Name, p:Term | a # p |- "Pair"(a, p) ~> "Ok"();
      WrapCong . x:Term, y:Term | x ~> y |- "Wrap"(x) ~> "Wrap"(y);
    }
  }
  Theory Tgt() {
    Types { Name; Term; }
    Terms {
      Var . x:Name |- "v" x : Term;
      Lam . ^x.body:[Name -> Term] |- "lam" body : Term;
      Pair . x:Name, t:Term |- "pair" x t : Term;
      Flip . t:Term, x:Name |- "flip" t x : Term;
      Ok . |- "ok" : Term;
      Seed . |- "seed" : Term;
      Wrap . t:Term |- "wrap" t : Term;
      Both . x:Term, y:Term |- "both" x y : Term;
      Redex . t:Term |- "redex" t : Term;
    }
    Rewrites {
      Apart . a:Name, p:Term | a # p |- "Pair"(a, p) ~> "Ok"();
      FlipApart . a:Name, p:Term | a # p |- "Flip"(p, a) ~> "Ok"();
      WrapCong . x:Term, y:Term | x ~> y |- "Wrap"(x) ~> "Wrap"(y);
      BothL . x:Term, y:Term, z:Term | x ~> y |- "Both"(x, z) ~> "Both"(y, z);
      BothR . x:Term, y:Term, z:Term | x ~> y |- "Both"(z, x) ~> "Both"(z, y);
      RedexCong . x:Term, y:Term | x ~> y |- "Redex"(x) ~> "Redex"(y);
      FireRedex . x:Term |- "Redex"(x) ~> "Seed"();
    }
  }
  theory Src()
}
"""

FRESH_NONINJ_MOD = """Module FreshNonInj {
  Theory Src() {
    Types { Point; Ans; }
    Terms {
      P1 . |- "p1" : Point;
      P2 . |- "p2" : Point;
      P3 . |- "p3" : Point;
      Check . x:Point, y:Point |- "chk" x y : Ans;
      Done . |- "done" : Ans;
    }
    Judgments { distinct[x : Point, y : Point]; }
    Inferences {
      Distinct . x:Point, y:Point | [Point] x /= y |- distinct(x, y);
    }
    Rewrites {
      DiffStep . x:Point, y:Point | distinct(x, y) |- "Check"(x, y) ~> "Done"();
    }
  }
  Theory Tgt() {
    Types { Point; Ans; }
    Terms {
      Q . |- "q" : Point;
      R . |- "r" : Point;
      Check . x:Point, y:Point |- "chk" x y : Ans;
      Done . |- "done" : Ans;
    }
    Judgments { distinct[x : Point, y : Point]; }
    Inferences {
      Distinct . x:Point, y:Point | [Point] x /= y |- distinct(x, y);
    }
    Rewrites {
      DiffStep . x:Point, y:Point | distinct(x, y) |- "Check"(x, y) ~> "Done"();
    }
  }
  theory Src()
}
"""

BAG_REPEATS_MOD = """Module BagRepeats {
  Theory Base() {
    Types { Place; Marking; }
    Terms {
      A . |- "A" : Place;
      B . |- "B" : Place;
      C . |- "C" : Place;
      D . |- "D" : Place;
      Bag . tokens:HashBag(Place) |- "{" tokens sep(",") "}" : Marking;
      Wrap . m:Marking |- "wrap" m : Marking;
    }
    Rewrites {
      ConsumeAB : "Bag"({(A), (B), ...rest}) ~> "Bag"({(C), (D), ...rest});
      RecycleC : "Bag"({(C), ...rest}) ~> "Bag"({(A), ...rest});
    }
  }
  Theory WithEq() {
    Base()
    Equations { EqAB . |- "A"() = "B"(); }
  }
  Theory Renamed() {
    Types { Token; State; }
    Terms {
      P . |- "P" : Token;
      Q . |- "Q" : Token;
      R . |- "R" : Token;
      S . |- "S" : Token;
      Pool . tokens:HashBag(Token) |- "{" tokens sep(",") "}" : State;
      Box . m:State |- "box" m : State;
    }
    Rewrites {
      ConsumePQ : "Pool"({(P), (Q), ...rest}) ~> "Pool"({(R), (S), ...rest});
      RecycleR : "Pool"({(R), ...rest}) ~> "Pool"({(P), ...rest});
    }
  }
  Theory RenamedWithEq() {
    Renamed()
    Equations { EqPQ . |- "P"() = "Q"(); }
  }
  theory Base()
}
"""

OPEN_COND_MOD = """Module OpenCond {
  Theory ForAllSrc() {
    Types { T; Answer; }
    Terms {
      A . |- "a" : T; B . |- "b" : T; Done . |- "done" : Answer;
      CheckSet . xs:HashSet(T) |- "check" "#{" xs sep(",") "}" : Answer;
    }
    Rewrites {
      Step . |- "A"() ~> "B"();
      CheckA . xs:HashSet(T) | forAll(xs, x, x ~> "B"()) |- "CheckSet"(#{...xs}) ~> "Done"();
    }
  }
  Theory ForAllTgt() {
    Types { T; Answer; }
    Terms {
      A . |- "a" : T; B . |- "b" : T; Done . |- "done" : Answer;
      Seed . |- "seed" : Answer;
      CheckSet . xs:HashSet(T) |- "check" "#{" xs sep(",") "}" : Answer;
      Redex . a:Answer |- "redex" a : Answer;
    }
    Rewrites {
      Step . |- "A"() ~> "B"();
      CheckA . xs:HashSet(T) | forAll(xs, x, x ~> "B"()) |- "CheckSet"(#{...xs}) ~> "Done"();
      RedexCong . x:Answer, y:Answer | x ~> y |- "Redex"(x) ~> "Redex"(y);
      FireRedex . x:Answer |- "Redex"(x) ~> "Seed"();
    }
  }
  theory ForAllSrc()
}
"""

EQ_STRUCT_MOD = """Module EqStruct {
  Theory Base() {
    Types { T; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      C . |- "c" : T;
      D . |- "d" : T;
      Wrap . x:T |- "wrap" x : T;
      Guard . x:T |- "guard" x : T;
      Mark . x:T |- "mark" x : T;
      Lam . ^x.body:[T -> T] |- "lam" body : T;
    }
    Judgments { ok[x : T]; }
    Inferences { OkA . |- ok("A"()); }
    Equations {
      EqAB . |- "A"() = "B"();
      CondEq . x:T | ok(x) |- "Guard"(x) = "Mark"(x);
    }
    Rewrites {
      StepA . |- "A"() ~> "C"();
      StepMark . x:T |- "Mark"(x) ~> "D"();
    }
  }
  Theory AddOp() {
    Base()
    Terms { E . |- "e" : T; }
    Rewrites { StepE . |- "E"() ~> "D"(); }
  }
  Theory AddEq() {
    Base()
    Equations { EqCD . |- "C"() = "D"(); }
  }
  Theory AddBoth() {
    AddOp()
    Equations { EqCD . |- "C"() = "D"(); }
  }
  theory Base()
}
"""

BIND_STRUCT_MOD = """Module BindStruct {
  Theory Base() {
    Types { Key; Expr; }
    Terms {
      A . |- "a" : Expr;
      B . |- "b" : Expr;
      KPair . first:Key, second:Key |- "kpair" first second : Expr;
      Lam . ^x.body:[Expr -> Expr] |- "lam" body : Expr;
      Fixed . ^[x,y].body:[Key -> Key -> Expr] |- "fixed" body : Expr;
      Many . ^[xs].body:[Key* -> Expr] |- "many" body : Expr;
      Block . ^[].body:[Key* -> Expr] |- "block" body : Expr;
      App . f:Expr, a:Expr |- "app" f a : Expr;
    }
    Rewrites {
      Step . |- "A"() ~> "B"();
      Beta . f:Expr -> Expr, v:Expr |- "App"("Lam"(^x.?f[x]), v) ~> ?f[v];
      LamCong : if S ~> T then "Lam"(^.S) ~> "Lam"(^.T);
      Two . |- "Many"(^[u,v]."KPair"(u,v)) ~> "Fixed"(^[a,b]."KPair"(a,b));
      Swap . p:Expr |- "Many"(^[u,v].p) ~> "Block"(^[v,u].p);
    }
  }
  Theory AddOp() {
    Base()
    Terms { C . |- "c" : Expr; }
    Rewrites { Extra . |- "C"() ~> "B"(); }
  }
  Theory Renamed() {
    Types { Id; Term; }
    Terms {
      X . |- "x" : Term;
      Y . |- "y" : Term;
      KTuple . first:Id, second:Id |- "ktuple" first second : Term;
      Abs . ^x.body:[Term -> Term] |- "abs" body : Term;
      Duo . ^[x,y].body:[Id -> Id -> Term] |- "duo" body : Term;
      Bundle . ^[xs].body:[Id* -> Term] |- "bundle" body : Term;
      Group . ^[].body:[Id* -> Term] |- "group" body : Term;
      Apply . f:Term, a:Term |- "apply" f a : Term;
    }
    Rewrites {
      Step2 . |- "X"() ~> "Y"();
      Beta2 . f:Term -> Term, v:Term |- "Apply"("Abs"(^x.?f[x]), v) ~> ?f[v];
      AbsCong : if S ~> T then "Abs"(^.S) ~> "Abs"(^.T);
      Two2 . |- "Bundle"(^[u,v]."KTuple"(u,v)) ~> "Duo"(^[a,b]."KTuple"(a,b));
      Swap2 . p:Term |- "Bundle"(^[u,v].p) ~> "Group"(^[v,u].p);
    }
  }
  theory Base()
}
"""

INF_OP_MOD = """Module InfOpImg {
  Theory Src() {
    Types { T; Ans; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      Run . x:T |- "run" x : Ans;
      Run2 . x:T, y:T |- "run2" x y : Ans;
      Done . |- "done" : Ans;
    }
    Judgments { ok[x : T]; }
    Inferences { OkA . |- ok("A"()); }
    Rewrites {
      Go . x:T | ok(x) |- "Run"(x) ~> "Done"();
      Go2 . x:T, y:T | ok(x) |- "Run2"(x, y) ~> "Done"();
    }
  }
  Theory Tgt() {
    Types { T; Ans; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      Seed . |- "seed" : Ans;
      Run . x:T |- "run" x : Ans;
      FlipRun . y:T, x:T |- "frun" y x : Ans;
      Done . |- "done" : Ans;
      Both . u:Ans, v:Ans |- "both" u v : Ans;
      Redex . a:Ans |- "redex" a : Ans;
    }
    Judgments { ok[x : T]; }
    Inferences { OkA . |- ok("A"()); }
    Rewrites {
      Go . x:T | ok(x) |- "Run"(x) ~> "Done"();
      FlipGo . x:T, y:T | ok(x) |- "FlipRun"(y, x) ~> "Done"();
      BothL . x:Ans, y:Ans, z:Ans | x ~> y |- "Both"(x, z) ~> "Both"(y, z);
      BothR . x:Ans, y:Ans, z:Ans | x ~> y |- "Both"(z, x) ~> "Both"(z, y);
      RedexCong . x:Ans, y:Ans | x ~> y |- "Redex"(x) ~> "Redex"(y);
      FireRedex . x:Ans |- "Redex"(x) ~> "Seed"();
    }
  }
  theory Src()
}
"""

INF_STRUCT_MOD = """Module InfStruct {
  Theory Base() {
    Types { T; Ans; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      Run . x:T |- "run" x : Ans;
      Wrap . a:Ans |- "wrap" a : Ans;
      Done . |- "done" : Ans;
    }
    Judgments { ok[x : T]; }
    Inferences { OkA . |- ok("A"()); }
    Rewrites { Go . x:T | ok(x) |- "Run"(x) ~> "Done"(); }
  }
  Theory Renamed() {
    Types { Item; Out; }
    Terms {
      P . |- "p" : Item;
      Q . |- "q" : Item;
      Exec . x:Item |- "exec" x : Out;
      Hold . a:Out |- "hold" a : Out;
      Fin . |- "fin" : Out;
    }
    Judgments { good[x : Item]; }
    Inferences { GoodP . |- good("P"()); }
    Rewrites { Go2 . x:Item | good(x) |- "Exec"(x) ~> "Fin"(); }
  }
  Theory RenamedEq() {
    Renamed()
    Equations { EqQP . |- "Q"() = "P"(); }
  }
  theory Base()
}
"""

SORT_PARAM_MOD = """Module SortParamDiff {
  Theory Base() {
    Types { Expr; Pair(A,B); }
    Terms {
      Atom . |- "atom" : Expr;
      Other . |- "other" : Expr;
      Mk[A,B] . a:A, b:B |- "mk" a b : Pair(A,B);
      Fst[A,B] . p:Pair(A,B) |- "fst" p : A;
      Wrap . e:Expr |- "wrap" e : Expr;
    }
    Rewrites {
      First[A,B] . x:A, y:B |- "Fst"("Mk"(x, y)) ~> x;
    }
  }
  Theory AddOp() {
    Base()
    Terms { Snd[A,B] . p:Pair(A,B) |- "snd" p : B; }
    Rewrites { Second[A,B] . x:A, y:B |- "Snd"("Mk"(x, y)) ~> y; }
  }
  Theory Ren() {
    Types { Val; Couple(A,B); }
    Terms {
      Atom . |- "atom" : Val;
      Other . |- "other" : Val;
      Build[A,B] . a:A, b:B |- "build" a b : Couple(A,B);
      Left[A,B] . p:Couple(A,B) |- "left" p : A;
      Wrap . e:Val |- "wrap" e : Val;
    }
    Rewrites {
      First2[A,B] . x:A, y:B |- "Left"("Build"(x, y)) ~> x;
    }
  }
  Theory Reorder() {
    Types { Expr; Pair(A,B); }
    Terms {
      Atom . |- "atom" : Expr;
      Other . |- "other" : Expr;
      SwapMk[A,B] . b:B, a:A |- "smk" b a : Pair(A,B);
      Fst[A,B] . p:Pair(A,B) |- "fst" p : A;
      Wrap . e:Expr |- "wrap" e : Expr;
    }
    Rewrites {
      FirstSwap[A,B] . x:A, y:B |- "Fst"("SwapMk"(y, x)) ~> x;
    }
  }
  theory Base()
}
"""

LAW5_MOD = """Module Law5Authored {
  Theory Main() {
    Types { Item; Val; Ans; }
    Terms {
      A . |- "a" : Item;
      B . |- "b" : Item;
      C . |- "c" : Item;
      Zero . |- "zero" : Val;
      ZeroAlias . |- "zalias" : Val;
      One . |- "one" : Val;
      Wrap . x:Item |- "wrap" x : Item;
      Guard . x:Item |- "guard" x : Item;
      Mark . x:Item |- "mark" x : Item;
      Pair . x:Item, y:Item |- "pair" x y : Item;
      Twice . x:Item, y:Item |- "twice" x y : Item;
      Once . x:Item |- "once" x : Item;
      Bind . ^x.body:[Item -> Item] |- "bind" body : Item;
      CheckSet . xs:HashSet(Val) |- "cset" xs : Ans;
      CheckBag . xs:HashBag(Val) |- "cbag" xs : Ans;
      Done . |- "done" : Ans;
    }
    Judgments { ok[x : Item]; }
    Inferences { OkA . |- ok("A"()); }
    Equations {
      EqAB . |- "A"() = "B"();
      EqZ . |- "ZeroAlias"() = "Zero"();
      CondEq . x:Item | ok(x) |- "Guard"(x) = "Mark"(x);
      Diag . x:Item |- "Twice"(x, x) = "Once"(x);
    }
    Rewrites {
      StepA . |- "A"() ~> "C"();
      StepMark . x:Item |- "Mark"(x) ~> "C"();
      StepOnce . x:Item |- "Once"(x) ~> "C"();
      BindCong : if S ~> T then "Bind"(^.S) ~> "Bind"(^.T);
      SetZero : "CheckSet"(#{(Zero)}) ~> "Done"();
      BagTwo : "CheckBag"({(Zero), (Zero)}) ~> "Done"();
    }
  }
  theory Main()
}
"""

NEG_BIND_MOD = """Module NegBind {
  Theory BindSig() {
    Types { Key; Expr; }
    Terms {
      A . |- "a" : Expr;
      KPair . a:Key, b:Key |- "kp" a b : Expr;
      Many . ^[xs].body:[Key* -> Expr] |- "many" body : Expr;
      Block . ^[].body:[Key* -> Expr] |- "block" body : Expr;
      Outer . ^x.body:[Key -> Expr] |- "outer" body : Expr;
      Inner . ^x.body:[Key -> Expr] |- "inner" body : Expr;
      Out . ^x.body:[Key -> Expr] |- "out" body : Expr;
    }
  }
  Theory HoSwapSrc() {
    BindSig()
    Rewrites { Swap . p:Expr |- "Many"(^[u,v].p) ~> "Block"(^[v,u].p); }
  }
  Theory HoSwapNoSwap() {
    BindSig()
    Rewrites { Swap . p:Expr |- "Many"(^[u,v].p) ~> "Block"(^[u,v].p); }
  }
  Theory HoSwapDropOne() {
    BindSig()
    Rewrites { Swap . f:Key -> Expr |- "Many"(^[u,v].?f[u]) ~> "Block"(^[v,u].?f[u]); }
  }
  Theory HoNestedSrc() {
    BindSig()
    Rewrites { Flip . p:Expr |- "Outer"(^x."Inner"(^y.p)) ~> "Out"(^y."Inner"(^x.p)); }
  }
  Theory HoNestedNoFlip() {
    BindSig()
    Rewrites { Flip . p:Expr |- "Outer"(^x."Inner"(^y.p)) ~> "Out"(^x."Inner"(^y.p)); }
  }
  Theory HoEqExchSrc() {
    BindSig()
    Equations { Exch . p:Expr |- "Outer"(^x."Inner"(^y.p)) = "Out"(^y."Inner"(^x.p)); }
  }
  Theory HoEqExchNoFlip() {
    BindSig()
    Equations { Exch . p:Expr |- "Outer"(^x."Inner"(^y.p)) = "Out"(^x."Inner"(^y.p)); }
  }
  theory HoSwapSrc()
}
"""

NEG_FRESH_MOD = """Module NegFresh {
  Theory FreshSig() {
    Types { Name; Term; }
    Terms {
      Var . x:Name |- "v" x : Term;
      A . |- "a" : Term;
      B . |- "b" : Term;
      Pair . a:Name, p:Term |- "pair" a p : Term;
      Triple . a:Name, b:Name, p:Term |- "tri" a b p : Term;
      Tag . a:Name, p:Term |- "tag" a p : Term;
      Mark . a:Name, p:Term |- "mark" a p : Term;
      Box . a:Name, t:Term |- "box" a t : Term;
      Ok . |- "ok" : Term;
    }
  }
  Theory FreshUncondSrc() {
    FreshSig()
    Rewrites { Always . a:Name, p:Term |- "Pair"(a, p) ~> "Ok"(); }
  }
  Theory FreshGuardedTgt() {
    FreshSig()
    Rewrites { Apart . a:Name, p:Term | a # p |- "Pair"(a, p) ~> "Ok"(); }
  }
  Theory FreshOneSrc() {
    FreshSig()
    Rewrites { Apart . a:Name, b:Name, p:Term | a # p |- "Triple"(a, b, p) ~> "Ok"(); }
  }
  Theory FreshWrongVarTgt() {
    FreshSig()
    Rewrites { Apart . a:Name, b:Name, p:Term | b # p |- "Triple"(a, b, p) ~> "Ok"(); }
  }
  Theory FreshExtraPremTgt() {
    FreshSig()
    Rewrites { Apart . a:Name, b:Name, p:Term | a # p, b # p |- "Triple"(a, b, p) ~> "Ok"(); }
  }
  Theory EqUncondFreshSrc() {
    FreshSig()
    Equations { EqTag . a:Name, p:Term |- "Tag"(a, p) = "Mark"(a, p); }
  }
  Theory EqFreshTgt() {
    FreshSig()
    Equations { EqTag . a:Name, p:Term | a # p |- "Tag"(a, p) = "Mark"(a, p); }
  }
  Theory CongUncondFreshSrc() {
    FreshSig()
    Rewrites {
      Step . |- "A"() ~> "B"();
      BoxCong . a:Name, x:Term, y:Term | x ~> y |- "Box"(a, x) ~> "Box"(a, y);
    }
  }
  Theory CongFreshTgt() {
    FreshSig()
    Rewrites {
      Step . |- "A"() ~> "B"();
      BoxCong . a:Name, x:Term, y:Term | a # x, x ~> y |- "Box"(a, x) ~> "Box"(a, y);
    }
  }
  theory FreshUncondSrc()
}
"""

NEG_APART_MOD = """Module NegApart {
  Theory ApartSig() {
    Types { Point; }
    Terms {
      A . |- "a" : Point;
      B . |- "b" : Point;
      Pair . x:Point, y:Point |- "pair" x y : Point;
      Swap . x:Point, y:Point |- "swap" x y : Point;
    }
    Judgments { rel[x : Point, y : Point]; diff[x : Point, y : Point]; }
  }
  Theory ApartUncondSrc() {
    ApartSig()
    Inferences { Always . x:Point, y:Point |- rel(x, y); }
  }
  Theory ApartGuardedTgt() {
    ApartSig()
    Inferences { OnlyDiff . x:Point, y:Point | [Point] x /= y |- rel(x, y); }
  }
  Theory EqUncondApartSrc() {
    ApartSig()
    Inferences { Diff . x:Point, y:Point | [Point] x /= y |- diff(x, y); }
    Equations { EqP . x:Point, y:Point |- "Pair"(x, y) = "Swap"(x, y); }
  }
  Theory EqApartTgt() {
    ApartSig()
    Inferences { Diff . x:Point, y:Point | [Point] x /= y |- diff(x, y); }
    Equations { EqP . x:Point, y:Point | diff(x, y) |- "Pair"(x, y) = "Swap"(x, y); }
  }
  Theory CongUncondApartSrc() {
    ApartSig()
    Inferences { Diff . x:Point, y:Point | [Point] x /= y |- diff(x, y); }
    Rewrites {
      Step . |- "A"() ~> "B"();
      PairCong . x:Point, y:Point, z:Point | x ~> y |- "Pair"(x, z) ~> "Pair"(y, z);
    }
  }
  Theory CongApartTgt() {
    ApartSig()
    Inferences { Diff . x:Point, y:Point | [Point] x /= y |- diff(x, y); }
    Rewrites {
      Step . |- "A"() ~> "B"();
      PairCong . x:Point, y:Point, z:Point | diff(x, z), x ~> y |- "Pair"(x, z) ~> "Pair"(y, z);
    }
  }
  theory ApartUncondSrc()
}
"""

NEG_PETRI_MOD = """Module NegPetri {
  Theory PetriSrc() {
    Types { Place; Marking; }
    Terms {
      A . |- "A" : Place; B . |- "B" : Place; C . |- "C" : Place; D . |- "D" : Place;
      Bag . tokens:HashBag(Place) |- "{" tokens sep(",") "}" : Marking;
    }
    Rewrites {
      ConsumeAB : "Bag"({(A), (B), ...rest}) ~> "Bag"({(C), (D), ...rest});
    }
  }
  Theory PetriDropRest() {
    Types { Place; Marking; }
    Terms {
      A . |- "A" : Place; B . |- "B" : Place; C . |- "C" : Place; D . |- "D" : Place;
      Bag . tokens:HashBag(Place) |- "{" tokens sep(",") "}" : Marking;
    }
    Rewrites {
      ConsumeAB : "Bag"({(A), (B)}) ~> "Bag"({(C), (D)});
    }
  }
  Theory PetriWrongRhs() {
    Types { Place; Marking; }
    Terms {
      A . |- "A" : Place; B . |- "B" : Place; C . |- "C" : Place; D . |- "D" : Place;
      Bag . tokens:HashBag(Place) |- "{" tokens sep(",") "}" : Marking;
    }
    Rewrites {
      ConsumeAB : "Bag"({(A), (B), ...rest}) ~> "Bag"({(C), (C), ...rest});
    }
  }
  theory PetriSrc()
}
"""

NEG_POLY_MOD = """Module NegPolyPrem {
  Theory PolySrc() {
    Types { Expr; Pair(A,B); }
    Terms {
      Atom . |- "atom" : Expr;
      Mk[A,B] . a:A, b:B |- "mk" a b : Pair(A,B);
      Fst[A,B] . p:Pair(A,B) |- "fst" p : A;
    }
    Rewrites { First[A,B] . x:A, y:B |- "Fst"("Mk"(x, y)) ~> x; }
  }
  Theory PolyMonoTgt() {
    Types { Expr; Pair(A,B); }
    Terms {
      Atom . |- "atom" : Expr;
      Mk[A,B] . a:A, b:B |- "mk" a b : Pair(A,B);
      Fst[A,B] . p:Pair(A,B) |- "fst" p : A;
    }
    Rewrites { First . x:Expr, y:Expr |- "Fst"("Mk"(x, y)) ~> x; }
  }
  Theory PremSwapSrc() {
    Types { T; }
    Terms {
      A . |- "a" : T; B . |- "b" : T;
      Echo . x:T |- "echo" x : T;
      Run . x:T, y:T |- "run" x y : T;
      Done . |- "done" : T;
    }
    Rewrites {
      Check . x:T, y:T | "Echo"(x) ~> y |- "Run"(x, y) ~> "Done"();
    }
  }
  Theory PremSwapTgt() {
    Types { T; }
    Terms {
      A . |- "a" : T; B . |- "b" : T;
      Echo . x:T |- "echo" x : T;
      Run . x:T, y:T |- "run" x y : T;
      Done . |- "done" : T;
    }
    Rewrites {
      Check . x:T, y:T | "Echo"(y) ~> x |- "Run"(x, y) ~> "Done"();
    }
  }
  theory PolySrc()
}
"""

NEG_HYP_MOD = """Module NegHypotheses {
  Theory Sig() {
    Types { Point; }
    Terms {
      A . |- "a" : Point;
      B . |- "b" : Point;
    }
    Judgments { basis(Point, Point); holds(Point); kept(Point); check(Point, Point, Point); marked(Point); every(); atA(); }
  }
  Theory Src()     { Sig() Inferences { Check . s:Point, b:Point, r:Point | with basis(s,b) in {holds(r)} |- check(s,b,r); } }
  Theory Wrap()    { Sig() Inferences { Wrap . r:Point | holds(r) |- kept(r); Check2 . s:Point, b:Point, r:Point | with basis(s,b) in {kept(r)} |- check(s,b,r); } }
  Theory More()    { Sig() Inferences { Check2 . s:Point, b:Point, r:Point | with basis(s,b) in {with marked(s) in {holds(r)}} |- check(s,b,r); } }
  Theory NoBasis() { Sig() Inferences { Check2 . s:Point, b:Point, r:Point | holds(r) |- check(s,b,r); } }
  Theory Swapped() { Sig() Inferences { Check2 . s:Point, b:Point, r:Point | with basis(b,s) in {holds(r)} |- check(s,b,r); } }
  Theory OtherR()  { Sig() Inferences { Check2 . s:Point, b:Point, r:Point | with basis(s,b) in {holds(s)} |- check(s,b,r); } }
  Theory GenSrc()  { Sig() Inferences { Gen . | fresh n:Point in {marked(n)} |- every(); } }
  Theory GenWrap() { Sig() Inferences { Copy . x:Point | marked(x) |- kept(x); Gen2 . | fresh n:Point in {kept(n)} |- every(); } }
  Theory GenSrcN() { Sig() Inferences {
    Other . x:Point | [Point] x /= "A"() |- marked(x);
    Gen . | fresh n:Point in {marked(n)} |- every(); } }
  Theory GenAtAN() { Sig() Inferences {
    Other . x:Point | [Point] x /= "A"() |- marked(x);
    Gen2 . | marked("A"()) |- every(); } }
  Theory GenAtBN() { Sig() Inferences {
    Other . x:Point | [Point] x /= "A"() |- marked(x);
    Gen2 . | marked("B"()) |- every(); } }
  theory Sig()
}
"""

# Grow has two possible left heads and a named right head. Step uses the
# same head at both ends. Neither declaration can acquire Green later.
MULTI_READ_MOD = """Module MultiRead {
  Theory Src() {
    Types { A; Index; Ans; }
    Terms {
      First . |- "first" : A;
      Red . items:Vec(A) |- "[" items sep(",") "]" : A ![bare];
      Blue . items:Vec(A) |- "(" items sep(",") ")" : A ![bare];
      Here . |- "here" : Index;
      Go . x:A, y:A |- "go" x y : Ans;
      Done . x:A, y:A |- "done" x y : Ans;
    }
    Judgments { conv(A, A) -> (Index); }
    Formation { A : conv; }
    Inferences {
      BlueFirst . |- conv("Blue"(["First"]), "Blue"(["First"]), "Here");
      RedTwo . |- conv("Red"(["First", "First"]), "Red"(["First", "First"]), "Here");
    }
    Equations {
      Grow . |- ["First"] = "Red"(["First", "First"]);
    }
    Rewrites {
      Advance . x:A, y:A | conv(x, y, "Here") |- "Go"(x, y) ~> "Done"(x, y);
      Step . |- ["First"] ~> ["First", "First"];
    }
  }
  Theory Ext() {
    Src()
    Terms { Green . items:Vec(A) |- "{" items sep(",") "}" : A ![bare]; }
    Inferences {
      GreenTwo . |- conv("Green"(["First", "First"]), "Green"(["First", "First"]), "Here");
    }
  }
  Theory Ren() {
    Types { A; Index; Ans; }
    Terms {
      First . |- "first" : A;
      Crimson . items:Vec(A) |- "[" items sep(",") "]" : A ![bare];
      Azure . items:Vec(A) |- "(" items sep(",") ")" : A ![bare];
      Here . |- "here" : Index;
      Go . x:A, y:A |- "go" x y : Ans;
      Done . x:A, y:A |- "done" x y : Ans;
    }
    Judgments { conv(A, A) -> (Index); }
    Formation { A : conv; }
    Inferences {
      BlueFirst . |- conv("Azure"(["First"]), "Azure"(["First"]), "Here");
      RedTwo . |- conv("Crimson"(["First", "First"]), "Crimson"(["First", "First"]), "Here");
    }
    Equations {
      Grow . |- ["First"] = "Crimson"(["First", "First"]);
    }
    Rewrites {
      Advance . x:A, y:A | conv(x, y, "Here") |- "Go"(x, y) ~> "Done"(x, y);
      Step . |- ["First"] ~> ["First", "First"];
    }
  }
  theory Src()
}
"""


# ---------------------------------------------------------------------------
# Differential runner (hoisted modal:route + direct decide + modal:verify)
# ---------------------------------------------------------------------------

@dataclass
class DiffCase:
    case_id: str
    row: str
    col: str
    frames: str
    src_file: Path
    src_theory: str
    tgt_file: Path
    tgt_theory: str
    hop_list: str
    src_sort: str
    src_term: str
    tgt_sort: str
    tgt_term: str
    formula: str
    tgt_formula: str
    work: int = 28000
    expect_carried: bool | None = None  # True: must carry; False: honest pending ok; None: check soundness
    mid_file: Path | None = None
    mid_theory: str | None = None
    hop1_list: str | None = None
    hop2_list: str | None = None
    check_law1: bool = False
    check_law3: bool = False
    evidence_must_contain: tuple[str, ...] = ()
    evidence_must_not_contain: tuple[str, ...] = ()
    check_same_reading: bool = False
    indexed: bool = False


def stage_expr(path: Path, theory: str) -> str:
    return f'(stage {json.dumps(str(path))} {json.dumps(theory)})'


def id_interp() -> str:
    return '(interpret (sorts) (operators) (judgments))'


def single_hop(tgt_file: Path, tgt_theory: str, interp: str | None = None) -> str:
    return f'(LCons (to {stage_expr(tgt_file, tgt_theory)} {interp or id_interp()}) LNil)'


def parse_decision(atom) -> tuple[str, str]:
    if isinstance(atom, tuple) and atom:
        if atom[0] == "Decision" and len(atom) >= 3 and atom[1] in ("yes", "no"):
            return atom[1], f"Decision {atom[1]}"
        if atom[0] == "modal" and len(atom) >= 2:
            if atom[1] in ("yes", "no"):
                return atom[1], f"modal {atom[1]}"
            if atom[1] == "pending":
                why = display(atom[2]) if len(atom) > 2 else ""
                return "pending", f"pending({why})"
        if atom[0] == "TransportPending":
            why = display(atom[1]) if len(atom) > 1 else ""
            return "pending", f"pending({why})"
        if atom[0] == "gslt:invalid":
            return "refused", display(atom)[:110]
    return "other", display(atom)[:110]


DIFF_HELPERS = r'''
(= (diff:one $collapsed)
   (case $collapsed
     ((() silent-empty)
      (($only) $only)
      ($many (multi-result $many)))))

(= (diff:law1 false $tip_id $moves_id $frames $sg $pt0 $code0 $pf $prof) skip)
(= (diff:law1 true $tip_id $moves_id $frames $sg $pt0 $code0 $pf $prof)
   (let $id_m (diff:one (collapse (modal:result (modal:deliver $tip_id $moves_id $frames $sg $pt0 $code0 $pf $prof presentation))))
     (case $id_m (((modal $isg $iq $ipf) (law1 $isg (gslt:alpha-eq $pf $ipf))) ($bad (law1-bad $bad))))))

(= (diff:law2 false $tip1 $moves1 $tip2 $moves2 $frames $sg $pt0 $code0 $pf $mv $prof) skip)
(= (diff:law2 true $tip1 $moves1 $tip2 $moves2 $frames $sg $pt0 $code0 $pf $mv $prof)
   (let $m1 (diff:one (collapse (modal:result (modal:deliver $tip1 $moves1 $frames $sg $pt0 $code0 $pf $prof presentation))))
     (case $m1
       (((modal $s1 (question $qf1 (at $qst1 $ms $mx) $qr1 $mc) $mpf)
         (let $m2 (diff:one (collapse (modal:result (modal:deliver $tip2 $moves2 $frames $s1 (point $ms $mx) $mc $mpf $prof presentation))))
           (case (Pair $mv $m2)
             (((Pair (modal $sa $qa $pa) (modal $sb $qb $pb)) (law2 $sa $sb (gslt:alpha-eq $pa $pb)))
              ($other (law2-status $mv $m2))))))
        ($p (law2-mid-pending $p))))))

(= (diff:law3 false $p0 $p1 $tip $moves $pt0 $pt1 $code0 $code1 $prof) skip)
(= (diff:law3 true $p0 $p1 $tip $moves $pt0 $pt1 $code0 $code1 $prof)
   (let* (($sc (modal:decide (Access compatible $p0 $prof) $pt0 $code0))
          ($dc (modal:decide (Access compatible $p1 $prof) $pt1 $code1))
          ($mc (case $sc
                 (((Decision $csg $cpf) (diff:one (collapse (modal:result (modal:deliver $tip $moves compatible $csg $pt0 $code0 $cpf $prof presentation)))))
                  ($other $other)))))
     (law3 $sc $mc $dc)))

(: diff:run-case (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom Atom Atom Atom Atom Atom %Undefined% %Undefined% %Undefined% %Undefined%))
(= (diff:run-case $idx $frames $sp0 $p0 $tip $p1 $moves $tip_id $moves_id $tip1 $moves1 $tip2 $moves2 $prof
                  $s0 $x0 $s1 $x1 $f0 $f1 $do_l1 $do_l2 $do_l3)
   (let* (($fp0 (gslt:form-probe-point $sp0 $s0 $x0 $prof))
          ($fp1 (gslt:form-probe-point $tip $s1 $x1 $prof))
          ($fc0 (modal:formula $sp0 $prof $f0))
          ($fc1 (modal:formula $tip $prof $f1))
          ($out (case (Quad $fp0 $fp1 $fc0 $fc1)
                  (((Quad (Ok (StagePoint $spx0 (Object $cs0) $cx0))
                          (Ok (StagePoint $spx1 (Object $cs1) $cx1))
                          (Ok $code0) (Ok $code1))
                    (let* (($pt0 (point $cs0 $cx0))
                           ($pt1 (point $cs1 $cx1))
                           ($sr (modal:decide (Access $frames $p0 $prof) $pt0 $code0))
                           ($dr (modal:decide (Access $frames $p1 $prof) $pt1 $code1)))
                      (case $sr
                        (((Decision $sg $pf)
                          (let* (($mv (diff:one (collapse (modal:result (modal:deliver $tip $moves $frames $sg $pt0 $code0 $pf $prof presentation)))))
                                 ($chk (case $mv
                                         (((modal $ms (question $mqf (at $mqst $mcs $mcx) $mqr $mqc) $mpf)
                                           (if (and (== $mcs $cs1) (gslt:alpha-eq $mcx $cx1))
                                               (modal:verify (Access $frames $p1 $prof) $pt1 $code1 $ms $mpf)
                                               (gslt:invalid "moved endpoint differs from expected target point" (Pair (point $mcs $mcx) $pt1))))
                                          ($other no-replay))))
                                 ($sv (modal:verify (Access $frames $p0 $prof) $pt0 $code0 $sg $pf))
                                 ($dv (case $dr
                                        (((Decision $ds $dp) (modal:verify (Access $frames $p1 $prof) $pt1 $code1 $ds $dp))
                                         ($_ no-replay))))
                                 ($img (case $mv
                                         (((modal pending $_ $_)
                                           (modal:image (Across $frames $moves $prof) $pt0 $pt1 $code0 $code1 $pf))
                                          ($_ skip))))
                                 ($iv (case $img
                                        (((Ok $prop) (modal:verify (Access $frames $p1 $prof) $pt1 $code1 $sg $prop))
                                         ($_ no-replay))))
                                 ($l1 (diff:law1 $do_l1 $tip_id $moves_id $frames $sg $pt0 $code0 $pf $prof))
                                 ($l2 (diff:law2 $do_l2 $tip1 $moves1 $tip2 $moves2 $frames $sg $pt0 $code0 $pf $mv $prof))
                                 ($l3 (diff:law3 $do_l3 $p0 $p1 $tip $moves $pt0 $pt1 $code0 $code1 $prof)))
                            (res $idx $sr $dr $mv $chk $sv $dv $img $iv $l1 $l2 $l3)))
                         ($other (res-src-pend $idx $sr $dr))))))
                   ($bad (res-formula-err $idx $bad))))))
     (println! $out)))
'''


# These comparisons separate reuse of an old proof from the truth of
# the new question. A finite target must still give a checked answer.
# The three cardinalities refer to the source, target and image frontiers.
COVERAGE_GROWTH = {
    "share_trig_declared": (1, 3, 0), "share_trig_compatible": (2, 5, 0),
    "reg_g3b_petri_rest_gains_eq": (1, 5, 1), "reg_g3_forall_redex_box": (1, 2, 1),
    "full_im_set_ac": (0, 1, 0),
}
ACTION_COUNTS = {
    **{f"reg_{head}_erase_dia": 0 for head in ("infop", "freshop", "firetrig")},
    **{f"full_r{row}_dup_{kind}": 2 for row in (1, 2, 6) for kind in ("declared", "compatible")},
}
IDENTIFIED = {f"reg_fresh_noninj_collapsed_{kind}_dia" for kind in ("compatible", "declared")}


def coverage_size(proof):
    if not isinstance(proof, tuple) or len(proof) != 2 or proof[0] != "coverage":
        return None
    n, rows = 0, proof[1]
    while isinstance(rows, tuple) and len(rows) == 3 and rows[0] == "LCons":
        n += 1
        rows = rows[2]
    return n if rows == "LNil" else None


def pending_reason(case_id, source, direct, moved, image, verified, indexed=False):
    """Check the obstruction itself. A budget shortfall cannot pass as a proof mismatch."""
    if source[:2] != ("Decision", "yes"):
        return None
    if case_id in COVERAGE_GROWTH:
        if (direct[:2] == ("Decision", "yes") and moved[:3] == ("modal", "pending", "modal-image")
                and image[0] == "Ok" and verified[0] == "gslt:invalid"
                and tuple(map(coverage_size, (source[2], direct[2], image[1]))) == COVERAGE_GROWTH[case_id]):
            return "coverage"
    elif case_id in ACTION_COUNTS:
        count = ACTION_COUNTS[case_id]
        if (direct[:2] == ("Decision", "yes" if count else "no")
                and moved[:3] == ("modal", "pending", "proper-step-image")
                and image == ("TransportPending", *moved[2:])
                and moved[3][-1] == str(count)):
            return "expanded" if count else "erased"
    elif case_id in IDENTIFIED and direct == ("Decision", "no", ("coverage", "LNil")):
        # Indexed replay exposes the failed premise. Transform replays
        # the whole step and reports its absent image at these endpoints.
        reason = ("collapsed-apartness", '"Distinct"') if indexed else (
            "missing-step-image", forms('(prove "Ans" ("Check" ("Q") ("Q")) ~> ("Done"))')[0])
        if moved == ("modal", "pending", *reason) and image == ("TransportPending", *reason):
            return reason[0]
    return None


def run_diff_chunk(binary: Path, work: Path, bidx: int, groups: list[list[DiffCase]]) -> tuple[int, int, int, list[str]]:
    """Run one or more route groups in a single cetta invocation."""
    body_blocks = []
    flat_cases: list[DiffCase] = []
    for gno, cases in enumerate(groups):
        c0 = cases[0]
        compiler = "gslt:compile-inference-stage" if c0.indexed else "gslt:compile-probe-stage"
        w = max(c.work for c in cases)
        src_st = stage_expr(c0.src_file, c0.src_theory)
        has_l2 = bool(c0.hop1_list and c0.hop2_list and c0.mid_file and c0.mid_theory)
        has_l1 = any(c.check_law1 for c in cases)
        l1_bind = (
            f'($r_id_{gno} (modal:route $sp0_{gno} (LCons (to {src_st} {id_interp()}) LNil) LNil $rprof_{gno}))'
            if has_l1 else f'($r_id_{gno} (Ok () ()))'
        )
        l2_bind = (
            f'($r1_{gno} (modal:route $sp0_{gno} {c0.hop1_list} LNil $rprof_{gno}))\n'
            f'        ($r2_{gno} (case $r1_{gno} (((Ok $t1_{gno} $m1i_{gno}) (modal:route $t1_{gno} {c0.hop2_list} LNil $rprof_{gno})) ($b_{gno} $b_{gno}))))'
            if has_l2 else f'($r1_{gno} (Ok () ())) ($r2_{gno} (Ok () ()))'
        )
        calls = []
        for c in cases:
            cid_idx = len(flat_cases)
            flat_cases.append(c)
            do_l1 = "true" if c.check_law1 else "false"
            do_l2 = "true" if (has_l2 and c.hop1_list and c.hop2_list) else "false"
            do_l3 = "true" if (c.check_law3 and c.frames == "declared") else "false"
            calls.append(
                f'  ($d_{cid_idx} (diff:run-case {cid_idx} {c.frames} $sp0_{gno} $p0_{gno} $tip_{gno} $p1_{gno} $moves_{gno} '
                f'$tip_id_{gno} $moves_id_{gno} $tip1_{gno} $moves1_{gno} $tip2_{gno} $moves2_{gno} $prof_{gno} '
                f'{c.src_sort} {c.src_term} {c.tgt_sort} {c.tgt_term} {c.formula} {c.tgt_formula} '
                f'{do_l1} {do_l2} {do_l3}))'
            )
        block = f'''!(let* (($prof_{gno} (gslt:stage-profile {w} presentation))
        ($rprof_{gno} (gslt:route-profile $prof_{gno}))
        ($c0_{gno} ({compiler} {src_st} LNil)))
   (case $c0_{gno}
     (((Ok $sp0_{gno})
       (let* (((StageProgram $st0_{gno} $src0_{gno} $p0_{gno}) $sp0_{gno})
              ($rr_{gno} (modal:route $sp0_{gno} {c0.hop_list} LNil $rprof_{gno})))
         (case $rr_{gno}
           (((Ok $tip_{gno} $moves_{gno})
             (let* (((StageProgram $st1_{gno} $src1_{gno} $p1_{gno}) $tip_{gno})
                    {l1_bind}
                    {l2_bind})
               (case (Triple $r_id_{gno} $r1_{gno} $r2_{gno})
                 (((Triple (Ok $tip_id_{gno} $moves_id_{gno}) (Ok $tip1_{gno} $moves1_{gno}) (Ok $tip2_{gno} $moves2_{gno}))
                   (let* (
{chr(10).join(calls)})
                     done))
                  ($bad_{gno} (println! (group-err {gno} aux $bad_{gno})))))))
            ($bad_{gno} (println! (group-err {gno} route $bad_{gno})))))))
      ($bad_{gno} (println! (group-err {gno} compile $bad_{gno}))))))'''
        body_blocks.append(block)

    drv = work / f"diff_chunk_{bidx:02d}.metta"
    drv.write_text(f'!(import! &self {json.dumps(str(MODAL_LIB))})\n' + DIFF_HELPERS + "\n" + "\n".join(body_blocks) + "\n")
    out = run_cetta(binary, drv).splitlines()
    errs = [l for l in out if l.startswith("(group-err ")]
    if errs:
        return 0, 0, len(flat_cases), [f"chunk {bidx} setup failure: {e}" for e in errs]
    res_lines = [l for l in out if l.startswith(("(res ", "(res-src-pend ", "(res-formula-err "))]
    if len(res_lines) != len(flat_cases):
        return 0, 0, len(flat_cases), [f"chunk {bidx}: expected {len(flat_cases)} results, got {len(res_lines)}"]

    carried = pending = 0
    failures: list[str] = []
    observations = []
    for pos, (c, line) in enumerate(zip(flat_cases, res_lines, strict=True)):
        [parsed] = forms(line)
        if parsed[0] != "res":
            failures.append(f"[{c.case_id}] source/formula error: {display(parsed)[:180]}")
            continue
        _, index, sr, dr, mv, chk, sv, dv, image, iv, l1, l2, l3 = parsed
        if index != str(pos) or sv != ("Ok",) or dv != ("Ok",):
            failures.append(f"[{c.case_id}] unchecked source or direct answer: {index}, {sv}, {dv}")
            continue
        sg = sr[1]
        dir_s, _ = parse_decision(dr)
        mov_s, mov_sum = parse_decision(mv)

        reason = pending_reason(c.case_id, sr, dr, mv, image, iv, c.indexed) if mov_s == "pending" else None
        observations.append(dict(case=c.case_id, indexed=c.indexed, source=display(sr), direct=display(dr),
                                 delivered=display(mv), image=display(image), validation=display(iv),
                                 reason=reason))
        if mov_s == "pending" and not reason:
            failures.append(f"[{c.case_id}] unexplained transfer: {display(mv)[:180]}, {display(iv)[:120]}")
        if mov_s != "pending" and c.case_id in (COVERAGE_GROWTH.keys() | ACTION_COUNTS.keys() | IDENTIFIED):
            failures.append(f"[{c.case_id}] reused a proof whose transfer should fail: {mov_s}")

        if mv == "silent-empty":
            failures.append(f"[{c.case_id}] SILENT EMPTY from modal:deliver")
            continue
        if isinstance(mv, tuple) and mv and mv[0] == "multi-result":
            failures.append(f"[{c.case_id}] MULTIPLE RESULTS from modal:deliver: {display(mv)[:120]}")
            continue
        if mov_s in ("yes", "no"):
            if dir_s in ("yes", "no") and mov_s != dir_s:
                failures.append(f"[{c.case_id}] SIGN MISMATCH: moved={mov_s} direct={dir_s} src={sg}")
                continue
            if chk != ("Ok",):
                failures.append(f"[{c.case_id}] REPLAY FAILED: {display(chk)[:140]}")
                continue
            mv_txt = display(mv)
            for needle in c.evidence_must_contain:
                if needle not in mv_txt:
                    failures.append(f"[{c.case_id}] EVIDENCE READING MISSING {needle!r} in {mv_txt[:220]}")
            for forbid in c.evidence_must_not_contain:
                if forbid in mv_txt:
                    failures.append(f"[{c.case_id}] EVIDENCE READING FORBIDDEN {forbid!r} in {mv_txt[:220]}")
            if c.check_same_reading:
                dr_txt = display(dr)
                # The indexed projection records numeric inference sites.
                # The firing word names Grow's second reading explicitly.
                site = r"\) (\d+) \(fresh " if c.indexed else r'"reading\.goal\.(\d+)\.Grow"'
                mv_sites, dr_sites = re.findall(site, mv_txt), re.findall(site, dr_txt)
                expected = bool(mv_sites) if c.indexed else mv_sites == ["1"]
                if mov_s != "yes" or dir_s != "yes" or not expected or mv_sites != dr_sites:
                    failures.append(
                        f"[{c.case_id}] READING SITE MISMATCH: moved_sites={mv_sites} direct_sites={dr_sites}"
                    )
            carried += 1
        elif mov_s == "pending":
            if c.expect_carried is True:
                failures.append(f"[{c.case_id}] EXPECTED CARRY but got {mov_sum} (src={sg}, direct={dir_s})")
                continue
            pending += 1
        elif mov_s == "refused":
            failures.append(f"[{c.case_id}] UNEXPECTED REFUSAL (Law 4): {mov_sum}")
            continue
        else:
            failures.append(f"[{c.case_id}] UNEXPECTED RESPONSE: {mov_sum}")
            continue

        # Law 1 (Identity)
        if c.check_law1 and l1 != "skip":
            if not (isinstance(l1, tuple) and l1[0] == "law1" and l1[1] == sg and l1[2] in ("True", "true")):
                failures.append(f"[{c.case_id}] LAW 1 failed: {display(l1)[:140]}")
        # Law 2 (Composition)
        if c.hop1_list and l2 != "skip":
            if isinstance(l2, tuple) and l2[0] == "law2":
                if l2[1] != l2[2]:
                    failures.append(f"[{c.case_id}] LAW 2 sign mismatch: {display(l2)[:140]}")
            elif isinstance(l2, tuple) and l2[0] == "law2-status":
                a_s, _ = parse_decision(l2[1])
                b_s, _ = parse_decision(l2[2])
                if a_s in ("yes", "no") and b_s in ("yes", "no") and a_s != b_s:
                    failures.append(f"[{c.case_id}] LAW 2 status sign mismatch: {a_s} vs {b_s}")
        # Law 3 (Frames)
        if c.check_law3 and c.frames == "declared" and l3 != "skip":
            _, sc, mc, dc = l3
            mc_s, _ = parse_decision(mc)
            dc_s, _ = parse_decision(dc)
            if mc == "silent-empty":
                failures.append(f"[{c.case_id}] LAW 3 SILENT EMPTY on compatible")
            elif mc_s in ("yes", "no") and dc_s in ("yes", "no") and mc_s != dc_s:
                failures.append(f"[{c.case_id}] LAW 3 compatible sign mismatch: moved={mc_s} direct={dc_s}")

    drv.with_suffix(".json").write_text(json.dumps(observations, ensure_ascii=False, indent=2) + "\n")
    return carried, pending, len(flat_cases), failures


def build_differential_cases(work: Path, full: bool, gslt_source: Path | None) -> list[DiffCase]:
    d = work / "diff_mods"
    d.mkdir(parents=True, exist_ok=True)
    f_op = d / "OpImgCore.module"; f_op.write_text(OP_IMG_CORE)
    f_fop = d / "FreshOpImg.module"; f_fop.write_text(FRESH_OP_MOD)
    f_ni = d / "FreshNonInj.module"; f_ni.write_text(FRESH_NONINJ_MOD)
    f_bag = d / "BagRepeats.module"; f_bag.write_text(BAG_REPEATS_MOD)
    f_oc = d / "OpenCond.module"; f_oc.write_text(OPEN_COND_MOD)
    f_eq = d / "EqStruct.module"; f_eq.write_text(EQ_STRUCT_MOD)
    f_bind = d / "BindStruct.module"; f_bind.write_text(BIND_STRUCT_MOD)
    f_iop = d / "InfOpImg.module"; f_iop.write_text(INF_OP_MOD)
    f_inf = d / "InfStruct.module"; f_inf.write_text(INF_STRUCT_MOD)
    f_sp = d / "SortParamDiff.module"; f_sp.write_text(SORT_PARAM_MOD)
    f_mr = d / "MultiRead.module"; f_mr.write_text(MULTI_READ_MOD)

    cases: list[DiffCase] = []

    for frames in ("declared", "compatible"):
        cases.append(DiffCase(
            f"share_trig_{frames}", "R4", "C7", frames, f_op, "Src", f_op, "PathTarget",
            single_hop(f_op, "PathTarget", COPY_TRIGGER), '"T"', '("Trig" ("A"))',
            '"T"', '("Pair" ("Trig" ("A")) ("Trig" ("A")))',
            "(box top)", "(box top)", expect_carried=False))

    # R1: Plain ops + op-images + reg_firetrig_erase (0-step RuleApplication)
    op_erase = '(interpret (sorts) (operators ("Trig" "\\"Seed\\"()") ("Done" "\\"Seed\\"()")) (judgments))'
    op_reorder = '(interpret (sorts) (operators ("Pair" "\\"Keep\\"(y, x)")) (judgments))'
    op_redex = '(interpret (sorts) (operators ("Wrap" "\\"Redex\\"(\\"Wrap\\"(x))")) (judgments))'
    cases += [
        DiffCase("reg_firetrig_erase_box", "R1", "C6d", "declared", f_op, "Src", f_op, "Tgt",
                 single_hop(f_op, "Tgt", op_erase), '"T"', '("Trig" ("A"))', '"T"', '("Seed")',
                 "(box top)", "(box top)", expect_carried=True, check_law1=True, check_law3=True),
        DiffCase("reg_firetrig_erase_dia", "R1", "C6d", "declared", f_op, "Src", f_op, "Tgt",
                 single_hop(f_op, "Tgt", op_erase), '"T"', '("Trig" ("A"))', '"T"', '("Seed")',
                 "(dia top)", "(dia top)", expect_carried=False),
    ]

    # R2: Freshness + Apartness (reg_freshop_erase + reg_fresh_noninj)
    f_apart = '("Pair" ((Free "Name") "a") ("Var" ((Free "Name") "b")))'
    f_erase = '(interpret (sorts) (operators ("Pair" "\\"Seed\\"()") ("Ok" "\\"Seed\\"()")) (judgments))'
    f_reorder = '(interpret (sorts) (operators ("Pair" "\\"Flip\\"(t, x)")) (judgments))'
    ni_map = '(interpret (sorts) (operators ("P1" "\\"Q\\"()") ("P2" "\\"Q\\"()") ("P3" "\\"R\\"()")) (judgments))'
    cases += [
        DiffCase("reg_freshop_erase_box", "R2", "C6d", "declared", f_fop, "Src", f_fop, "Tgt",
                 single_hop(f_fop, "Tgt", f_erase), '"Term"', f_apart, '"Term"', '("Seed")',
                 "(box top)", "(box top)", expect_carried=True),
        DiffCase("reg_freshop_erase_dia", "R2", "C6d", "declared", f_fop, "Src", f_fop, "Tgt",
                 single_hop(f_fop, "Tgt", f_erase), '"Term"', f_apart, '"Term"', '("Seed")',
                 "(dia top)", "(dia top)", expect_carried=False),
        DiffCase("reg_fresh_noninj_retained_dia", "R2", "C6d", "declared", f_ni, "Src", f_ni, "Tgt",
                 single_hop(f_ni, "Tgt", ni_map), '"Ans"', '("Check" ("P1") ("P3"))', '"Ans"', '("Check" ("Q") ("R"))',
                 "(dia top)", "(dia top)", expect_carried=True),
        DiffCase("reg_fresh_noninj_collapsed_declared_dia", "R2", "C6d", "declared", f_ni, "Src", f_ni, "Tgt",
                 single_hop(f_ni, "Tgt", ni_map), '"Ans"', '("Check" ("P1") ("P2"))', '"Ans"', '("Check" ("Q") ("Q"))',
                 "(dia top)", "(dia top)", expect_carried=False),
        DiffCase("reg_fresh_noninj_collapsed_declared_box", "R2", "C6d", "declared", f_ni, "Src", f_ni, "Tgt",
                 single_hop(f_ni, "Tgt", ni_map), '"Ans"', '("Check" ("P1") ("P2"))', '"Ans"', '("Check" ("Q") ("Q"))',
                 "(box top)", "(box top)", expect_carried=True),
        DiffCase("reg_fresh_noninj_collapsed_compatible_dia", "R2", "C6c", "compatible", f_ni, "Src", f_ni, "Tgt",
                 single_hop(f_ni, "Tgt", ni_map), '"Ans"', '("Check" ("P1") ("P2"))', '"Ans"', '("Check" ("Q") ("Q"))',
                 "(dia top)", "(dia top)", expect_carried=False),
        DiffCase("reg_fresh_noninj_collapsed_compatible_box", "R2", "C6c", "compatible", f_ni, "Src", f_ni, "Tgt",
                 single_hop(f_ni, "Tgt", ni_map), '"Ans"', '("Check" ("P1") ("P2"))', '"Ans"', '("Check" ("Q") ("Q"))',
                 "(box top)", "(box top)", expect_carried=True),
    ]

    # R3: Collections / unconditional ...rest (reg_g3b_petri_rest + Law 2) & forAll under Redex (reg_g3_forall_redex)
    petri_ren = (
        '(interpret (sorts ("Place" "Token") ("Marking" "State")) '
        '(operators ("A" "\\"P\\"()") ("B" "\\"Q\\"()") ("C" "\\"R\\"()") ("D" "\\"S\\"()") '
        '("Bag" "\\"Pool\\"(tokens)") ("Wrap" "\\"Box\\"(m)")) (judgments))'
    )
    forall_redex = '(interpret (sorts) (operators ("CheckSet" "\\"Redex\\"(\\"CheckSet\\"(xs))") ("Done" "\\"Redex\\"(\\"Done\\"())")) (judgments))'
    cases += [
        DiffCase("reg_g3b_petri_rest_ren_eq_dia", "R3", "C5", "declared", f_bag, "Base", f_bag, "RenamedWithEq",
                 single_hop(f_bag, "RenamedWithEq", petri_ren),
                 '"Marking"', '("Bag" ("A") ("A") ("B"))', '"State"', '("Pool" ("P") ("P") ("Q"))',
                 "(dia top)", "(dia top)", work=32000, expect_carried=True,
                 mid_file=f_bag, mid_theory="Renamed",
                 hop1_list=single_hop(f_bag, "Renamed", petri_ren),
                 hop2_list=single_hop(f_bag, "RenamedWithEq"),
                 check_law3=True),
        DiffCase("reg_g3b_petri_rest_ren_eq_box", "R3", "C5", "declared", f_bag, "Base", f_bag, "RenamedWithEq",
                 single_hop(f_bag, "RenamedWithEq", petri_ren),
                 '"Marking"', '("Bag" ("A") ("B"))', '"State"', '("Pool" ("P") ("Q"))',
                 "(box top)", "(box top)", work=32000, expect_carried=True,
                 mid_file=f_bag, mid_theory="Renamed",
                 hop1_list=single_hop(f_bag, "Renamed", petri_ren),
                 hop2_list=single_hop(f_bag, "RenamedWithEq")),
        DiffCase("reg_g3b_petri_rest_gains_eq", "R3", "C5", "declared", f_bag, "Base", f_bag, "RenamedWithEq",
                 single_hop(f_bag, "RenamedWithEq", petri_ren),
                 '"Marking"', '("Bag" ("A") ("A") ("C"))', '"State"', '("Pool" ("P") ("P") ("R"))',
                 "(box top)", "(box top)", work=32000, expect_carried=False,
                 mid_file=f_bag, mid_theory="Renamed",
                 hop1_list=single_hop(f_bag, "Renamed", petri_ren),
                 hop2_list=single_hop(f_bag, "RenamedWithEq")),
        DiffCase("reg_g3_forall_redex_dia", "R3", "C9d", "declared", f_oc, "ForAllSrc", f_oc, "ForAllTgt",
                 single_hop(f_oc, "ForAllTgt", forall_redex),
                 '"Answer"', '("CheckSet" ("A"))', '"Answer"', '("Redex" ("CheckSet" ("A")))',
                 "(dia top)", "(dia top)", expect_carried=True),
        DiffCase("reg_g3_forall_redex_box", "R3", "C9d", "declared", f_oc, "ForAllSrc", f_oc, "ForAllTgt",
                 single_hop(f_oc, "ForAllTgt", forall_redex),
                 '"Answer"', '("CheckSet" ("A"))', '"Answer"', '("Redex" ("CheckSet" ("A")))',
                 "(box top)", "(box top)", expect_carried=False),
    ]

    # R4: Equations (reg_eqstruct_deriv — silent-empty derivation regression + Law 2)
    cases += [
        DiffCase("reg_eqstruct_addboth_root_dia", "R4", "C5", "declared", f_eq, "Base", f_eq, "AddBoth",
                 single_hop(f_eq, "AddBoth"), '"T"', '("B")', '"T"', '("B")',
                 "(dia top)", "(dia top)", expect_carried=True,
                 mid_file=f_eq, mid_theory="AddOp",
                 hop1_list=single_hop(f_eq, "AddOp"),
                 hop2_list=single_hop(f_eq, "AddBoth")),
        DiffCase("reg_eqstruct_addboth_cond_box", "R4", "C5", "declared", f_eq, "Base", f_eq, "AddBoth",
                 single_hop(f_eq, "AddBoth"), '"T"', '("Guard" ("A"))', '"T"', '("Guard" ("A"))',
                 "(box top)", "(box top)", expect_carried=True,
                 mid_file=f_eq, mid_theory="AddOp",
                 hop1_list=single_hop(f_eq, "AddOp"),
                 hop2_list=single_hop(f_eq, "AddBoth")),
    ]

    # R5: Higher-order & multi-binders (reg_swap_ho_binder + Law 1 & Law 3)
    bind_ren = (
        '(interpret (sorts ("Key" "Id") ("Expr" "Term")) '
        '(operators ("A" "\\"X\\"()") ("B" "\\"Y\\"()") ("KPair" "\\"KTuple\\"(first, second)") '
        '("Lam" "\\"Abs\\"(body)") ("Fixed" "\\"Duo\\"(body)") ("Many" "\\"Bundle\\"(body)") '
        '("Block" "\\"Group\\"(body)") ("App" "\\"Apply\\"(f, a)")) (judgments))'
    )
    many_kpair = '("Many" (@bind 2 (lam (lam ("KPair" ^1 ^0)))))'
    bundle_ktuple = '("Bundle" (@bind 2 (lam (lam ("KTuple" ^1 ^0)))))'
    cases += [
        DiffCase("reg_swap_ho_binder_ren_box", "R5", "C1", "declared", f_bind, "Base", f_bind, "Renamed",
                 single_hop(f_bind, "Renamed", bind_ren), '"Expr"', many_kpair, '"Term"', bundle_ktuple,
                 "(box top)", "(box top)", expect_carried=True, check_law1=True, check_law3=True),
        DiffCase("r5_beta_under_lam_compat", "R5", "C1", "compatible", f_bind, "Base", f_bind, "Renamed",
                 single_hop(f_bind, "Renamed", bind_ren),
                 '"Expr"', '("Lam" (lam ("App" ("Lam" (lam ^0)) ("A"))))',
                 '"Term"', '("Abs" (lam ("Apply" ("Abs" (lam ^0)) ("X"))))',
                 "(dia top)", "(dia top)", expect_carried=True),
    ]

    # R6: Judgments / Inferences (reg_infop_erase + reg_judg_rename)
    inf_erase = '(interpret (sorts) (operators ("Run" "\\"Seed\\"()") ("Run2" "\\"Seed\\"()") ("Done" "\\"Seed\\"()")) (judgments))'
    inf_ren = (
        '(interpret (sorts ("T" "Item") ("Ans" "Out")) '
        '(operators ("A" "\\"P\\"()") ("B" "\\"Q\\"()") ("Run" "\\"Exec\\"(x)") ("Wrap" "\\"Hold\\"(a)") ("Done" "\\"Fin\\"()")) '
        '(judgments ("ok" "good")))'
    )
    cases += [
        DiffCase("reg_infop_erase_dia", "R6", "C6d", "declared", f_iop, "Src", f_iop, "Tgt",
                 single_hop(f_iop, "Tgt", inf_erase), '"Ans"', '("Run" ("A"))', '"Ans"', '("Seed")',
                 "(dia top)", "(dia top)", expect_carried=False),
        DiffCase("reg_infop_erase_box", "R6", "C6d", "declared", f_iop, "Src", f_iop, "Tgt",
                 single_hop(f_iop, "Tgt", inf_erase), '"Ans"', '("Run" ("A"))', '"Ans"', '("Seed")',
                 "(box top)", "(box top)", expect_carried=True),
        DiffCase("reg_judg_rename_box", "R6", "C1", "declared", f_inf, "Base", f_inf, "Renamed",
                 single_hop(f_inf, "Renamed", inf_ren), '"Ans"', '("Run" ("A"))', '"Out"', '("Exec" ("P"))',
                 "(box top)", "(box top)", expect_carried=True, check_law3=True),
    ]

    # R7: Sort parameters & sort-family renaming (reg_g1_sort_params + reg_g2_sort_rename)
    sp_fst = '("Fst" ("Expr") ("Expr") ("Mk" ("Expr") ("Expr") ("Atom") ("Other")))'
    sp_left = '("Left" ("Val") ("Val") ("Build" ("Val") ("Val") ("Atom") ("Other")))'
    sp_swap = '("Fst" ("Expr") ("Expr") ("SwapMk" ("Expr") ("Expr") ("Other") ("Atom")))'
    sp_ren = '(interpret (sorts ("Expr" "Val") ("Pair" "Couple")) (operators ("Mk" "\\"Build\\"(a, b)") ("Fst" "\\"Left\\"(p)")) (judgments))'
    sp_reord = '(interpret (sorts) (operators ("Mk" "\\"SwapMk\\"(A, B, b, a)")) (judgments))'
    cases += [
        DiffCase("reg_g1_sort_params_addop", "R7", "C2", "declared", f_sp, "Base", f_sp, "AddOp",
                 single_hop(f_sp, "AddOp"), '"Expr"', sp_fst, '"Expr"', sp_fst,
                 "(box top)", "(box top)", expect_carried=True),
        DiffCase("reg_g2_sort_rename", "R7", "C1", "declared", f_sp, "Base", f_sp, "Ren",
                 single_hop(f_sp, "Ren", sp_ren), '"Expr"', sp_fst, '"Val"', sp_left,
                 "(dia top)", "(dia top)", expect_carried=True),
    ]

    # Multi-reading label regression (one label with several typed bare-carrier readings):
    # verify moved evidence retains the exact Blue/Red (or Azure/Crimson) reading and site,
    # never collapsing to the first reading (Red/Red or Crimson/Crimson).
    mr_go_br = '("Go" ("Blue" ("First")) ("Red" ("First") ("First")))'
    mr_done_br = '("Done" ("Blue" ("First")) ("Red" ("First") ("First")))'
    mr_go_ac = '("Go" ("Azure" ("First")) ("Crimson" ("First") ("First")))'
    mr_done_ac = '("Done" ("Azure" ("First")) ("Crimson" ("First") ("First")))'
    mr_ren = '(interpret (sorts) (operators ("Red" "\\"Crimson\\"(items)") ("Blue" "\\"Azure\\"(items)")) (judgments))'
    cases += [
        DiffCase("reg_multiread_grow_ext_dia", "R3", "C2", "declared", f_mr, "Src", f_mr, "Ext",
                 single_hop(f_mr, "Ext"), '"Ans"', mr_go_br, '"Ans"', mr_go_br,
                 f'(dia (is (point "Ans" {mr_done_br})))', f'(dia (is (point "Ans" {mr_done_br})))',
                 work=32000, expect_carried=True,
                 evidence_must_contain=('("Blue" ("First"))', '("Red" ("First") ("First"))'),
                 evidence_must_not_contain=('("Green" ',),
                 check_same_reading=True),
        DiffCase("reg_multiread_grow_ren_dia", "R3", "C1", "declared", f_mr, "Src", f_mr, "Ren",
                 single_hop(f_mr, "Ren", mr_ren), '"Ans"', mr_go_br, '"Ans"', mr_go_ac,
                 f'(dia (is (point "Ans" {mr_done_br})))', f'(dia (is (point "Ans" {mr_done_ac})))',
                 work=32000, expect_carried=True,
                 evidence_must_contain=('("Azure" ("First"))', '("Crimson" ("First") ("First"))'),
                 check_same_reading=True),
        DiffCase("reg_multiread_step_blue_ext_dia", "R3", "C2", "declared", f_mr, "Src", f_mr, "Ext",
                 single_hop(f_mr, "Ext"), '"A"', '("Blue" ("First"))', '"A"', '("Blue" ("First"))',
                 '(dia (is (point "A" ("Blue" ("First") ("First")))))',
                 '(dia (is (point "A" ("Blue" ("First") ("First")))))',
                 work=32000, expect_carried=True,
                 evidence_must_contain=('("Blue" ("First") ("First"))',),
                 evidence_must_not_contain=('("Red" ', '("Green" ')),
    ]

    if full:
        cases += [
            DiffCase("r1_op_reorder_declared", "R1", "C8d", "declared", f_op, "Src", f_op, "Tgt",
                     single_hop(f_op, "Tgt", op_reorder), '"T"', '("Pair" ("A") ("B"))', '"T"', '("Keep" ("B") ("A"))',
                     "(dia top)", "(dia top)", expect_carried=True, check_law3=True),
            DiffCase("r1_op_redex_compat", "R1", "C9c", "compatible", f_op, "Src", f_op, "Tgt",
                     single_hop(f_op, "Tgt", op_redex), '"T"', '("Wrap" ("A"))', '"T"', '("Redex" ("Wrap" ("A")))',
                     "(dia top)", "(dia top)", expect_carried=True),
            DiffCase("r2_fresh_reorder", "R2", "C8d", "declared", f_fop, "Src", f_fop, "Tgt",
                     single_hop(f_fop, "Tgt", f_reorder), '"Term"', f_apart, '"Term"',
                     '("Flip" ("Var" ((Free "Name") "b")) ((Free "Name") "a"))',
                     "(dia top)", "(dia top)", expect_carried=True),
            DiffCase("reg_swap_ho_binder_addop_box", "R5", "C2", "declared", f_bind, "Base", f_bind, "AddOp",
                     single_hop(f_bind, "AddOp"), '"Expr"', many_kpair, '"Expr"', many_kpair,
                     "(box top)", "(box top)", expect_carried=True, check_law1=True, check_law3=True),
            DiffCase("reg_judg_rename_eq_comp", "R6", "C5", "declared", f_inf, "Base", f_inf, "RenamedEq",
                     single_hop(f_inf, "RenamedEq", inf_ren), '"Ans"', '("Run" ("A"))', '"Out"', '("Exec" ("P"))',
                     "(dia top)", "(dia top)", expect_carried=True,
                     mid_file=f_inf, mid_theory="Renamed",
                     hop1_list=single_hop(f_inf, "Renamed", inf_ren),
                     hop2_list=single_hop(f_inf, "RenamedEq")),
            DiffCase("r7_sort_param_reorder", "R7", "C8d", "declared", f_sp, "Base", f_sp, "Reorder",
                     single_hop(f_sp, "Reorder", sp_reord), '"Expr"', sp_fst, '"Expr"', sp_swap,
                     "(dia top)", "(dia top)", expect_carried=True),
        ]
        # Expand to cover both frames & extra op-images (Dup, Redex, compatible) across all 7 rows
        f_dup = '(interpret (sorts) (operators ("Pair" "\\"Both\\"(\\"Pair\\"(x, t), \\"Pair\\"(x, t))") ("Ok" "\\"Both\\"(\\"Ok\\"(), \\"Ok\\"())")) (judgments))'
        f_redex = '(interpret (sorts) (operators ("Pair" "\\"Redex\\"(\\"Pair\\"(x, t))") ("Ok" "\\"Redex\\"(\\"Ok\\"())")) (judgments))'
        i_dup = '(interpret (sorts) (operators ("Run" "\\"Both\\"(\\"Run\\"(x), \\"Run\\"(x))") ("Run2" "\\"Both\\"(\\"FlipRun\\"(y, x), \\"FlipRun\\"(y, x))") ("Done" "\\"Both\\"(\\"Done\\"(), \\"Done\\"())")) (judgments))'
        i_reord = '(interpret (sorts) (operators ("Run2" "\\"FlipRun\\"(y, x)")) (judgments))'
        i_redex = '(interpret (sorts) (operators ("Run" "\\"Redex\\"(\\"Run\\"(x))") ("Run2" "\\"Redex\\"(\\"FlipRun\\"(y, x))") ("Done" "\\"Redex\\"(\\"Done\\"())")) (judgments))'
        for frames in ("declared", "compatible"):
            cases += [
                DiffCase(f"full_r1_dup_{frames}", "R1", "C7", frames, f_op, "Src", f_op, "PathTarget",
                         single_hop(f_op, "PathTarget", OP_DUP), '"T"', '("Wrap" ("A"))', '"T"', '("Pair" ("Wrap" ("A")) ("Wrap" ("A")))',
                         "(dia top)", "(dia top)", expect_carried=False),
                DiffCase(f"full_r2_dup_{frames}", "R2", "C7", frames, f_fop, "Src", f_fop, "Tgt",
                         single_hop(f_fop, "Tgt", f_dup), '"Term"', f_apart, '"Term"', f'("Both" {f_apart} {f_apart})',
                         "(dia top)", "(dia top)", expect_carried=False),
                DiffCase(f"full_r2_redex_dia_{frames}", "R2", "C9", frames, f_fop, "Src", f_fop, "Tgt",
                         single_hop(f_fop, "Tgt", f_redex), '"Term"', f_apart, '"Term"', f'("Redex" {f_apart})',
                         "(dia top)", "(dia top)", expect_carried=True),
                DiffCase(f"full_r6_dup_{frames}", "R6", "C7", frames, f_iop, "Src", f_iop, "Tgt",
                         single_hop(f_iop, "Tgt", i_dup), '"Ans"', '("Run" ("A"))', '"Ans"', '("Both" ("Run" ("A")) ("Run" ("A")))',
                         "(dia top)", "(dia top)", expect_carried=False),
                DiffCase(f"full_r6_reord_{frames}", "R6", "C8", frames, f_iop, "Src", f_iop, "Tgt",
                         single_hop(f_iop, "Tgt", i_reord), '"Ans"', '("Run2" ("A") ("B"))', '"Ans"', '("FlipRun" ("B") ("A"))',
                         "(box top)", "(box top)", expect_carried=True),
                DiffCase(f"full_r6_redex_dia_{frames}", "R6", "C9", frames, f_iop, "Src", f_iop, "Tgt",
                         single_hop(f_iop, "Tgt", i_redex), '"Ans"', '("Run" ("A"))', '"Ans"', '("Redex" ("Run" ("A")))',
                         "(dia top)", "(dia top)", expect_carried=True),
            ]
        if gslt_source and (gslt_source / "examples/IndexedMembers.module").is_file():
            im_src = (gslt_source / "examples/IndexedMembers.module").read_text()
            im_ext = im_src.replace("  theory Main()", "  Theory WithEqAC() {\n    Main()\n    Equations { EqAC . |- \"C\"() = \"A\"(); }\n  }\n  theory Main()")
            f_im = d / "IndexedMembersExt.module"; f_im.write_text(im_ext)
            for tag, term, gains in [
                ("bag_aba", '("Collect" ("Bunch" ("A") ("B") ("A")))', False),
                ("set_aba", '("Distinguish" ("Group" ("A") ("B") ("A")))', False),
                ("vec_aba", '("Visit" ("Sequence" ("A") ("B") ("A")))', False),
                ("set_ac", '("Distinguish" ("Group" ("A") ("C")))', True),
            ]:
                cases.append(DiffCase(f"full_im_{tag}", "R3", "C3", "declared", f_im, "Main", f_im, "WithEqAC",
                                      single_hop(f_im, "WithEqAC"), '"Answer"', term, '"Answer"', term,
                                      "(box top)", "(box top)", work=42000, expect_carried=(not gains)))

    return cases


# ---------------------------------------------------------------------------
# Law 5 (GSLT.rewrites_resp_left): equal states have equal outgoing futures
# ---------------------------------------------------------------------------

def run_law5_section(binary: Path, work: Path, gslt_source: Path | None) -> tuple[int, list[str]]:
    d = work / "law5"
    d.mkdir(parents=True, exist_ok=True)
    f_l5 = d / "Law5Authored.module"; f_l5.write_text(LAW5_MOD)

    modules: dict[str, tuple[Path, str]] = {"Authored": (f_l5, "Main")}
    pi_mod = HERE / "modules/gslt/PiWithoutReplication.module"
    if pi_mod.is_file():
        modules["Pi"] = (pi_mod, "PiCalc")
    if gslt_source and (gslt_source / "examples/DependentCollections.module").is_file():
        modules["DepColl"] = (gslt_source / "examples/DependentCollections.module", "Universe")

    cmds = [f'!(import! &self {json.dumps(str(COMP_LIB))})']
    paths = {}
    for k, (src, th) in modules.items():
        dst = d / f"{k}.tcalc"
        paths[k] = dst
        cmds.append(compile_theory(src, th, dst))
    drv = d / "compile_law5.metta"
    drv.write_text("\n".join(cmds) + "\n")
    out = run_cetta(binary, drv).splitlines()
    if out[0] != "true" or not all(l.startswith("(compiled ") for l in out[1:]):
        return 0, [f"Law 5 compile failed: {out[:4]}"]
    progs = {k: p.read_text() for k, p in paths.items()}

    def outgoing_targets(prog: str, sort: str, term: str, frames: str, budget: int = 32000):
        cmd = f'(outgoing {sort} {term})'
        if frames == "compatible":
            cmd = f'(compatible {cmd})'
        rows = execute(binary, prog, cmd, budget)
        end = rows[-1]
        targets = []
        for line in rows[:-1]:
            f = forms(line)[0]
            inner = f[1]
            if inner[0] == "compatible":
                inner = inner[1]
            t_sort = inner[1]
            if isinstance(t_sort, tuple) and t_sort[0] == "sorts":
                t_sort = t_sort[2]
            targets.append((display(t_sort), display(inner[4])))
        return targets, end

    def eq_status(prog: str, sort: str, a: str, b: str, budget: int = 24000):
        if a == b:
            return "proved", "same"
        rows = execute(binary, prog, f'(prove {sort} {a} = {b})', budget)
        last = rows[-1]
        if last.startswith("(proof proved "):
            return "proved", last
        if last.startswith("(proof refused "):
            return "refused", last
        return "unfinished", last

    specs = [
        ("root_eq_A_B", "Authored", '"Item"', '("A")', '("B")', "normal"),
        ("binder_diag_eq", "Authored", '"Item"',
         '("Bind" (lam ("Twice" ("Pair" ^0 ^0) ("Pair" ^0 ^0))))',
         '("Bind" (lam ("Once" ("Pair" ^0 ^0))))', "normal"),
        ("cond_eq_guard_mark", "Authored", '"Item"',
         '("Guard" ("A"))', '("Mark" ("A"))', "normal"),
        ("hashset_eq_dedup", "Authored", '"Ans"',
         '("CheckSet" ("Zero"))', '("CheckSet" ("Zero") ("ZeroAlias"))', "normal"),
        ("hashbag_eq_mult", "Authored", '"Ans"',
         '("CheckBag" ("Zero") ("ZeroAlias"))', '("CheckBag" ("Zero") ("Zero"))', "normal"),
    ]
    if "DepColl" in progs:
        specs.append(("neg_depcoll_nat_alias", "DepColl", '"Answer"',
                      '("CheckSet" ("Nat") ((HashSet ("El" ("Nat"))) ("Zero")))',
                      '("CheckSet" ("NatAlias") ((HashSet ("El" ("NatAlias"))) ("Zero")))',
                      "expect_refused_eq"))
    if "Pi" in progs:
        a_nm, b_nm = '((Free "Name") "a")', '((Free "Name") "b")'
        inp_a = f'("PiInp" {a_nm} (lam ("PiNil")))'
        out_ab = f'("PiOut" {a_nm} {b_nm})'
        specs.append(("honest_pend_pi_restriction_nil", "Pi", '"Proc"',
                      f'("PiPar" ("PiNu" (lam {inp_a})) {out_ab})',
                      f'("PiNu" (lam ("PiPar" {inp_a} {out_ab})))', "expect_unfinished_or_match"))

    checked = 0
    failures: list[str] = []
    for label, mkey, sort, x, y, mode in specs:
        prog = progs[mkey]
        eq_st, eq_v = eq_status(prog, sort, x, y)
        if mode == "expect_refused_eq":
            checked += 1
            if eq_st != "refused":
                failures.append(f"[law5:{label}] expected refused eq, got {eq_st}: {eq_v[:80]}")
            continue
        if eq_st != "proved":
            checked += 1
            failures.append(f"[law5:{label}] expected x=y proved, got {eq_st}: {eq_v[:80]}")
            continue
        for frames in ("declared", "compatible"):
            checked += 1
            tx, ex = outgoing_targets(prog, sort, x, frames)
            ty, ey = outgoing_targets(prog, sort, y, frames)
            complete = (" complete " in ex) and (" complete " in ey)
            if mode == "expect_unfinished_or_match" and not complete:
                continue
            mx = [u for u in tx if not any(u[0] == v[0] and eq_status(prog, u[0], u[1], v[1])[0] == "proved" for v in ty)]
            my = [v for v in ty if not any(u[0] == v[0] and eq_status(prog, u[0], u[1], v[1])[0] == "proved" for u in tx)]
            if not (complete and not mx and not my):
                failures.append(f"[law5:{label}:{frames}] mismatch complete={complete} mx={len(mx)} my={len(my)}")
    return checked, failures


# ---------------------------------------------------------------------------
# Law 6 (Hygiene): renaming user symbols to internal words preserves behavior
# ---------------------------------------------------------------------------

HYGIENE_WORDS_FULL = [
    "Alpha", "read", "prove", "proof", "step", "outgoing", "witness",
    "derivation", "computed", "context", "parse", "rewrite", "judgment",
    "query", "fresh", "Free", "Sort", "coll", "at", "sequent", "compatible",
    "some", "none", "modal",
]


def make_hygiene_module(role: str, word: str) -> tuple[str, str, str, str]:
    S = word if role == "sort" else "ItemSort"
    Op = word if role == "op" else "StartOp"
    Judg = word if role == "judgment" else "goodPred"
    Rule = word if role == "rule" else "GoRule"
    Eq = word if role == "eq" else "AliasEq"
    Inf = word if role == "inf" else "BaseOkInf"
    Var = word if role == "var" else "vx"
    Binder = word if role == "binder" else "bz"
    mod = f"""Module Hyg_{role}_{word} {{
  Theory Src() {{
    Types {{ {S}; Out; }}
    Terms {{
      Seed . |- "seed" : {S};
      Alt . |- "alt" : {S};
      {Op} . {Var}:{S} |- "op" {Var} : Out;
      Wrap . ^{Binder}.b:[{S} -> Out] |- "wrap" b : Out;
      Done . |- "done" : Out;
    }}
    Judgments {{ {Judg}[{Var} : {S}]; }}
    Inferences {{ {Inf} . |- {Judg}("Seed"()); }}
    Equations {{ {Eq} . |- "Alt"() = "Seed"(); }}
    Rewrites {{
      {Rule} . {Var}:{S} | {Judg}({Var}) |- "{Op}"({Var}) ~> "Done"();
      Unwrap . f:{S} -> Out |- "Wrap"(^{Binder}.?f[{Binder}]) ~> ?f["Seed"()];
    }}
  }}
  Theory Ext() {{
    Src()
    Terms {{ Extra . |- "extra" : Out; }}
  }}
  theory Src()
}}
"""
    return mod, '"Out"', f'("{Op}" ("Alt"))', '("Wrap" (lam ("Done")))'


def run_hygiene_batch(binary: Path, work: Path, bidx: int,
                      items: list[tuple[str, str]],
                      check_box: bool = True) -> tuple[int, int, list[str]]:
    lines = [
        f'!(import! &self {json.dumps(str(MODAL_LIB))})',
        '(= (one $c) (case $c ((() EMPTY) (($x) $x) ($m (MULTI $m)))))',
        '(= (tag-mod $r) (case $r (((modal $s $q $p) (MOD $s)) ((gslt:invalid $w $d) (MOD-REF $w)) (EMPTY EMPTY) ($o (MOD-OTH $o)))))',
        '(: hyg:obs-move (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom Atom Atom %Undefined%))',
        '''(= (hyg:obs-move $sp0 $p0 $tip $moves $prof $sort $term $fm)
   (let* (($fp (gslt:form-probe-point $sp0 $sort $term $prof))
          ($fc (modal:formula $sp0 $prof $fm)))
     (case (Pair $fp $fc)
       (((Pair (Ok (StagePoint $spx (Object $cs) $cx)) (Ok $code))
         (let* (($pt (point $cs $cx))
                ($sr (one (collapse (modal:decide (Access declared $p0 $prof) $pt $code))))
                ($tr (case $sr
                       (((Decision $sg $pf) (one (collapse (tag-mod (modal:result (modal:deliver $tip $moves declared $sg $pt $code $pf $prof presentation))))))
                        ($o (DEC-BAD $o))))))
           (Pair (case $sr (((Decision $s2 $p2) (MOD $s2)) ($o $o))) $tr)))
        ($bad (FORM-BAD $bad))))))''',
        '(: hyg:check (-> %Undefined% %Undefined% %Undefined% Atom Atom Atom %Undefined%))',
        '''(= (hyg:check $role $word $file $sort $term $bterm)
   (let* (($prof (gslt:stage-profile 20000 presentation))
          ($rprof (gslt:route-profile $prof))
          ($c0 (one (collapse (gslt:compile-probe-stage (stage $file "Src") LNil)))))
     (case $c0
       (((Ok $sp0)
         (let* (((StageProgram $st0 $src0 $p0) $sp0)
                ($rr (one (collapse (modal:route $sp0 (LCons (to (stage $file "Ext") (interpret (sorts) (operators) (judgments))) LNil) LNil $rprof)))))
           (case $rr
             (((Ok $tip $moves)
               (let* (($r_box ''' + ('(hyg:obs-move $sp0 $p0 $tip $moves $prof $sort $term (box top))' if check_box else '(Pair (MOD yes) (MOD yes))') + ''')
                      ($r_dia (hyg:obs-move $sp0 $p0 $tip $moves $prof $sort $term (dia top)))
                      ($r_bnd (hyg:obs-move $sp0 $p0 $tip $moves $prof $sort $bterm (dia top))))
                 (println! (HYG $role $word MAP-OK $r_box $r_dia $r_bnd))))
              ($rb (println! (HYG $role $word (ROUTE-BAD $rb) SKIP SKIP SKIP)))))))
        ((gslt:invalid "the module does not parse" $d)
         (println! (HYG $role $word PARSE-KW PARSE-KW PARSE-KW PARSE-KW)))
        ($bad
         (println! (HYG $role $word (COMPILE-FAIL $bad) SKIP SKIP SKIP)))))))''',
    ]
    calls = []
    for k, (role, word) in enumerate(items):
        mod, sort_a, term_a, bterm_a = make_hygiene_module(role, word)
        mf = work / f"hyg_{role}_{word}.module"
        mf.write_text(mod)
        calls.append(f'  ($u_{k} (hyg:check {json.dumps(role)} {json.dumps(word)} {json.dumps(str(mf))} {sort_a} {term_a} {bterm_a}))')
    lines.append("!(let* (\n" + "\n".join(calls) + "\n) done)")
    drv = work / f"hyg_batch_{bidx:02d}.metta"
    drv.write_text("\n".join(lines) + "\n")
    out = [l for l in run_cetta(binary, drv).splitlines() if l.startswith("(HYG ")]
    if len(out) != len(items):
        return 0, 0, [f"hygiene batch {bidx}: expected {len(items)} lines, got {len(out)}"]
    want = "MAP-OK (Pair (MOD yes) (MOD yes)) (Pair (MOD yes) (MOD yes)) (Pair (MOD yes) (MOD yes))"
    ok = kw = 0
    failures: list[str] = []
    for (role, word), line in zip(items, out, strict=True):
        if "PARSE-KW" in line:
            kw += 1
        elif want in line:
            ok += 1
        else:
            failures.append(f"[law6:{role}:{word}] {line[:180]}")
    return ok, kw, failures


# ---------------------------------------------------------------------------
# Negative soundness checks for gslt:check-transform-map (steps & paths)
# ---------------------------------------------------------------------------

CORE_NEGATIVES: list[tuple[str, str, str, str, bool, bool]] = [
    # (case_id, mod_key, src_theory, tgt_theory, check_id, expect_accept)
    ("neg_ho_swap_to_noswap", "bind", "HoSwapSrc", "HoSwapNoSwap", True, False),
    ("neg_ho_swap_to_drop_one", "bind", "HoSwapSrc", "HoSwapDropOne", False, False),
    ("neg_ho_nested_impl_noflip", "bind", "HoNestedSrc", "HoNestedNoFlip", True, False),
    ("neg_ho_eq_exchange_noflip", "bind", "HoEqExchSrc", "HoEqExchNoFlip", True, False),
    ("neg_fresh_uncond_to_fresh", "fresh", "FreshUncondSrc", "FreshGuardedTgt", True, False),
    ("neg_fresh_wrong_var", "fresh", "FreshOneSrc", "FreshWrongVarTgt", True, False),
    ("neg_fresh_extra_prem", "fresh", "FreshOneSrc", "FreshExtraPremTgt", False, False),
    ("neg_eq_uncond_to_fresh", "fresh", "EqUncondFreshSrc", "EqFreshTgt", True, False),
    ("neg_cong_uncond_to_fresh", "fresh", "CongUncondFreshSrc", "CongFreshTgt", True, False),
    ("neg_apart_uncond_to_apart", "apart", "ApartUncondSrc", "ApartGuardedTgt", True, False),
    ("neg_eq_uncond_to_apart", "apart", "EqUncondApartSrc", "EqApartTgt", True, False),
    ("neg_cong_uncond_to_apart", "apart", "CongUncondApartSrc", "CongApartTgt", True, False),
    ("neg_petri_drop_rest", "petri", "PetriSrc", "PetriDropRest", True, False),
    ("neg_petri_wrong_rhs", "petri", "PetriSrc", "PetriWrongRhs", False, False),
    ("neg_sort_param_mono", "poly", "PolySrc", "PolyMonoTgt", True, False),
    ("neg_premise_swap", "poly", "PremSwapSrc", "PremSwapTgt", True, False),
    # Scoped hypothesis & fresh-vs-old-term soundness (positive controls + rejections)
    ("pos_hyp_wrap", "hyp", "Src", "Wrap", False, True),
    ("pos_hyp_more", "hyp", "Src", "More", False, True),
    ("pos_hyp_gen_wrap", "hyp", "GenSrc", "GenWrap", False, True),
    ("pos_hyp_gen_at_b", "hyp", "GenSrcN", "GenAtBN", False, True),
    ("neg_hyp_no_basis", "hyp", "Src", "NoBasis", True, False),
    ("neg_hyp_swapped", "hyp", "Src", "Swapped", False, False),
    ("neg_hyp_other_r", "hyp", "Src", "OtherR", False, False),
    ("neg_hyp_gen_at_a", "hyp", "GenSrcN", "GenAtAN", True, False),
]


def run_negative_batch(binary: Path, work: Path, bidx: int,
                       mod_files: dict[str, Path],
                       items: list[tuple[str, str, str, str, bool, bool]]) -> tuple[int, list[str]]:
    lines = [
        f'!(import! &self {json.dumps(str(MODAL_LIB))})',
        '(= (one $c) (case $c ((() EMPTY) (($x) $x) ($m (MULTI $m)))))',
        '(= (tag $r) (case $r (((TheoryMapWitnesses $a $b $c $d) ACCEPTED) ((TransportPending $p $l) (PENDING $p)) ((gslt:invalid $w $d) (REFUSED $w)) (EMPTY EMPTY) ($o (OTHER $o)))))',
        '''(= (neg:run-mode $mode $pres $tgt $map $readings)
   (tag (one (collapse (gslt:map-result (gslt:check-map-interpretation $mode $map $pres $tgt $readings "budget=24000"))))))''',
        '''(= (neg:id false $src_rd $pres) SKIP)
(= (neg:id true $src_rd $pres)
   (case (gslt:read-interpretation $src_rd $pres (interpret (sorts) (operators) (judgments)))
     (((Ok $map $readings) (neg:run-mode steps $pres $pres $map $readings))
      ($bad (tag (gslt:map-result $bad))))))''',
        '''(= (neg:check $cid $do_id $use_top $file $src $tgt)
   (let* (($src_rd (gslt:map-reading $file $src LNil))
          ($tgt_th (gslt:map-theory $file $tgt LNil)))
     (case (Pair $src_rd $tgt_th)
       (((Pair (MapReading $pres $_) (MapTheory $b $bv))
         (let* (($id (neg:id $do_id $src_rd $pres))
                ($interp (gslt:read-interpretation $src_rd $tgt_th (interpret (sorts) (operators) (judgments))))
                ($st (if (== $use_top true)
                         (tag (one (collapse (gslt:check-transform-map-in steps ($file $src) ($file $tgt) LNil (interpret (sorts) (operators) (judgments)) "budget=24000"))))
                         (case $interp
                           (((Ok $map $readings) (neg:run-mode steps $pres $tgt_th $map $readings))
                            ($bad (tag (gslt:map-result $bad)))))))
                ($pa (case $interp
                       (((Ok $map $readings) (neg:run-mode paths $pres $tgt_th $map $readings))
                        ($bad (tag (gslt:map-result $bad)))))))
           (println! (NEG $cid $id $st $pa))))
        ($bad (println! (NEG $cid (LOAD-ERR $bad) (LOAD-ERR $bad) (LOAD-ERR $bad))))))))''',
    ]
    calls = [
        f'  ($u_{k} (neg:check {json.dumps(cid)} {"true" if do_id else "false"} {"true" if (bidx == 1 and k == 0) else "false"} {json.dumps(str(mod_files[mkey]))} {json.dumps(src)} {json.dumps(tgt)}))'
        for k, (cid, mkey, src, tgt, do_id, _) in enumerate(items)
    ]
    lines.append("!(let* (\n" + "\n".join(calls) + "\n) done)")
    drv = work / f"neg_batch_{bidx:02d}.metta"
    drv.write_text("\n".join(lines) + "\n")
    out = [l for l in run_cetta(binary, drv).splitlines() if l.startswith("(NEG ")]
    if len(out) != len(items):
        return 0, [f"negative batch {bidx}: expected {len(items)} lines, got {len(out)}"]
    failures: list[str] = []
    for (cid, _, _, _, do_id, expect_accept), line in zip(items, out, strict=True):
        [(_, _, id_r, st_r, pa_r)] = forms(line)
        id_s, st_s, pa_s = display(id_r), display(st_r), display(pa_r)
        if do_id and id_s != "ACCEPTED":
            failures.append(f"[{cid}] positive control identity failed: id={id_s}")
        if expect_accept:
            if st_s != "ACCEPTED" or pa_s != "ACCEPTED":
                failures.append(f"[{cid}] valid map rejected (steps={st_s}, paths={pa_s})")
        elif st_s == "ACCEPTED" or pa_s == "ACCEPTED":
            failures.append(f"[{cid}] SOUNDNESS HOLE: accepted wrong map (steps={st_s}, paths={pa_s})")
        if "EMPTY" in (id_s, st_s, pa_s):
            failures.append(f"[{cid}] SILENT EMPTY from check-transform-map: id={id_s} steps={st_s} paths={pa_s}")
    return len(items), failures


# ---------------------------------------------------------------------------
# Bracketed prepared-language index lifecycle checks
# ---------------------------------------------------------------------------

def run_bracket_lifecycle_check(binary: Path, work: Path) -> tuple[int, list[str]]:
    """Verify open/close-prepared-language and open/close-term-index lifecycle:
    nested reverse & outer-first close, zero-result and multi-result finish,
    cleanup on invalid/refused declarations as well as success, and exact store
    hygiene (no per-language new spaces; only the integer ref-next remains)."""
    drv = work / "bracket_lifecycle.metta"
    drv.write_text(f'''!(import! &self {json.dumps(str(COMP_LIB))})

(= (lc:cycles $n $lang)
   (if (<= $n 0) ok
       (let* (($o (gslt:open-prepared-language $lang))
              ($_ (gslt:close-prepared-language $o)))
         (lc:cycles (- $n 1) $lang))))

(= (lc:store-clean) (gslt:term-indexes-closed))

!(let* (($r1 (grule "Grow" "RedSort" LNil none wrapped))
        ($r2 (grule "Grow" "BlueSort" LNil none wrapped))
        ($r3 (grule (instantiated "Foo" LNil) "S1" LNil none wrapped))
        ($r4 (grule "Bag" "BagSort" (LCons (psimple "x" (tcoll bag (tbase "T"))) LNil) none bare))
        ($r5 (grule "Idx" "Vec" LNil (indexed LNil LNil "Vec") wrapped))
        ($termsA (LCons $r1 (LCons $r3 (LCons $r2 (LCons $r4 (LCons $r5 LNil))))))
        ($termsB (LCons (grule "Grow" "OnlyB" LNil none wrapped) LNil))
        ($typesA (LCons "RedSort" (LCons "BlueSort" (LCons "S1" (LCons "BagSort" (LCons "Vec" (LCons "T" LNil)))))))
        ($langA (language "A" $typesA $termsA LNil LNil))
        ($langB (language "B" (LCons "OnlyB" LNil) $termsB LNil LNil))

        ; 1. Open twice, close in reverse order: outer A stays valid after inner B closes
        ($oA (gslt:open-prepared-language $langA))
        ($oB (gslt:open-prepared-language $langB))
        ($iA (gslt:language-term-index $oA))
        ($iB (gslt:language-term-index $oB))
        ($rev_b_during (== (gslt:categories-at "Grow" LNil $iB) (gslt:categories-at "Grow" LNil $termsB)))
        ($_cB (gslt:close-prepared-language $oB))
        ($rev_a_after_b (and (== (gslt:categories-at "Grow" LNil $iA) (gslt:categories-at "Grow" LNil $termsA))
                             (and (== (gslt:find-rule (instantiated "Foo" LNil) $iA)
                                      (gslt:find-rule (instantiated "Foo" LNil) $termsA))
                                  (and (== (gslt:collection-operations bag none $iA)
                                           (gslt:collection-operations bag none $termsA))
                                       (and (== (gslt:language-terms $oA) $termsA)
                                            (and (== (gslt:language-types $oA) $typesA)
                                                 (== (gslt:has-indexed $iA) True)))))))
        ($_cA (gslt:close-prepared-language $oA))
        ($clean_after_rev (lc:store-clean))

        ; 2. Open twice, close outer first: inner B stays valid after outer A closes
        ($oA2 (gslt:open-prepared-language $langA))
        ($oB2 (gslt:open-prepared-language $langB))
        ($_cA2 (gslt:close-prepared-language $oA2))
        ($fwd_b_after_a (== (gslt:categories-at "Grow" LNil (gslt:language-term-index $oB2))
                            (gslt:categories-at "Grow" LNil $termsB)))
        ($_cB2 (gslt:close-prepared-language $oB2))
        ($clean_after_fwd (lc:store-clean))

        ; 3. Zero-result read cleanup (both finish-prepared-language and finish-term-index)
        ($z_lang (collapse (let $oz (gslt:open-prepared-language $langA)
                             (gslt:finish-prepared-language $oz (collapse (empty))))))
        ($clean_after_zero_lang (and (== $z_lang ()) (lc:store-clean)))
        ($z_idx (collapse (let $iz (gslt:open-term-index $termsA)
                            (gslt:finish-term-index $iz (collapse (empty))))))
        ($clean_after_zero_idx (and (== $z_idx ()) (lc:store-clean)))

        ; 4. Multi-result replay + cleanup
        ($m_res (collapse (let $om (gslt:open-prepared-language $langA)
                            (gslt:finish-prepared-language $om (collapse (superpose ("alpha" "beta")))))))
        ($clean_after_multi (and (== $m_res ("alpha" "beta")) (lc:store-clean)))

        ; 5. Cleanup on invalid/refused transform-language-at and unformable form-declarations
        ($bad_rw (rewrite "Bad" LNil LNil (apply "MissingOp" LNil) (apply "MissingOp" LNil) none))
        ($lang_bad (language "Bad" (LCons "T" LNil) (LCons (grule "Ok" "T" LNil none wrapped) LNil) LNil (LCons $bad_rw LNil)))
        ($ref_res (gslt:transform-language-at $lang_bad LNil LNil))
        ($clean_after_refusal (and (== (car-atom $ref_res) gslt:invalid) (lc:store-clean)))

        ($need_t (grule "NeedT" "T" (LCons (psimple "x" (tbase "T")) LNil) none wrapped))
        ($terms_bare_bad (LCons $need_t $termsA))
        ($bad_bare_rw (rewrite "NoForm" LNil LNil (apply "NeedT" (LCons (coll set LNil none) LNil))
                                                  (apply "NeedT" (LCons (coll set LNil none) LNil)) none))
        ($lang_bare_bad (language "BadBare" $typesA $terms_bare_bad LNil (LCons $bad_bare_rw LNil)))
        ($fd_bad (gslt:form-declarations $lang_bare_bad))
        ($clean_after_fd_bad (and (not (== (gslt:bad-in $fd_bad) none)) (lc:store-clean)))

        ; 6. Cleanup on successful transform-language-at + 20 open/close cycles
        ($ok_rw (rewrite "Step" LNil LNil (apply "Ok" LNil) (apply "Ok" LNil) none))
        ($lang_ok (language "Good" (LCons "T" LNil) (LCons (grule "Ok" "T" LNil none wrapped) LNil) LNil (LCons $ok_rw LNil)))
        ($ok_res (gslt:transform-language-at $lang_ok LNil LNil))
        ($cyc_res (lc:cycles 20 $langA))
        ($clean_after_ok (and (== (car-atom $ok_res) Compiled) (and (== $cyc_res ok) (lc:store-clean)))))
   (println! (BRACKET-LIFECYCLE
     rev_b_during $rev_b_during
     rev_a_after_b $rev_a_after_b
     clean_after_rev $clean_after_rev
     fwd_b_after_a $fwd_b_after_a
     clean_after_fwd $clean_after_fwd
     clean_after_zero_lang $clean_after_zero_lang
     clean_after_zero_idx $clean_after_zero_idx
     clean_after_multi $clean_after_multi
     clean_after_refusal $clean_after_refusal
     clean_after_fd_bad $clean_after_fd_bad
     clean_after_ok $clean_after_ok)))
''')
    out = run_cetta(binary, drv).splitlines()
    errs: list[str] = []
    line = next((l for l in out if l.startswith("(BRACKET-LIFECYCLE ")), None)
    if line is None:
        return 0, [f"bracket_lifecycle: missing BRACKET-LIFECYCLE line (stdout={out[:4]})"]
    keys = [
        "rev_b_during", "rev_a_after_b", "clean_after_rev",
        "fwd_b_after_a", "clean_after_fwd",
        "clean_after_zero_lang", "clean_after_zero_idx", "clean_after_multi",
        "clean_after_refusal", "clean_after_fd_bad", "clean_after_ok",
    ]
    for k in keys:
        if f"{k} true" not in line.lower():
            errs.append(f"bracket_lifecycle: {k} failed in {line}")
    return len(keys), errs


# ---------------------------------------------------------------------------
# Main entrypoint
# ---------------------------------------------------------------------------

def check_shared_image(binary: Path, work: Path) -> None:
    """One premise shared by two target steps must keep its declared policy."""
    source = work / "diff_mods" / "OpImgCore.module"
    route = single_hop(source, "PathTarget", COPY_TRIGGER)
    driver = work / "shared-path.metta"
    driver.write_text(f'''!(import! &self {json.dumps(str(MODAL_LIB))})
(= (mapped-path $frames $start $end $moves $profile)
   (let* (($source (prove "T" ("Trig" ("A")) ~> ("Done")))
          (($proof $_) (gslt:run-stage-goal $start (view:wrap $frames ~> $source) $profile))
          ($claim (view:wrap $frames ~> (prove "T" ("Trig" ("A")) ~> ("Done") $proof))))
     (case (modal:claim $moves path $claim $profile)
       (((Ok $path)
         (let* (((Pair $policy $plain) (view:unframe $path))
                ($steps (if (== $policy compatible) (view:segments read $plain) $plain)))
           (report $path (gslt:run-stage-goal $end (check-proof $path) $profile)
             (gslt:one-step-image $steps))))
        ($bad $bad)))))
!(let* (($profile (gslt:stage-profile 28000 presentation))
        ((Ok $stage) (gslt:compile-inference-stage (stage {json.dumps(str(source))} "Src") LNil))
        ((Ok $tip $moves) (modal:route $stage {route} LNil (gslt:route-profile $profile)))
        ((StageProgram $_ $_ $start) $stage)
        ((StageProgram $_ $_ $end) $tip))
    (mapped-path (superpose (declared compatible)) $start $end $moves $profile))
''')
    rows = run_cetta(binary, driver).splitlines()
    assert len(rows) == 3 and rows[0] == "true", rows
    policies = set()
    for row in rows[1:]:
        (tag, path, replay, narrow), = forms(row)
        assert tag == "report", row
        compatible = path[0] == "compatible"
        policies.add(compatible)
        expected = "compatible-proof" if compatible else "proof"
        assert len(replay) == 1 and replay[0][:2] == (expected, "checked"), row
        claim = path[1] if compatible else path
        _, _, start, direction, end, witness = claim
        assert direction == "~>*" and narrow == ("TransportPending", "proper-step-image", (start, end, "2")), row
        apply, (binder, (_, left, right)), premise = witness
        assert (apply, binder, premise[0]) == ("@apply", "lam", "prove"), row
        assert all((edge[0] == "compatible") == compatible for edge in (left, right)), row
        assert display(witness).count("(premises ^0)") == 2, row
    assert policies == {True, False}, rows


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--gslt-source", type=Path, default=None,
                        help="Optional GSLT examples directory (e.g. Mettapedia/metta/gslt)")
    parser.add_argument("--full", action="store_true",
                        help="Run expanded differential coverage and full Law 6 hygiene sweep")
    parser.add_argument("--only", default=None,
                        help="Regular expression selecting matching case IDs (skips non-matching sections)")
    parser.add_argument("--jobs", type=int, default=4, help="Worker parallelism")
    args = parser.parse_args()

    binary = args.cetta.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    gslt_source = args.gslt_source.resolve(strict=True) if args.gslt_source else None
    only_re = re.compile(args.only) if args.only else None

    t0 = time.perf_counter()
    failures: list[str] = []

    # 1. Build differential groups (hoisted per route)
    diff_cases = build_differential_cases(work, args.full, gslt_source)
    if only_re:
        diff_cases = [c for c in diff_cases if only_re.search(c.case_id)]
    # Keep both projections where the evidence itself is under test.
    diff_cases += [replace(c, indexed=True) for c in diff_cases
                   if c.check_same_reading or c.case_id in IDENTIFIED]
    if any(c.case_id.startswith("share_trig_") for c in diff_cases):
        check_shared_image(binary, work)
    if any(c.case_id.startswith("full_r1_dup_") for c in diff_cases):
        # Copying the operand of Wrap can take two steps at T. Keep
        # the original receiver as a negative control. The positive
        # receiver above also accepts a path at the FireTrig premise.
        file = json.dumps(str(work / "diff_mods" / "OpImgCore.module"))
        driver = work / "duplicate-grades.metta"
        driver.write_text(f'''!(import! &self {json.dumps(str(MODAL_LIB))})
!(gslt:check-transform-path-map ({file} "Src") ({file} "Tgt") LNil {OP_DUP} "budget=28000")
!(gslt:rewrite-grades (gslt:check-transform-path-map ({file} "Src") ({file} "PathTarget")
     LNil {OP_DUP} "budget=28000"))
''')
        rows = run_cetta(binary, driver).splitlines()
        if rows != ["true", '(TransportPending rewrite-premises "FireTrig")', "paths"]:
            failures.append(f"unexpected grades for duplicated Wrap: {str(rows)[:240]}")
    by_route: dict[tuple, list[DiffCase]] = defaultdict(list)
    for c in diff_cases:
        by_route[(c.indexed, c.src_file.name, c.src_theory, c.tgt_file.name, c.tgt_theory,
                  c.hop_list, c.hop1_list or "", c.hop2_list or "")].append(c)
    route_groups = list(by_route.values())
    # Pack 2-hop Law 2 routes alone and 1-hop routes 2 per chunk for balanced latency
    diff_chunks: list[list[list[DiffCase]]] = []
    cur: list[list[DiffCase]] = []
    for g in route_groups:
        is_heavy = bool(g[0].hop1_list or any(c.check_law1 for c in g))
        if is_heavy:
            if cur:
                diff_chunks.append(cur); cur = []
            diff_chunks.append([g])
        else:
            cur.append(g)
            if len(cur) >= 2:
                diff_chunks.append(cur); cur = []
    if cur:
        diff_chunks.append(cur)

    # 2. Build Law 6 hygiene batches (all 8 roles covered in default mode)
    if args.full:
        roles = ["sort", "op", "judgment", "rule", "eq", "inf", "var", "binder"]
        hyg_items = [(r, w) for w in HYGIENE_WORDS_FULL for r in roles]
        hyg_chunk = 8
    else:
        hyg_items = [
            ("sort", "Free"), ("op", "witness"), ("judgment", "read"),
            ("rule", "prove"), ("eq", "proof"), ("inf", "step"),
            ("var", "premises"), ("binder", "fresh"),
        ]
        hyg_chunk = 2
    if only_re:
        hyg_items = [(r, w) for r, w in hyg_items if only_re.search(f"law6:{r}:{w}")]
    hyg_batches = [hyg_items[i:i + hyg_chunk] for i in range(0, len(hyg_items), hyg_chunk)]

    # 3. Build negative soundness batches (split across 6 compact modules, 3 per batch)
    neg_dir = work / "negatives"
    neg_dir.mkdir(parents=True, exist_ok=True)
    neg_mods = {
        "bind": neg_dir / "NegBind.module",
        "fresh": neg_dir / "NegFresh.module",
        "apart": neg_dir / "NegApart.module",
        "petri": neg_dir / "NegPetri.module",
        "poly": neg_dir / "NegPolyPrem.module",
        "hyp": neg_dir / "NegHypotheses.module",
    }
    for key, text in [
        ("bind", NEG_BIND_MOD), ("fresh", NEG_FRESH_MOD), ("apart", NEG_APART_MOD),
        ("petri", NEG_PETRI_MOD), ("poly", NEG_POLY_MOD), ("hyp", NEG_HYP_MOD),
    ]:
        neg_mods[key].write_text(text)
    neg_items = [x for x in CORE_NEGATIVES if not only_re or only_re.search(x[0])]
    neg_batches = [neg_items[i:i + 3] for i in range(0, len(neg_items), 3)]
    run_law5 = (not only_re) or bool(only_re.search("law5"))
    run_bracket = (not only_re) or bool(only_re.search("bracket"))

    # Execute all sections across the worker pool so default run stays well under 60s
    diff_carried = diff_pending = diff_total = 0
    hyg_ok = hyg_kw = 0
    neg_total = 0
    law5_total = 0
    bracket_total = 0

    (work / "hygiene").mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        f_l5 = pool.submit(run_law5_section, binary, work, gslt_source) if run_law5 else None
        f_br = pool.submit(run_bracket_lifecycle_check, binary, work) if run_bracket else None
        f_diff = [pool.submit(run_diff_chunk, binary, work, i + 1, ch)
                  for i, ch in enumerate(diff_chunks)]
        f_hyg = [pool.submit(run_hygiene_batch, binary, work / "hygiene", i + 1, items, args.full)
                 for i, items in enumerate(hyg_batches)]
        f_neg = [pool.submit(run_negative_batch, binary, neg_dir, i + 1, neg_mods, items)
                 for i, items in enumerate(neg_batches)]

        for f in f_diff:
            c, p, tot, errs = f.result()
            diff_carried += c; diff_pending += p; diff_total += tot
            failures.extend(errs)
        for f in f_hyg:
            ok, kw, errs = f.result()
            hyg_ok += ok; hyg_kw += kw
            failures.extend(errs)
        for f in f_neg:
            tot, errs = f.result()
            neg_total += tot
            failures.extend(errs)
        if f_l5 is not None:
            law5_total, l5_errs = f_l5.result()
            failures.extend(l5_errs)
        if f_br is not None:
            bracket_total, br_errs = f_br.result()
            failures.extend(br_errs)

    dt = time.perf_counter() - t0
    print(f"Differential modal transport ({'full' if args.full else 'default'}, {dt:.1f}s):")
    print(f"  Laws 1-4 & 7-row differential: {diff_total} cases "
          f"(carried={diff_carried}, honest_pending={diff_pending})")
    print(f"  Law 5 (rewrites_resp_left):    {law5_total} checks")
    print(f"  Law 6 (hygiene):               {hyg_ok} ok, {hyg_kw} grammar-kw")
    print(f"  Negative map soundness:        {neg_total} mutations (steps & paths + identity controls)")
    print(f"  Prepared index lifecycle:      {bracket_total} checks")

    if failures:
        print(f"\nFAILED ({len(failures)} issue(s)):")
        for msg in failures:
            print(f"  - {msg}")
        return 1
    print("All differential, law (1-6), regression, and negative soundness checks passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
