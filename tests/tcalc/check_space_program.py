#!/usr/bin/env python3
"""Verify generic space-program recognition, derivation, execution, and shape mismatches."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess

from check_transform_steps import alpha
from transform_program import trees

ROOT = Path(__file__).resolve().parents[2]
SPACE_PROGRAM_IMPL = ROOT / "lib/gslt/compilation/space_program.metta"
SPACE_PROGRAM_ENTRY = ROOT / "lib/tcalc_gslt_space_program.metta"
RHO_MODULE = ROOT / "tests/tcalc/modules/gslt/Rho.module"
PETRI_MODULE = ROOT / "tests/tcalc/modules/gslt/Petri.module"
CCS_MODULE = ROOT / "tests/tcalc/modules/gslt/CCS.module"
LAMBDA_MODULE = ROOT / "tests/tcalc/modules/gslt/FullLambda.module"
ACTING_REWRITES_MODULE = ROOT / "examples/ActingRewrites.module"
ITER_POLL_MODULE = ROOT / "examples/IterPoll.module"

GUARDED_ROWS = """Module Survey {
  Theory Survey() {
    Types { Item; World; }
    Terms {
      A . |- "a" : Item;
      B . |- "b" : Item;
      C . |- "c" : Item;
      Bag . xs:HashBag(Item) |- "{" xs.*sep(",") "}" : World;
    }
    Judgments { holds(World, Item); }
    Inferences { Member(x:Item, tail:HashBag(Item)): holds("Bag"({x, ...tail}), x); }
    Rewrites {
      Move(rest:HashBag(Item)): if not holds("Bag"({"A", ...rest}), "B")
        then {"A", ...rest} ~> {"C", ...rest};
    }
  }
  theory Survey()
}
"""

SCOPED_GUARD = """Module ScopeChoice {
  Theory ScopeChoice() {
    Types { Channel; Event; Store; }
    Terms {
      Named . |- "named" : Channel;
      Tag . n:Channel |- "tag" n : Event;
      Listen . ^p:[Channel -> Event] |- "listen" p : Event;
      Block . ^p:[Channel -> Event] |- "block" p : Event;
      Hold . p:Event |- "hold" p : Event;
      Fired . |- "done" : Event;
      Events . es:HashBag(Event) |- "{" es.*sep(",") "}" : Store;
    }
    Judgments { has(Store, Event); }
    Inferences { Pick(part:Event, extra:HashBag(Event)): has("Events"({part, ...extra}), part); }
    Rewrites {
      Run(more:HashBag(Event)):
        if not has("Events"({"Listen"(^.p), ...more}), "Block"(^.p))
        then {"Listen"(^.p), ...more} ~> {"Fired", ...more};
    }
  }
  theory ScopeChoice()
}
"""

EXPECTED_RHO_REFLECTIVE_AWAIT = """(step one)
(space multiset)
(normal-cancel (NQuote (PDrop $x)) $x)
(normal-carrier PPar bag flatten (unit (PZero)) open)
"""

DIRECT_CHAN_MODULE = """Module DirectChan {
  Theory DirectChan() {
    Types { Msg; Chan; Val; }
    Terms {
      "Empty" . |- "empty" : Msg;
      "Bag" . ms:HashBag(Msg) |- "{" ms sep("|") "}" : Msg ![flatten, unit "Empty"];
      "C1" . |- "c1" : Chan;
      "V1" . |- "v1" : Val;
      "Done" . v:Val |- "done" "(" v ")" : Msg;
      "Emit" . c:Chan, v:Val |- "emit" "(" c "," v ")" : Msg;
      "Wait" . c:Chan, ^k:[Val -> Msg] |- "wait" "(" c "," k ")" : Msg;
    }
    Equations {}
    Rewrites {
      "Deliver" . c:Chan, v:Val, k:Msg |- {"Wait"(c, ^.k), "Emit"(c, v), ...rest} ~> {[v/#0]k, ...rest};
      BagCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory DirectChan()
}
"""

DIRECT_CHAN_OVERLAP_MODULE = """Module DirectChanOverlap {
  Theory DirectChanOverlap() {
    Types { Msg; Chan; Val; }
    Terms {
      "Empty" . |- "empty" : Msg;
      "Bag" . ms:HashBag(Msg) |- "{" ms sep("|") "}" : Msg ![flatten, unit "Empty"];
      "C1" . |- "c1" : Chan;
      "V1" . |- "v1" : Val;
      "Done" . v:Val |- "done" "(" v ")" : Msg;
      "Emit" . c:Chan, v:Val |- "emit" "(" c "," v ")" : Msg;
      "Wait" . c:Chan, ^k:[Val -> Msg] |- "wait" "(" c "," k ")" : Msg;
    }
    Equations {}
    Rewrites {
      "Deliver" . c:Chan, v:Val, k:Msg |- {"Wait"(c, ^.k), "Emit"(c, v), ...rest} ~> {[v/#0]k, ...rest};
      "Cancel" . c:Chan, k:Msg |- {"Wait"(c, ^.k), ...rest} ~> {"Empty", ...rest};
      BagCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory DirectChanOverlap()
}
"""

DIRECT_CHAN_SMUGGLE_MODULE = """Module DirectChanSmuggle {
  Theory DirectChanSmuggle() {
    Types { Msg; Chan; Val; }
    Terms {
      "Empty" . |- "empty" : Msg;
      "Bag" . ms:HashBag(Msg) |- "{" ms sep("|") "}" : Msg ![flatten, unit "Empty"];
      "C1" . |- "c1" : Chan;
      "V1" . |- "v1" : Val;
      "Done" . v:Val |- "done" "(" v ")" : Msg;
      "Emit" . c:Chan, v:Val |- "emit" "(" c "," v ")" : Msg;
      "Wait" . c:Chan, ^k:[Val -> Msg] |- "wait" "(" c "," k ")" : Msg;
      "Box" . c:Chan, ^k:[Val -> Msg] |- "box" "(" c "," k ")" : Msg;
    }
    Equations {}
    Rewrites {
      "Deliver" . c:Chan, v:Val, k:Msg |- {"Wait"(c, ^.k), "Emit"(c, v), ...rest} ~> {[v/#0]k, ...rest};
      "Unbox" . c:Chan, k:Msg |- {"Box"(c, ^.k), ...rest} ~> {"Wait"(c, ^.k), ...rest};
      BagCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory DirectChanSmuggle()
}
"""

DIRECT_CHAN_SPAWN_TEMPLATE_MODULE = """Module DirectChanSpawnTemplate {
  Theory DirectChanSpawnTemplate() {
    Types { Msg; Chan; Val; }
    Terms {
      "Empty" . |- "empty" : Msg;
      "Bag" . ms:HashBag(Msg) |- "{" ms sep("|") "}" : Msg ![flatten, unit "Empty"];
      "C1" . |- "c1" : Chan;
      "V1" . |- "v1" : Val;
      "Done" . v:Val |- "done" "(" v ")" : Msg;
      "Emit" . c:Chan, v:Val |- "emit" "(" c "," v ")" : Msg;
      "Wait" . c:Chan, ^k:[Val -> Msg] |- "wait" "(" c "," k ")" : Msg;
    }
    Equations {}
    Rewrites {
      "Deliver" . c:Chan, v:Val, k:Msg |- {"Wait"(c, ^.k), "Emit"(c, v), ...rest} ~> {[v/#0]k, "Wait"(c, ^."Done"(#0)), ...rest};
      BagCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory DirectChanSpawnTemplate()
}
"""

UNARY_WAIT_MODULE = """Module UnaryWait {
  Theory UnaryWait() {
    Types { Msg; Val; }
    Terms {
      "Empty" . |- "empty" : Msg;
      "Bag" . ms:HashBag(Msg) |- "{" ms sep("|") "}" : Msg ![flatten, unit "Empty"];
      "V1" . |- "v1" : Val;
      "Done" . v:Val |- "done" "(" v ")" : Msg;
      "Emit" . v:Val |- "emit" "(" v ")" : Msg;
      "Wait" . ^k:[Val -> Msg] |- "wait" "(" k ")" : Msg;
      "Box" . ^b:[Msg -> Msg] |- "box" "(" b ")" : Msg;
    }
    Equations {}
    Rewrites {
      "Deliver" . v:Val, k:Msg |- {"Wait"(^.k), "Emit"(v), ...rest} ~> {[v/#0]k, ...rest};
      BagCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory UnaryWait()
}
"""

EXPECTED_RHO_REFLECTIVE = """(step one)
(space multiset)
(normal-cancel (NQuote (PDrop $x)) $x)
(normal-carrier PPar bag flatten (unit (PZero)) open)
(transform Comm (take (PInput $n (x0. (x1. (@apply $p x0 x1)))) (POutput $n $q)) (make (@apply $p (NQuote $q) $q)))
"""

EXPECTED_RHO_ORDINARY = """(step one)
(space multiset)
(normal-cancel (NQuote (PDrop $x)) $x)
(normal-carrier PPar bag flatten (unit (PZero)) open)
(transform Comm (take (PInput $n (x0. (x1. (@apply $p x0 x1)))) (POutput $n $q)) (make (@apply $p (NQuote $q) (PDrop (NQuote $q)))))
"""

EXPECTED_PETRI = """(step one)
(space multiset)
(transform ConsumeAB (take (A) (B)) (make (C) (D)))
(transform RecycleC (take (C)) (make (A)))
(transform heat (take (MarkingBag (cons $first $rest))) (make $first (MarkingBag $rest)))
(transform clearBag (take (MarkingBag (nil))) (make))
"""

EXPECTED_CCS_PREFIX = """(step one)
(space multiset)
(normal-carrier CPar bag flatten (unit (CNil)) open)
(transform React (take (CAct $a $p) (CCoAct $a $q)) (make $p $q))
(transform Tau (take (CTau $p)) (make $p))
"""

CCS_PREFIX_MODULE = """Module CCSPrefix {
  Theory CCSPrefix() {
    Types {
      Proc;
      Name;
    }
    Terms {
      "CNil" .  |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "CAct" . a:Name, p:Proc |- a "." p : Proc;
      "CCoAct" . a:Name, p:Proc |- "~" a "." p : Proc;
      "CTau" . p:Proc |- "tau" "." p : Proc;
      "NZero" .  |- "a" : Name;
      "NNext" . a:Name |- a "'" : Name;
    }
    Equations {
    }
    Rewrites {
      "React" . a:Name, p:Proc, q:Proc |- {"CAct"(a, p), "CCoAct"(a, q), ...rest} ~> {p, q, ...rest};
      "Tau" . p:Proc |- {"CTau"(p), ...rest} ~> {p, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory CCSPrefix()
}
"""

CCS_PREFIX_SINGLE_MEMBER = """Module CCSPrefixSingle {
  Theory CCSPrefixSingle() {
    Types {
      Proc;
      Name;
    }
    Terms {
      "CNil" .  |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "CTau" . p:Proc |- "tau" "." p : Proc;
    }
    Equations {
    }
    Rewrites {
      "Tau" . p:Proc |- "CTau"(p) ~> p;
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory CCSPrefixSingle()
}
"""

CCS_ROOT_NO_CONG = """Module CCSRootNoCong {
  Theory CCSRootNoCong() {
    Types {
      Proc;
    }
    Terms {
      "CNil" .  |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "CTau" . p:Proc |- "tau" "." p : Proc;
    }
    Equations {
    }
    Rewrites {
      "Tau" . p:Proc |- "CTau"(p) ~> p;
    }
  }
  theory CCSRootNoCong()
}
"""

CCS_BARE_UNKNOWN = """Module CCSBareUnknown {
  Theory CCSBareUnknown() {
    Types {
      Proc;
      Name;
    }
    Terms {
      "CNil" .  |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "CTau" . p:Proc |- "tau" "." p : Proc;
      "CTick" .  |- "tick" : Proc;
    }
    Equations {
    }
    Rewrites {
      "DropAny" . p:Proc |- {p, ...rest} ~> {...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory CCSBareUnknown()
}
"""

CCS_WITH_SUM_NO_NU = """Module CCSWithSum {
  Theory CCSWithSum() {
    Types {
      Proc;
      Name;
      Guard;
    }
    Terms {
      "CNil" .  |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![bare, flatten, unit "CNil"];
      "CSum" . gs:HashBag(Guard) |- "[" gs sep("+") "]" : Proc ![wrapped];
      "CAct" . a:Name, p:Proc |- a "." p : Guard;
      "CCoAct" . a:Name, p:Proc |- "~" a "." p : Guard;
      "CTau" . p:Proc |- "tau" "." p : Guard;
      "NZero" .  |- "a" : Name;
    }
    Equations {
    }
    Rewrites {
      "React" . a:Name, p:Proc, q:Proc |- {"CSum"({"CAct"(a, p), ...m}), "CSum"({"CCoAct"(a, q), ...n}), ...rest} ~> {p, q, ...rest};
      "Tau" . p:Proc |- "CSum"({"CTau"(p), ...m}) ~> p;
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory CCSWithSum()
}
"""

RHO_SWAP_MODULE = """Module RhoSwap {
  Theory RhoSwap() {
    Types {
      Proc;
      Name;
    }
    Terms {
      "PZero" .  |- "0" : Proc;
      "PDrop" . n:Name |- "*" "(" n ")" : Proc;
      "NQuote" . p:Proc |- "@" "(" p ")" : Name;
      "PPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "PZero"];
      "POutput" . n:Name, q:Proc |- n "!" "(" q ")" : Proc;
      "PInput" . n:Name, ^p:[Name -> Proc] |- n "?" "." "{" p "}" : Proc;
    }
    Equations {
      "QuoteDrop" . N:Name |- "NQuote"("PDrop"(N)) = N;
      "Swap" . N:Name, M:Name, P:Proc |- "POutput"(N, "POutput"(M, P)) = "POutput"(M, "POutput"(N, P));
    }
    Rewrites {
      "Comm" . n:Name, p:Proc, q:Proc |- {"PInput"(n, ^.p), "POutput"(n, q), ...rest} ~> {["NQuote"(q)/#0]p, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory RhoSwap()
}
"""

UNSUPPORTED_CONTEXT_MODULE = """Module BoxContext {
  Theory BoxContext() {
    Types {
      Proc;
      Name;
    }
    Terms {
      "CNil" .  |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "CTau" . p:Proc |- "tau" "." p : Proc;
      "Box" . p:Proc |- "box" "(" p ")" : Proc;
    }
    Equations {
    }
    Rewrites {
      "Tau" . p:Proc |- {"CTau"(p), ...rest} ~> {p, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
      BoxCong : if S ~> T then "Box"(S) ~> "Box"(T);
    }
  }
  theory BoxContext()
}
"""

CCS_IDLE_MODULE = """Module CCSIdle {
  Theory CCSIdle() {
    Types {
      Proc;
    }
    Terms {
      "CNil" .  |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "CTau" . p:Proc |- "tau" "." p : Proc;
    }
    Equations {
    }
    Rewrites {
      "Idle" . rest:HashBag(Proc) |- {"CNil", ...rest} ~> {"CNil", ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory CCSIdle()
}
"""

CCS_EMPTY_BAG_MODULE = """Module CCSEmptyBag {
  Theory CCSEmptyBag() {
    Types {
      Proc;
    }
    Terms {
      "CNil" .  |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "CTau" . p:Proc |- "tau" "." p : Proc;
    }
    Equations {
    }
    Rewrites {
      "EmptyBag" . rest:HashBag(Proc) |- {"CPar"({}), ...rest} ~> {"CPar"({}), ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory CCSEmptyBag()
}
"""

SHARED_UNDECIDED_MODULE = """Module SharedProc {
  Theory SharedProc() {
    Types {
      Proc;
      Name;
    }
    Terms {
      "CNil" .  |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "CAct" . a:Name, p:Proc |- a "." p : Proc;
      "CCoAct" . a:Name, p:Proc |- "~" a "." p : Proc;
      "NZero" .  |- "a" : Name;
    }
    Equations {
    }
    Rewrites {
      "SyncProc" . a:Name, p:Proc |- {"CAct"(a, p), "CCoAct"(a, p), ...rest} ~> {p, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory SharedProc()
}
"""

JUDGMENTS_ONLY_MODULE = """Module JudgmentsOnly {
  Theory JudgmentsOnly() {
    Types {
      Item;
    }
    Terms {
      "Seed" .  |- "seed" : Item;
      "Done" .  |- "done" : Item;
    }
    Judgments {
      ready(Item);
    }
    Inferences {
      ReadySeed .  |- ready("Seed"());
    }
  }
  theory JudgmentsOnly()
}
"""

GUARDED_REACTION_MODULE = """Module GuardedSpace {
  Theory GuardedSpace() {
    Types {
      Proc;
      Name;
    }
    Terms {
      "CNil" .  |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "CAct" . a:Name, p:Proc |- a "." p : Proc;
      "CCoAct" . a:Name, p:Proc |- "~" a "." p : Proc;
      "NZero" .  |- "a" : Name;
    }
    Judgments {
      allowed(Name);
    }
    Inferences {
      AllowZero .  |- allowed("NZero"());
    }
    Rewrites {
      "GuardedReact" . a:Name, p:Proc, q:Proc | allowed(a) |- {"CAct"(a, p), "CCoAct"(a, q), ...rest} ~> {p, q, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory GuardedSpace()
}
"""

AUX_COMM_EQ_MODULE = """Module AuxCommEq {
  Theory AuxCommEq() {
    Types {
      Proc;
      Name;
    }
    Terms {
      "CNil" .  |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "CAct" . a:Name, p:Proc |- a "." p : Proc;
      "CCoAct" . a:Name, p:Proc |- "~" a "." p : Proc;
      "NZero" .  |- "a" : Name;
      "NPair" . a:Name, b:Name |- "(" a "," b ")" : Name;
    }
    Equations {
      "CommPair" . a:Name, b:Name |- "NPair"(a, b) = "NPair"(b, a);
    }
    Rewrites {
      "React" . a:Name, p:Proc, q:Proc |- {"CAct"(a, p), "CCoAct"(a, q), ...rest} ~> {p, q, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory AuxCommEq()
}
"""

BARE_VAR_CLASH_MODULE = """Module BareVarClash {
  Theory BareVarClash() {
    Types {
      Proc;
      Name;
    }
    Terms {
      "CNil" .  |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "CAct" . a:Name, p:Proc |- a "." p : Proc;
      "NZero" .  |- "a" : Name;
      "NNext" . a:Name |- a "'" : Name;
    }
    Equations {
    }
    Rewrites {
      "Clash" . p:Proc, p_0:Name |- {p, "CAct"(p_0, "CNil"), ...rest} ~> {...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory BareVarClash()
}
"""

BARE_RULE_CLASH_MODULE = """Module BareRuleClash {
  Theory BareRuleClash() {
    Types {
      Proc;
    }
    Terms {
      "CNil" .  |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "CTau" . p:Proc |- "tau" "." p : Proc;
      "CTick" .  |- "tick" : Proc;
    }
    Equations {
    }
    Rewrites {
      "R" . p:Proc |- {p, ...rest} ~> {...rest};
      "R_0" . rest:HashBag(Proc) |- {"CTick", ...rest} ~> {...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory BareRuleClash()
}
"""

REST_IN_TAKE_MODULE = """Module RestInTake {
  Theory RestInTake() {
    Types {
      Proc;
    }
    Terms {
      "CNil" .  |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "CTau" . p:Proc |- "tau" "." p : Proc;
    }
    Equations {
    }
    Rewrites {
      "LeakRest" . p:Proc, rest:HashBag(Proc) |- {"CTau"(p), ...rest} ~> {"CPar"(rest), ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory RestInTake()
}
"""

REVERSE_RETRACTION_BARE_MODULE = """Module ReverseRetractionBare {
  Theory ReverseRetractionBare() {
    Types {
      Proc;
      Name;
    }
    Terms {
      "PZero" .  |- "0" : Proc;
      "PDrop" . n:Name |- "*" "(" n ")" : Proc;
      "NQuote" . p:Proc |- "@" "(" p ")" : Name;
      "PPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "PZero"];
    }
    Equations {
      "DropQuote" . P:Proc |- "PDrop"("NQuote"(P)) = P;
    }
    Rewrites {
      "DropAny" . p:Proc |- {p, ...rest} ~> {...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory ReverseRetractionBare()
}
"""

SAME_SORT_AUX_RETRACTION_MODULE = """Module SameSortAuxRetraction {
  Theory SameSortAuxRetraction() {
    Types {
      Proc;
      Name;
    }
    Terms {
      "CNil" .  |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "CAct" . a:Name, p:Proc |- a "." p : Proc;
      "CCoAct" . a:Name, p:Proc |- "~" a "." p : Proc;
      "NZero" .  |- "a" : Name;
      "Enc" . a:Name |- "enc" "(" a ")" : Name;
      "Dec" . a:Name |- "dec" "(" a ")" : Name;
    }
    Equations {
      "EncDec" . a:Name |- "Enc"("Dec"(a)) = a;
    }
    Rewrites {
      "React" . a:Name, p:Proc, q:Proc |- {"CAct"(a, p), "CCoAct"(a, q), ...rest} ~> {p, q, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory SameSortAuxRetraction()
}
"""

LHS_TWIN_DROP_MODULE = """Module LhsTwinDrop {
  Theory LhsTwinDrop() {
    Types {
      Proc;
      Name;
    }
    Terms {
      "PZero" .  |- "0" : Proc;
      "PDrop" . n:Name |- "*" "(" n ")" : Proc;
      "NQuote" . p:Proc |- "@" "(" p ")" : Name;
      "PPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "PZero"];
    }
    Equations {
      "QuoteDrop" . N:Name |- "NQuote"("PDrop"(N)) = N;
    }
    Rewrites {
      "TakeDrop" . n:Name |- {"PDrop"(n), ...rest} ~> {...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory LhsTwinDrop()
}
"""

TWO_TWINS_SAME_SORT_MODULE = """Module TwoTwinsSameSort {
  Theory TwoTwinsSameSort() {
    Types {
      Proc;
      Name;
    }
    Terms {
      "PZero" .  |- "0" : Proc;
      "PDrop" . n:Name |- "*" "(" n ")" : Proc;
      "NQuote" . p:Proc |- "@" "(" p ")" : Name;
      "PDrop2" . n:Name |- "**" "(" n ")" : Proc;
      "NQuote2" . p:Proc |- "@@" "(" p ")" : Name;
      "PPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "PZero"];
      "POutput" . n:Name, q:Proc |- n "!" "(" q ")" : Proc;
      "PInput" . n:Name, ^p:[Name -> Proc] |- n "?" "." "{" p "}" : Proc;
    }
    Equations {
      "QuoteDrop1" . N:Name |- "NQuote"("PDrop"(N)) = N;
      "QuoteDrop2" . N:Name |- "NQuote2"("PDrop2"(N)) = N;
    }
    Rewrites {
      "Comm" . n:Name, p:Proc, q:Proc |- {"PInput"(n, ^.p), "POutput"(n, q), ...rest} ~> {["NQuote"(q)/#0]p, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory TwoTwinsSameSort()
}
"""

CROSS_SCOPE_BINDER_MODULE = """Module CrossScopeBinder {
  Theory CrossScopeBinder() {
    Types {
      Proc;
      Name;
      Tag;
    }
    Terms {
      "PZero" .  |- "0" : Proc;
      "PDrop" . n:Name |- "*" "(" n ")" : Proc;
      "NQuote" . p:Proc |- "@" "(" p ")" : Name;
      "PPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "PZero"];
      "PInput" . n:Name, ^p:[Name -> Proc] |- n "?" "." "{" p "}" : Proc;
      "TZero" .  |- "t0" : Tag;
      "WrapTag" . ^body:[Tag -> Proc] |- "wrap" "(" body ")" : Proc;
    }
    Equations {
      "QuoteDrop" . N:Name |- "NQuote"("PDrop"(N)) = N;
    }
    Rewrites {
      "BadScope" . n:Name, p:Proc |- {"PInput"(n, ^.p), ...rest} ~> {"WrapTag"(^."WrapTag"(^.p)), ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory CrossScopeBinder()
}
"""

HOMOG_PLUS_FLAT_MODULE = """Module HomogPlusFlat {
  Theory HomogPlusFlat() {
    Types {
      Proc;
      Tag;
      TagSet;
    }
    Terms {
      "CNil" .  |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![bare, flatten, unit "CNil"];
      "CTau" . p:Proc |- "tau" "." p : Proc;
      "TZero" .  |- "t" : Tag;
      "TagBag" . ts:HashBag(Tag) |- "[" ts sep(",") "]" : TagSet ![wrapped];
    }
    Equations {
    }
    Rewrites {
      "Tau" . p:Proc |- {"CTau"(p), ...rest} ~> {p, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory HomogPlusFlat()
}
"""

QUOTE_PAR_MAKE_MODULE = """Module QuoteParMake {
  Theory QuoteParMake() {
    Types {
      Proc;
      Name;
    }
    Terms {
      "CNil" .  |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "CTau" . p:Proc |- "tau" "." p : Proc;
      "CSend" . n:Name |- n "!" : Proc;
      "NQuote" . p:Proc |- "@" "(" p ")" : Name;
    }
    Equations {
    }
    Rewrites {
      "Wrap" . p:Proc |- {"CTau"(p), ...rest} ~> {"CSend"("NQuote"({p, "CNil"})), ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory QuoteParMake()
}
"""

NON_SPACE_BAG_IN_MAKE_MODULE = """Module NonSpaceBagInMake {
  Theory NonSpaceBagInMake() {
    Types {
      Proc;
    }
    Terms {
      "CNil" .  |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "CTau" . p:Proc |- "tau" "." p : Proc;
      "BoxBag" . xs:HashBag(Proc) |- "box" "{" xs sep(",") "}" : Proc;
    }
    Equations {
    }
    Rewrites {
      "MakeBox" . p:Proc |- {"CTau"(p), ...rest} ~> {"BoxBag"({p, "CNil"}), ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory NonSpaceBagInMake()
}
"""

# Audit counterexamples S1, S2, S3b, S3c, S4, S7b, S8, S10 aligned with Theorem B
S1_PLAIN_BAG_ALONGSIDE_MODULE = """Module S1PlainBag {
  Theory S1PlainBag() {
    Types { Proc; }
    Terms {
      "CNil" . |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "AltBag" . ps:HashBag(Proc) |- "<" ps sep(",") ">" : Proc;
      "CTau" . p:Proc |- "tau" "." p : Proc;
    }
    Equations {}
    Rewrites {
      "Tau" . p:Proc |- {"CTau"(p), ...rest} ~> {p, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory S1PlainBag()
}
"""

S2_HASHSET_ON_SPACE_MODULE = """Module S2HashSetSpace {
  Theory S2HashSetSpace() {
    Types { Proc; }
    Terms {
      "CNil" . |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "SetPar" . ps:HashSet(Proc) |- "set" "(" ps sep(",") ")" : Proc;
      "CTau" . p:Proc |- "tau" "." p : Proc;
    }
    Equations {}
    Rewrites {
      "Tau" . p:Proc |- {"CTau"(p), ...rest} ~> {p, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory S2HashSetSpace()
}
"""

S3B_WRAPPED_BAG_MODULE = """Module S3bWrappedBag {
  Theory S3bWrappedBag() {
    Types { Proc; }
    Terms {
      "CNil" . |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "par" "{" ps sep("|") "}" : Proc ![wrapped];
      "CTau" . p:Proc |- "tau" "." p : Proc;
    }
    Equations {}
    Rewrites {
      "Tau" . p:Proc, rest:HashBag(Proc) |- "CPar"({"CTau"(p), ...rest}) ~> "CPar"({p, ...rest});
    }
  }
  theory S3bWrappedBag()
}
"""

S3C_FLATTEN_NO_UNIT_MODULE = """Module S3cFlattenNoUnit {
  Theory S3cFlattenNoUnit() {
    Types { Proc; }
    Terms {
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten];
      "CTau" . p:Proc |- "tau" "." p : Proc;
    }
    Equations {}
    Rewrites {
      "Tau" . p:Proc |- {"CTau"(p), ...rest} ~> {p, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory S3cFlattenNoUnit()
}
"""

S4_OTHER_SORT_HASHSET_MODULE = """Module S4OtherHashSet {
  Theory S4OtherHashSet() {
    Types { Proc; Tag; Tags; }
    Terms {
      "CNil" . |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "CTau" . p:Proc |- "tau" "." p : Proc;
      "T0" . |- "t0" : Tag;
      "TagSet" . ts:HashSet(Tag) |- "tags" "(" ts sep(",") ")" : Tags;
    }
    Equations {}
    Rewrites {
      "Tau" . p:Proc |- {"CTau"(p), ...rest} ~> {p, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory S4OtherHashSet()
}
"""

S7B_SUBST_EQUATION_MODULE = """Module S7bSubstEq {
  Theory S7bSubstEq() {
    Types { Proc; Name; }
    Terms {
      "CNil" . |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "CTau" . p:Proc |- "tau" "." p : Proc;
      "N0" . |- "n0" : Name;
    }
    Equations {
      "SubstEq" . n:Name, x:Name |- "N0" = [n/#0]x;
    }
    Rewrites {
      "Tau" . p:Proc |- {"CTau"(p), ...rest} ~> {p, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory S7bSubstEq()
}
"""

S8_TWO_PARAM_TAGGED_BAG_MODULE = """Module S8TaggedBag {
  Theory S8TaggedBag() {
    Types { Proc; Tag; }
    Terms {
      "CNil" . |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
      "CTau" . p:Proc |- "tau" "." p : Proc;
      "T0" . |- "t0" : Tag;
      "TaggedBag" . t:Tag, ps:HashBag(Proc) |- "tag" "(" t "," ps sep("|") ")" : Proc;
    }
    Equations {}
    Rewrites {
      "Tau" . p:Proc |- {"CTau"(p), ...rest} ~> {p, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory S8TaggedBag()
}
"""

S10_ZERO_HEAD_BARE_UNKNOWN_MODULE = """Module S10BareUnknown {
  Theory S10BareUnknown() {
    Types { Proc; }
    Terms {
      "CNil" . |- "0" : Proc;
      "CPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "CNil"];
    }
    Equations {}
    Rewrites {
      "DropAny" . p:Proc |- {p, ...rest} ~> {...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory S10BareUnknown()
}
"""

S11_EXTRA_EMPTY_VAR_EQ_MODULE = """Module S11ExtraEmptyVarEq {
  Theory S11ExtraEmptyVarEq() {
    Types { Proc; Name; Empty; }
    Terms {
      "PZero" . |- "0" : Proc;
      "PPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "PZero"];
      "POutput" . n:Name, q:Proc |- n "!" "(" q ")" : Proc;
      "PInput" . n:Name, ^p:[Name -> Proc] |- n "?" "." "{" p "}" : Proc;
      "NQuote" . p:Proc |- "@" "(" p ")" : Name;
      "PDrop" . n:Name |- "*" "(" n ")" : Proc;
    }
    Equations {
      "QD" . n:Name, e:Empty |- "NQuote"("PDrop"(n)) = n;
    }
    Rewrites {
      "Comm" . n:Name, p:Proc, q:Proc |- {"PInput"(n, ^.p), "POutput"(n, q), ...rest} ~> {["NQuote"(q)/#0]p, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory S11ExtraEmptyVarEq()
}
"""

S27_TWIN_REV_SIDE_EMPTY_VAR_MODULE = """Module S27TwinRevSideEmptyVar {
  Theory S27TwinRevSideEmptyVar() {
    Types { Proc; Name; Empty; }
    Terms {
      "PZero" . |- "0" : Proc;
      "PPar" . ps:HashBag(Proc) |- "{" ps sep("|") "}" : Proc ![flatten, unit "PZero"];
      "POutput" . n:Name, q:Proc |- n "!" "(" q ")" : Proc;
      "PInput" . n:Name, ^p:[Name -> Proc] |- n "?" "." "{" p "}" : Proc;
      "NQuote" . p:Proc |- "@" "(" p ")" : Name;
      "PDrop" . n:Name |- "*" "(" n ")" : Proc;
    }
    Equations {
      "QD" . n:Name, e:Empty |- n = "NQuote"("PDrop"(n));
    }
    Rewrites {
      "Comm" . n:Name, p:Proc, q:Proc |- {"PInput"(n, ^.p), "POutput"(n, q), ...rest} ~> {["NQuote"(q)/#0]p, ...rest};
      ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest};
    }
  }
  theory S27TwinRevSideEmptyVar()
}
"""


def run_seq(cmd, cwd=ROOT):
    """Run one subprocess sequentially and require exit code 0."""
    res = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if res.returncode != 0:
        raise AssertionError(
            f"Command failed (rc={res.returncode}): {cmd}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )
    return res.stdout


def metta_list(items):
    expr = "LNil"
    for item in reversed(items):
        expr = f"(LCons {json.dumps(item)} {expr})"
    return expr


def compile_module(binary, lang, mode, module_path, out_path, terms=()):
    """Invoke space-program compiler in PeTTa or HE, returning structured status."""
    status_file = out_path.with_suffix(".status")
    if status_file.exists():
        status_file.unlink()
    if out_path.exists():
        out_path.unlink()
    if terms:
        call = (
            f"(space-program:compile-with-terms {mode} {json.dumps(str(module_path))} "
            f'"" {metta_list(terms)})'
        )
    else:
        call = f'(space-program:compile-theory {mode} {json.dumps(str(module_path))} "")'
    script = f"""!(import! &self "lib/tcalc_gslt_space_program.metta")
!(case {call}
   (((SpaceCompiled $shape $rules $text)
     (let $_w (fs:write {json.dumps(str(out_path))} $text)
       (fs:write {json.dumps(str(status_file))} "OK")))
    ((SpaceShapeMismatch $code $detail $msg)
     (fs:write {json.dumps(str(status_file))} (repr (SpaceShapeMismatch $code $detail $msg))))))
"""
    run_seq([str(binary), "--lang", lang, "-e", script])
    assert status_file.exists(), f"Space-program compiler returned empty for {module_path} ({lang})"
    return status_file.read_text(encoding="utf-8")


def check_binding_fields(binary):
    # Neither X nor Y has a closed constructor. The first field of Pair
    # binds X, but its sibling still needs a closed X.
    code = '''!(import! &self "lib/tcalc_gslt_space_program.metta")
!(let $terms (gslt:tuple-list (
    (grule "Id" "I" (LCons (pabs none "f" (tarrow (tbase "X") (tbase "X"))) LNil) none bare)
    (grule "First" "P" (LCons (psimple "f" (tarrow (tbase "X") (tarrow (tbase "Y") (tbase "X")))) LNil) none bare)
    (grule "Const" "K" (LCons (psimple "f" (tarrow (tbase "X") (tbase "P"))) LNil) none bare)
    (grule "Pair" "Bad" (LCons (psimple "f" (tarrow (tbase "X") (tbase "X")))
                           (LCons (psimple "x" (tbase "X")) LNil)) none bare)
    (grule "Wrong" "N" (LCons (psimple "f" (tarrow (tbase "X") (tbase "Y"))) LNil) none bare)))
   (let $ss (space-program:inhabited-sorts $terms)
     (if (and (== (gslt:length $ss) 3)
              (gslt:all-member (gslt:tuple-list ("I" "P" "K")) $ss))
         FieldsOK (Unexpected $ss))))'''
    for lang in ("petta", "he"):
        out = run_seq([str(binary), "--lang", lang, "-e", code])
        assert out.splitlines()[-1].strip("[]") == "FieldsOK", (lang, out)
    print("[PASS] Function fields admit projections and constants, with independent scopes")


def run_tcalc(binary, tcalc_path, profile=None):
    cmd = [str(binary), "--lang", "tcalc"]
    if profile:
        cmd.extend(["--profile", profile])
    cmd.append(str(tcalc_path))
    return run_seq(cmd)


def parse_outcomes(stdout):
    return sorted(line.strip() for line in stdout.splitlines() if line.strip().startswith("(outcome"))


def parse_states(stdout):
    return [line.strip() for line in stdout.splitlines() if line.strip().startswith("(state")]


def check_generic_purity():
    """Verify lib/gslt/compilation/space_program.metta names zero languages or constructors."""
    text = SPACE_PROGRAM_IMPL.read_text(encoding="utf-8")
    forbidden = (
        "Rho", "PPar", "PZero", "PInput", "POutput", "NQuote", "PDrop",
        "CPar", "CNil", "CSum", "CAct", "CCoAct", "CTau",
        "Petri", "MarkingBag", "ConsumeAB", "RecycleC",
        "IterPoll", "RoomBag", "PollSelect", "PollContinue", "PollExplore",
    )
    hits = [word for word in forbidden if word in text]
    assert not hits, f"space_program.metta must stay 100% language-agnostic; found {hits}"
    print("[PASS] language-agnostic purity audit (0 forbidden tokens in space_program.metta)")


def guarded_programs(binary, work, module, terms):
    """Compare the two readers on the ordinary judgment and space translations."""
    outputs = []
    for lang in ("petta", "he"):
        stem = f"{module.stem}-{lang}"
        ordinary = work / f"{stem}-judgments.tcalc"
        if ordinary.exists():
            ordinary.unlink()
        script = f'''!(import! &self "lib/tcalc_gslt_transform.metta")
!(case (gslt:compile-transform {json.dumps(str(module))} "" LNil)
   (((Compiled $rules $frames $text) (fs:write {json.dumps(str(ordinary))} $text))
    ($other $other)))'''
        log = run_seq([str(binary), "--lang", lang, "-e", script])
        assert ordinary.exists(), (module, lang, log)
        space = work / f"{stem}-space.tcalc"
        status = compile_module(binary, lang, "reflective", module, space, terms=terms)
        assert status == "OK", (module, lang, status)
        outputs.append((ordinary.read_text(encoding="utf-8"), space.read_text(encoding="utf-8")))
    assert outputs[0] == outputs[1], f"The two readers disagree for {module}"
    judgments, text = outputs[0]
    rules, *bags = text.rstrip().rsplit("\n", len(terms))
    assert len(bags) == len(terms) and all(bag.startswith("(") for bag in bags), text
    return judgments, rules, bags


def judgment_step(binary, work, text, sort, before, after, *, allowed):
    """Compare the public compiler's one-step relation to the stated edge.

    The guarded examples consume their sole trigger. Exhausting the graph
    visits the source alone or the source and its sole successor.
    """
    carrier = {"World": "Bag", "Room": "RoomBag", "Store": "Events"}[sort]
    assert f"(normal-carrier {carrier} bag " in text, (sort, text[:200])

    def notation(term):
        # These fixtures use capitals for ordinary heads. Reserved labels,
        # including the literal constructor "x0", stay quoted.
        return re.sub(r'"([A-Z][A-Za-z]*)"', r'\1', term)

    def members(fields):
        return Counter(alpha(item) for item in fields)

    [source], [target] = trees(notation(before)), trees(notation(after))
    assert source[0] == target[0] == carrier, (source, target)
    program = work / "guarded-claim.tcalc"
    program.write_text(f"{text}\n{notation(before)}\n", encoding="utf-8")
    _, outcome, summary = trees(run_tcalc(binary, program))
    assert outcome[0] == "outcome" and summary[0] == "explored", (before, outcome, summary)
    assert ["finished", "true"] in summary and ["cycle", "false"] in summary, summary
    assert ["states", "1"] in summary or ["states", "2"] in summary, summary
    step = ["states", "2"] in summary and members(outcome[1:]) == members(target[1:])
    assert step == allowed, (sort, before, after, allowed, outcome)


def guarded_runs(binary, work, rules, bags, outcomes):
    """The CLI must find exactly one result, also returned by both MeTTa callers."""
    script = ['!(import! &self tcalc)']
    assert len(bags) == len(outcomes)
    for i, (bag, expected) in enumerate(zip(bags, outcomes)):
        text = f"{rules}\n{bag}\n"
        program = work / f"guarded-{i}.tcalc"
        program.write_text(text, encoding="utf-8")
        log = run_tcalc(binary, program)
        assert "(finished true)" in log and parse_outcomes(log) == [expected], (text, log)
        script.append(f'!(let $r (tcalc:outcomes {json.dumps(text)} "") '
                      '(println! (observed (size-atom $r) (index-atom $r 1))))')
    for lang in ("petta", "he"):
        log = run_seq([str(binary), "--lang", lang, "-e", "\n".join(script)])
        # Exactly three records, the interpretation, one outcome and the exploration summary.
        actual = [line for line in log.splitlines() if line.startswith("(observed ")]
        assert actual == [f"(observed 3 {o})" for o in outcomes], (lang, log)


def check_iter_poll(binary, work):
    """Four decisions, with a quiet room, notices, tasks, or both."""
    terms, observations, claims = [], [], []

    def room(rows):
        return '("RoomBag" ' + " ".join(rows) + ")"

    for fresh, phase, fallback in (
        ("Yes", "Focus", ("Select", "Auto", "Advance")),
        ("Yes", "Auto", ("Select", "Auto", "Advance")),
        ("No", "Focus", ("Continue", "Focus", "Advance")),
        ("No", "Auto", ("Explore", "Auto", "Advance")),
    ):
        for signals in ((), ("Notice",), ("Task",), ("Notice", "Task"),
                        ("Notice", "Task", "Notice", "Task")):
            parts = ['"Poll"', f'"Fresh"("{fresh}")', f'"Phase"("{phase}")']
            terms.append("{" + ", ".join(parts + [f'"{s}"' for s in signals]) + "}")
            before = room(['("Poll")', f'("Fresh" ("{fresh}"))', f'("Phase" ("{phase}"))']
                          + [f'("{s}")' for s in signals])
            # Keep all notices and consume one task only in the human branch.
            for human, decision in ((True, ("Direct", "Focus", "Reset")), (False, fallback)):
                has_task = "Task" in signals
                rest = list(signals)
                if human and has_task:
                    rest.remove("Task")
                args = " ".join(f'("{v}")' for v in decision)
                after = room([f'("Prepare" {args})'] + [f'("{s}")' for s in rest])
                claims.append((before, after, human == has_task))
                if human == has_task:
                    prepare = "(Prepare " + " ".join(f"({v})" for v in decision) + ")"
                    rows = [f"({s})" for s in rest] + [prepare]
                    observations.append("(outcome " + " ".join(sorted(rows)) + ")")
    judgments, rules, bags = guarded_programs(binary, work, ITER_POLL_MODULE, terms)
    assert rules.count("(transform ") == 4 and rules.count("(absent (Task))") == 3, rules
    assert "(normal-carrier RoomBag bag flatten open)" in rules, rules
    for before, after, allowed in claims:
        judgment_step(binary, work, judgments, "Room", before, after, allowed=allowed)
    guarded_runs(binary, work, rules, bags, observations)
    print(f"[PASS] Iter Poll, {len(terms)} bags and {len(claims)} independent step claims")


def check_guard_labels(binary, work):
    module = work / "LiteralHeads.module"
    module.write_text(GUARDED_ROWS.replace(
        '      C .', '''      "@" . e:Item |- "q" e : Item;
      "*" . e:Item |- "d" e : Item;
      "await" . e:Item |- "wait" e : Item;
      C .''').replace('...rest}), "B")', '...rest}), "@"("*"("B")))'), encoding="utf-8")
    terms = ['{"A", "B"}', '{"A", "@"("*"("B"))}', '{"A", "await"("B")}']
    judgments, rules, bags = guarded_programs(binary, work, module, terms)
    nested = '("@" ("*" ("B")))'
    assert '(absent ("@" ("*" (B))))' in rules, rules
    for row, allowed in [('("B")', True), (nested, False), ('("await" ("B"))', True)]:
        judgment_step(binary, work, judgments, "World", f'("Bag" ("A") {row})',
                      f'("Bag" ("C") {row})', allowed=allowed)
    guarded_runs(binary, work, rules, bags, [
        '(outcome (B) (C))', '(outcome ("@" ("*" (B))) (A))',
        '(outcome ("await" (B)) (C))',
    ])
    # A constructor with the name chosen for a generated binder is
    # distinct from an occurrence of that binder.
    module = work / "Shadow.module"
    module.write_text(SCOPED_GUARD.replace("Named .", "x0 ."), encoding="utf-8")
    terms = ['{"Listen"(^x."Tag"(x)), "Block"(^u."Tag"("x0"))}',
             '{"Listen"(^x."Tag"("x0")), "Block"(^u."Tag"("x0"))}']
    judgments, rules, bags = guarded_programs(binary, work, module, terms)
    block = '("Block" (y. ("Tag" ("x0"))))'
    for arg, allowed in [('x', True), ('("x0")', False)]:
        before = f'("Events" ("Listen" (x. ("Tag" {arg}))) {block})'
        judgment_step(binary, work, judgments, "Store", before, f'("Events" ("Fired") {block})',
                      allowed=allowed)
    guarded_runs(binary, work, rules, bags, [
        '(outcome (Block (x0. (Tag ("x0")))) (Fired))',
        '(outcome (Block (x0. (Tag ("x0")))) (Listen (x0. (Tag ("x0")))))',
    ])
    print("[PASS] source constructor labels remain data in negative membership tests")


def check_scoped_guard(binary, work):
    module = work / "ScopeChoice.module"
    module.write_text(SCOPED_GUARD, encoding="utf-8")
    terms = ['{"Listen"(^x."Tag"(x)), "Block"(^u."Tag"(u))}',
             '{"Listen"(^x."Tag"(x)), "Block"(^u."Tag"("Named"))}']
    judgments, rules, bags = guarded_programs(binary, work, module, terms)
    assert "(absent (Block (x0. (@apply $p x0))))" in rules, rules
    for body, allowed in (("y", False), ('("Named")', True)):
        block = f'("Block" (y. ("Tag" {body})))'
        before = f'("Events" ("Listen" (x. ("Tag" x))) {block})'
        judgment_step(binary, work, judgments, "Store", before, f'("Events" ("Fired") {block})',
                      allowed=allowed)
    guarded_runs(binary, work, rules, bags, [
        "(outcome (Block (x0. (Tag x0))) (Listen (x0. (Tag x0))))",
        "(outcome (Block (x0. (Tag (Named)))) (Fired))",
    ])
    print("[PASS] a captured body blocks a renamed copy but distinguishes a constant")


def scoped_reaction(take, guard, make='"Fired"', parameters="", *, twin=False, copied=None):
    source = SCOPED_GUARD.replace('"Listen"(^.p)', take).replace('"Block"(^.p)', guard)
    source = source.replace('~> {"Fired",', '~> {' + make + ',').replace('Run(more:', f'Run({parameters}more:')
    if copied is not None:
        source = source.replace(take, copied, 1)
    if twin:
        source = source.replace('      Named .', '''      Q . p:Event |- "q" p : Channel;
      D . n:Channel |- "d" n : Event;
      Named .''').replace('    Judgments {', '''    Equations { Twin . n:Channel |- "Q"("D"(n)) = n; }
    Judgments {''')
    return source


def check_guard_dependencies(binary, work):
    take = '"Listen"(^x."Listen"(^z.p))'
    test = '"Block"(^z."Block"(^x.p))'
    result = f'"Hold"({test})'
    # The copied input renames both binders. The body returns its outer
    # argument, which moves to the inner position in the guard and result.
    module = work / "Permuted.module"
    renamed = '"Listen"(^u."Listen"(^v.p))'
    module.write_text(scoped_reaction(take, test, result, copied=renamed), encoding="utf-8")
    listener = '"Listen"(^a."Listen"(^b."Tag"(a)))'
    terms = ['{' + listener + ', "Block"(^u."Block"(^v."Tag"(u)))}',
             '{' + listener + ', "Block"(^u."Block"(^u."Tag"(u)))}']
    judgments, rules, bags = guarded_programs(binary, work, module, terms)
    assert rules.count("(@apply $p x1 x0)") == 2, rules
    heard = '("Listen" (a. ("Listen" (b. ("Tag" a)))))'
    made = '("Hold" ("Block" (z. ("Block" (x. ("Tag" x))))))'
    for arg, allowed in (("u", True), ("v", False)):
        blocker = f'("Block" (u. ("Block" (v. ("Tag" {arg})))))'
        judgment_step(binary, work, judgments, "Store", f'("Events" {heard} {blocker})',
                      f'("Events" {made} {blocker})', allowed=allowed)
    guarded_runs(binary, work, rules, bags, [
        "(outcome (Block (x0. (Block (x1. (Tag x0))))) (Hold (Block (x0. (Block (x1. (Tag x1)))))))",
        "(outcome (Block (x0. (Block (x1. (Tag x1))))) (Listen (x0. (Listen (x1. (Tag x0))))))",
    ])

    # Only x is supplied at the shallower use. A body referring to a
    # shadowing inner binder cannot be recovered from this take.
    module = work / "Shallower.module"
    module.write_text(scoped_reaction(take, '"Block"(^x.p)'), encoding="utf-8")
    terms = ['{' + p + ', "Block"(^z."Tag"("Named"))}' for p in (listener, listener.replace("^b.", "^a."))]
    judgments, rules, bags = guarded_programs(binary, work, module, terms)
    assert "(Listen (x1. (@apply $p x0)))" in rules, rules
    fixed = '("Block" (z. ("Tag" ("Named"))))'
    for row, allowed in ((heard, True), (heard.replace('("Tag" a)', '("Tag" b)'), False)):
        judgment_step(binary, work, judgments, "Store", f'("Events" {row} {fixed})',
                      f'("Events" ("Fired") {fixed})', allowed=allowed)
    guarded_runs(binary, work, rules, bags, [
        "(outcome (Block (x0. (Tag (Named)))) (Fired))",
        "(outcome (Block (x0. (Tag (Named)))) (Listen (x0. (Listen (x1. (Tag x1))))))",
    ])

    # Fired has no channel subterm. The guard remains invariant under
    # Q(D(n)) = n, and each name and its companion move together.
    module = work / "Paired.module"
    module.write_text(scoped_reaction(take, '"Fired"', result, twin=True), encoding="utf-8")
    terms = ['{' + listener + ', "Hold"("Fired")}', '{"Listen"(^a."Listen"(^b."Fired")), "Fired"}']
    judgments, rules, bags = guarded_programs(binary, work, module, terms)
    assert "(@apply $p x2 x3 x0 x1)" in rules, rules
    heard = '("Listen" (a. (aa. ("Listen" (b. (bb. ("Tag" a)))))))'
    made = '("Hold" ("Block" (z. (zz. ("Block" (x. (xx. ("Tag" x))))))))'
    judgment_step(binary, work, judgments, "Store", f'("Events" {heard} ("Hold" ("Fired")))',
                  f'("Events" {made} ("Hold" ("Fired")))', allowed=True)
    constant = heard.replace('("Tag" a)', '("Fired")')
    result = made.replace('("Tag" x)', '("Fired")')
    judgment_step(binary, work, judgments, "Store", f'("Events" {constant} ("Fired"))',
                  f'("Events" {result} ("Fired"))', allowed=False)
    guarded_runs(binary, work, rules, bags, [
        "(outcome (Hold (Block (x0. (x1. (Block (x2. (x3. (Tag x2)))))))) (Hold (Fired)))",
        "(outcome (Fired) (Listen (x0. (x1. (Listen (x2. (x3. (Fired))))))))",
    ])
    print("[PASS] alpha-renaming, named dependencies, shadowing and an independent retraction in whole-bag tests")


def check_guard_boundary(binary, work):
    test = 'not holds("Bag"({"A", ...rest}), "B")'
    member = 'Member(x:Item, tail:HashBag(Item)): holds("Bag"({x, ...tail}), x);'
    module = work / "Survey.module"
    module.write_text(GUARDED_ROWS.replace(test, test + ", " + test.replace('"B"', '"C"')),
                      encoding="utf-8")
    _, rules, bags = guarded_programs(binary, work, module, ['{"A"}', '{"A", "B"}', '{"A", "C"}'])
    assert "(absent (B)) (absent (C))" in rules, rules
    guarded_runs(binary, work, rules, bags, ["(outcome (C))", "(outcome (A) (B))", "(outcome (A) (C))"])
    # The source guard names the same bag in a different order. A is taken,
    # so a mistaken check of only the remaining rows would let this fire.
    reordered = GUARDED_ROWS.replace(test, 'not holds("Bag"({"A", "A", "B", ...rest}), "A")')
    reordered = reordered.replace('then {"A", ...rest}', 'then {"A", "B", "A", ...rest}')
    module = work / "TakenGuard.module"
    module.write_text(reordered, encoding="utf-8")
    judgments, rules, bags = guarded_programs(binary, work, module, ['{"A", "B", "A"}'])
    judgment_step(binary, work, judgments, "World", '("Bag" ("A") ("B") ("A"))',
                  '("Bag" ("C"))', allowed=False)
    guarded_runs(binary, work, rules, bags, ["(outcome (A) (A) (B))"])

    variants = [
        ("Subbag", GUARDED_ROWS.replace(test, 'not holds("Bag"({"A"}), "B")'), "partialGuard"),
        ("Tail", GUARDED_ROWS.replace(test, 'not holds("Bag"({...rest}), "B")'), "partialGuard"),
        ("Multiplicity", reordered.replace('"A", "A", "B"', '"A", "B", "B"'), "partialGuard"),
        ("Positive", GUARDED_ROWS.replace(test, test[4:]), "notMembership"),
        ("Missing", GUARDED_ROWS.replace(member, ""), "notMembership"),
        ("Extra", GUARDED_ROWS.replace(member, member + ' Always: holds("Bag"({"A"}), "B");'),
         "notMembership"),
        ("NotMember", GUARDED_ROWS.replace('tail}), x);', 'tail}), "C");'), "notMembership"),
        ("Partial", GUARDED_ROWS.replace(': holds(', ': if [Item] x /= "A" then holds('), "notMembership"),
        ("NoTail", GUARDED_ROWS.replace("{x, ...tail}", "{x}"), "notMembership"),
        ("Recursive", GUARDED_ROWS.replace(': World;', ': Item ![flatten, unit "C"];')
         .replace("holds(World, Item)", "holds(Item, Item)"), "notReaction"),
        ("Unbound", SCOPED_GUARD.replace('"Block"(^.p)', '"Tag"(z)'), "unboundGuard"),
        ("Escape", SCOPED_GUARD.replace('"Block"(^.p)', '"Hold"(p)'), "readError"),
        ("Repeated", scoped_reaction('"Listen"(^x."Listen"(^x.p))', '"Fired"'), "notReaction"),
        ("MissingName", scoped_reaction('"Listen"(^x."Listen"(^y.p))', '"Block"(^y."Block"(^y.p))'),
         "notReaction"),
        ("PermutedInput", scoped_reaction('"Listen"(^x."Listen"(^z.p))', '"Fired"',
                                          copied='"Listen"(^z."Listen"(^x.p))'), "partialGuard"),
        ("NarrowedInput", scoped_reaction('"Listen"(^x."Listen"(^z.p))', '"Block"(^v.p)',
                                          copied='"Listen"(^u."Listen"(^v.p))'), "partialGuard"),
        ("Retraction", scoped_reaction('"Tag"(n)', '"D"(n)', parameters="n:Channel, ", twin=True),
         "unstableGuard"),
        ("Reachable", scoped_reaction('"Hold"(e)', '"Hold"("Hold"(e))', parameters="e:Event, ", twin=True),
         "unstableGuard"),
        ("Bound", scoped_reaction('"Fired"', '"Block"(^x."Tag"(x))', twin=True), "unstableGuard"),
        ("Constant", scoped_reaction('"Fired"', '"Tag"("Named")', twin=True), "unstableGuard"),
    ]
    script = ['!(import! &self "lib/tcalc_gslt_space_program.metta")']
    # The five-field language projection omits inference clauses. A familiar
    # judgment spelling alone must not authorize this optimization.
    script.append(f'''!(let (gslt:language $lang) (gslt:read-module-theory {json.dumps(str(module))} "")
        (case (space-program:compile-language reflective $lang)
          (((SpaceShapeMismatch $code $detail $reason) (println! (outside "NoEvidence" $code)))
           ($other (println! (unexpected "NoEvidence" $other))))))''')
    expected = ['(outside "NoEvidence" notMembership)']
    for name, body, code in variants:
        path = work / f"guard-{name}.module"
        path.write_text(body, encoding="utf-8")
        script.append(f'''!(case (space-program:compile-theory reflective {json.dumps(str(path))} "")
           (((SpaceShapeMismatch $code $detail $reason) (println! (outside "{name}" $code)))
            ($other (println! (unexpected "{name}" $other)))))''')
        expected.append(f'(outside "{name}" {code})')
    for lang in ("petta", "he"):
        log = run_seq([str(binary), "--lang", lang, "-e", "\n".join(script)])
        assert [line for line in log.splitlines() if line.startswith("(outside ")] == expected, (lang, log)
    print(f"[PASS] separate guards, pre-take observation and {len(expected)} shape mismatches")


def check_rho(binary, work):
    rho_out = work / "rho_reflective.tcalc"
    status = compile_module(binary, "petta", "reflective", RHO_MODULE, rho_out)
    assert status == "OK", status
    got = rho_out.read_text(encoding="utf-8")
    assert got == EXPECTED_RHO_REFLECTIVE, f"Unexpected Rho reflective:\n{got}\nExpected:\n{EXPECTED_RHO_REFLECTIVE}"

    # Verify HE writes the exact same program as PeTTa.
    rho_he = work / "rho_he.tcalc"
    status_he = compile_module(binary, "he", "reflective", RHO_MODULE, rho_he)
    assert status_he == "OK", status_he
    assert rho_he.read_text(encoding="utf-8") == got, "HE and PeTTa diverged on Rho.module"

    # Verify ordinary mode matches Lean's empty-profile output.
    rho_ord = work / "rho_ordinary.tcalc"
    status_ord = compile_module(binary, "petta", "ordinary", RHO_MODULE, rho_ord)
    assert status_ord == "OK", status_ord
    assert rho_ord.read_text(encoding="utf-8") == EXPECTED_RHO_ORDINARY, rho_ord.read_text(encoding="utf-8")
    print("[PASS] Rho.module emits exact normalizers + Comm rule (reflective + ordinary, PeTTa == HE)")

    # 1a: Reflective drop under input: *(x) inside for(x <- @0){ *(x) } | @0!(@0!(0))
    t1 = work / "rho_comm_drop.tcalc"
    st = compile_module(
        binary, "petta", "reflective", RHO_MODULE, t1,
        terms=[
            '{"PInput"("NQuote"("PZero"), ^x."PDrop"(x)), '
            '"POutput"("NQuote"("PZero"), "POutput"("NQuote"("PZero"), "PZero"))}'
        ],
    )
    assert st == "OK", st
    out_run = run_tcalc(binary, t1, profile="observe=run")
    states = parse_states(out_run)
    assert states[-1] == "(state (POutput (NQuote (PZero)) (PZero)))", out_run
    out_all = run_tcalc(binary, t1)
    assert parse_outcomes(out_all) == ["(outcome (POutput (NQuote (PZero)) (PZero)))"], out_all

    # 1b: QuoteDrop @(*(n)) = n cancellation on channel matching!
    t2 = work / "rho_quotedrop_cancel.tcalc"
    st = compile_module(
        binary, "petta", "reflective", RHO_MODULE, t2,
        terms=[
            '{"PInput"("NQuote"("PDrop"("NQuote"("PZero"))), ^x."PDrop"(x)), '
            '"POutput"("NQuote"("PZero"), "POutput"("NQuote"("PZero"), "PZero"))}'
        ],
    )
    assert st == "OK", st
    assert "(PDrop (NQuote (PZero)))" not in t2.read_text(encoding="utf-8")
    out_run = run_tcalc(binary, t2, profile="observe=run")
    assert parse_states(out_run)[-1] == "(state (POutput (NQuote (PZero)) (PZero)))", out_run
    out_all = run_tcalc(binary, t2)
    assert parse_outcomes(out_all) == ["(outcome (POutput (NQuote (PZero)) (PZero)))"], out_all

    # 1c: Nested PPar + 0 clearing + 2-hop reflective chain!
    t3 = work / "rho_nested_chain.tcalc"
    st = compile_module(
        binary, "petta", "reflective", RHO_MODULE, t3,
        terms=[
            '{"PZero", {"PInput"("NQuote"("PZero"), ^x."PDrop"(x)), '
            '"POutput"("NQuote"("PZero"), '
            '{"POutput"("NQuote"("POutput"("NQuote"("PZero"), "PZero")), "POutput"("NQuote"("PZero"), "PZero")), '
            '"PInput"("NQuote"("POutput"("NQuote"("PZero"), "PZero")), ^y."PDrop"(y))})}}'
        ],
    )
    assert st == "OK", st
    out_run = run_tcalc(binary, t3, profile="observe=run")
    assert "(finished true)" in out_run, out_run
    assert parse_states(out_run)[-1] == "(state (POutput (NQuote (PZero)) (PZero)))", out_run
    out_all = run_tcalc(binary, t3)
    assert parse_outcomes(out_all) == ["(outcome (POutput (NQuote (PZero)) (PZero)))"], out_all

    # 1d: Simultaneous use of bound name x AND twin *x, beside an inert *(n) atom!
    t4 = work / "rho_both_and_inert_drop.tcalc"
    st = compile_module(
        binary, "petta", "reflective", RHO_MODULE, t4,
        terms=[
            '{"PDrop"("NQuote"("PZero")), '
            '"PInput"("NQuote"("PZero"), ^x.{"POutput"(x, "PZero"), "PDrop"(x)}), '
            '"POutput"("NQuote"("PZero"), "POutput"("NQuote"("PZero"), "PZero"))}'
        ],
    )
    assert st == "OK", st
    out_all = run_tcalc(binary, t4)
    outcomes = parse_outcomes(out_all)
    assert len(outcomes) == 1, out_all
    final = outcomes[0]
    assert "(PDrop (NQuote (PZero)))" in final, final
    assert "(POutput (NQuote (POutput (NQuote (PZero)) (PZero))) (PZero))" in final, final
    assert " (POutput (NQuote (PZero)) (PZero))" in final, final

    # 1e: Inequivalent channels do not communicate (negative execution control).
    t5 = work / "rho_mismatch.tcalc"
    st = compile_module(
        binary, "petta", "reflective", RHO_MODULE, t5,
        terms=[
            '{"PInput"("NQuote"("POutput"("NQuote"("PZero"), "PZero")), ^x."PDrop"(x)), '
            '"POutput"("NQuote"("PZero"), "PZero")}'
        ],
    )
    assert st == "OK", st
    out_all = run_tcalc(binary, t5)
    outcomes = parse_outcomes(out_all)
    assert len(outcomes) == 1 and "PInput" in outcomes[0] and "POutput" in outcomes[0], out_all

    # 1f: Quoted parallel composition inside a non-bag constructor (`NQuote({...})`)
    # encodes cleanly as `(NQuote (PPar ...))` and normalizes / fires COMM normally.
    t6 = work / "rho_quote_par.tcalc"
    st = compile_module(
        binary, "petta", "reflective", RHO_MODULE, t6,
        terms=[
            '{"PInput"("NQuote"({"PZero", "POutput"("NQuote"("PZero"), "PZero")}), ^x."PDrop"(x)), '
            '"POutput"("NQuote"({"PZero", "POutput"("NQuote"("PZero"), "PZero")}), '
            '"POutput"("NQuote"("PZero"), "PZero"))}'
        ],
    )
    assert st == "OK", st
    t6_text = t6.read_text(encoding="utf-8")
    assert "(NQuote (PPar (PZero) (POutput (NQuote (PZero)) (PZero))))" in t6_text, t6_text
    assert parse_outcomes(run_tcalc(binary, t6)) == ["(outcome (POutput (NQuote (PZero)) (PZero)))"]
    print("[PASS] Rho.module live execution (comm, QuoteDrop cancellation, nested PPar chain, twin+name, mismatch control, quoted-par)")


def check_petri(binary, work):
    petri_out = work / "petri.tcalc"
    status = compile_module(binary, "petta", "reflective", PETRI_MODULE, petri_out)
    assert status == "OK", status
    got = petri_out.read_text(encoding="utf-8")
    assert got == EXPECTED_PETRI, f"Unexpected Petri output:\n{got}\nExpected:\n{EXPECTED_PETRI}"

    petri_he = work / "petri_he.tcalc"
    status_he = compile_module(binary, "he", "reflective", PETRI_MODULE, petri_he)
    assert status_he == "OK", status_he
    assert petri_he.read_text(encoding="utf-8") == got, "HE and PeTTa diverged on Petri.module"
    print("[PASS] Petri.module emits exact 4 rules (PeTTa == HE)")

    # 2a: {A, B} -> {C, D} -> {A, D}
    p1 = work / "petri_ab.tcalc"
    assert compile_module(binary, "petta", "reflective", PETRI_MODULE, p1, terms=['{"A", "B"}']) == "OK"
    out_run = run_tcalc(binary, p1, profile="observe=run")
    assert parse_states(out_run)[-1] == "(state (A) (D))", out_run
    assert parse_outcomes(run_tcalc(binary, p1)) == ["(outcome (A) (D))"]

    # 2b: {A, B, B} -> {C, D, B} -> {A, D, B} -> {C, D, D} -> {A, D, D}
    p2 = work / "petri_abb.tcalc"
    assert compile_module(binary, "petta", "reflective", PETRI_MODULE, p2, terms=['{"A", "B", "B"}']) == "OK"
    out_run = run_tcalc(binary, p2, profile="observe=run")
    assert parse_states(out_run)[-1] == "(state (A) (D) (D))", out_run
    assert parse_outcomes(run_tcalc(binary, p2)) == ["(outcome (A) (D) (D))"]

    # 2c: {A, D} cannot fire (deadlock preserving tokens)
    p3 = work / "petri_dead.tcalc"
    assert compile_module(binary, "petta", "reflective", PETRI_MODULE, p3, terms=['{"A", "D"}']) == "OK"
    assert parse_outcomes(run_tcalc(binary, p3)) == ["(outcome (A) (D))"]
    print("[PASS] Petri.module live execution ({A,B}->{A,D}, {A,B,B}->{A,D,D}, {A,D} stuck)")


def check_ccs_prefix(binary, work):
    ccs_mod = work / "CCSPrefix.module"
    ccs_mod.write_text(CCS_PREFIX_MODULE, encoding="utf-8")

    ccs_out = work / "ccs_prefix.tcalc"
    status = compile_module(binary, "petta", "reflective", ccs_mod, ccs_out)
    assert status == "OK", status
    got = ccs_out.read_text(encoding="utf-8")
    assert got == EXPECTED_CCS_PREFIX, f"Unexpected CCSPrefix output:\n{got}\nExpected:\n{EXPECTED_CCS_PREFIX}"
    print("[PASS] CCSPrefix.module emits exact normal-carrier + 2 rules (React, Tau)")

    # 3a: a.tau.0 | ~a.0 -> empty
    c1 = work / "ccs_handshake.tcalc"
    assert compile_module(
        binary, "petta", "reflective", ccs_mod, c1,
        terms=['{"CAct"("NZero", "CTau"("CNil")), "CCoAct"("NZero", "CNil")}'],
    ) == "OK"
    out_run = run_tcalc(binary, c1, profile="observe=run")
    assert parse_states(out_run)[-1] == "(state)", out_run
    assert parse_outcomes(run_tcalc(binary, c1)) == ["(outcome)"]

    # 3b: Two-stage handshake: a.(b.0) | ~a.(~b.0) -> empty
    c2 = work / "ccs_two_stage.tcalc"
    assert compile_module(
        binary, "petta", "reflective", ccs_mod, c2,
        terms=['{"CAct"("NZero", "CAct"("NNext"("NZero"), "CNil")), "CCoAct"("NZero", "CCoAct"("NNext"("NZero"), "CNil"))}'],
    ) == "OK"
    assert parse_outcomes(run_tcalc(binary, c2)) == ["(outcome)"]

    # 3c: Nondeterministic race on channel a: two distinct receivers compete for one ~a.0
    c3 = work / "ccs_race.tcalc"
    assert compile_module(
        binary, "petta", "reflective", ccs_mod, c3,
        terms=[
            '{"CAct"("NZero", "CAct"("NNext"("NZero"), "CNil")), '
            '"CAct"("NZero", "CCoAct"("NNext"("NZero"), "CNil")), '
            '"CCoAct"("NZero", "CNil")}'
        ],
    ) == "OK"
    outcomes = parse_outcomes(run_tcalc(binary, c3))
    assert len(outcomes) == 2, outcomes
    assert outcomes == [
        "(outcome (CAct (NNext (NZero)) (CNil)) (CAct (NZero) (CCoAct (NNext (NZero)) (CNil))))",
        "(outcome (CAct (NZero) (CAct (NNext (NZero)) (CNil))) (CCoAct (NNext (NZero)) (CNil)))",
    ], outcomes
    print("[PASS] CCSPrefix.module live execution (handshake+tau, 2-stage chain, 2-way nondeterministic race)")


def check_single_member_and_quoted_par(binary, work):
    # Single-member rewrite with ParCong is accepted.
    single_mod = work / "CCSPrefixSingle.module"
    single_mod.write_text(CCS_PREFIX_SINGLE_MEMBER, encoding="utf-8")
    single_out = work / "single.tcalc"
    assert compile_module(binary, "petta", "reflective", single_mod, single_out) == "OK"
    text = single_out.read_text(encoding="utf-8")
    assert "(transform Tau (take (CTau $p)) (make $p))" in text, text

    # Quoted space bag inside a normal 1-arg constructor on the RHS of a reaction.
    qpar_mod = work / "QuoteParMake.module"
    qpar_mod.write_text(QUOTE_PAR_MAKE_MODULE, encoding="utf-8")
    qpar_out = work / "quote_par_make.tcalc"
    assert compile_module(
        binary, "petta", "reflective", qpar_mod, qpar_out,
        terms=['{"CTau"("CNil")}'],
    ) == "OK"
    qtext = qpar_out.read_text(encoding="utf-8")
    assert "(normal-carrier CPar bag flatten (unit (CNil)) open)" in qtext, qtext
    assert "(transform Wrap (take (CTau $p)) (make (CSend (NQuote (CPar $p (CNil))))))" in qtext, qtext
    assert parse_outcomes(run_tcalc(binary, qpar_out)) == [
        "(outcome (CSend (NQuote (CNil))))"
    ]
    print("[PASS] single-member rewrite and quoted-bag RHS regressions")


def check_reaction_shapes(binary, work):
    cases = [
        ("CCS_with_choice_no_nu", CCS_WITH_SUM_NO_NU, "matchedInside", '("React" "CSum")'),
        ("CCS_corpus", None, "matchedInside", '("React" "CSum")'),
        ("FullLambda", None, "noBag", "none"),
        ("RhoSwap", RHO_SWAP_MODULE, "notPrincipal", '("Swap" "Comm")'),
        ("BoxContext", UNSUPPORTED_CONTEXT_MODULE, "notReaction", '"BoxCong"'),
        ("CCSIdle", CCS_IDLE_MODULE, "takesNonMember", '("Idle" "CNil")'),
        ("CCSEmptyBag", CCS_EMPTY_BAG_MODULE, "takesNonMember", '("EmptyBag" "CPar")'),
        ("CCSBareUnknown", CCS_BARE_UNKNOWN, "takesUnknown", '("DropAny" "p")'),
        ("BareVarClash", BARE_VAR_CLASH_MODULE, "takesUnknown", '("Clash" "p")'),
        ("BareRuleClash", BARE_RULE_CLASH_MODULE, "takesUnknown", '("R" "p")'),
        ("SharedProc", SHARED_UNDECIDED_MODULE, "sharedUndecided", '("SyncProc" "p")'),
        ("CCSRootNoCong", CCS_ROOT_NO_CONG, "rootWithoutCongruence", '"Tau"'),
        ("JudgmentsOnly", JUDGMENTS_ONLY_MODULE, "noReactions", "none"),
        ("ClosedInsideOpen", None, "noReactions", "none"),
        ("GuardedSpace", GUARDED_REACTION_MODULE, "notReaction", '"GuardedReact"'),
        ("AuxCommEq", AUX_COMM_EQ_MODULE, "generalEquation", '"CommPair"'),
        ("RestInTake", REST_IN_TAKE_MODULE, "readsRest", '("LeakRest" "rest")'),
        ("ReverseRetractionBare", REVERSE_RETRACTION_BARE_MODULE, "takesUnknown", '("DropAny" "p")'),
        ("SameSortAuxRetraction", SAME_SORT_AUX_RETRACTION_MODULE, "generalEquation", '"EncDec"'),
        ("LhsTwinDrop", LHS_TWIN_DROP_MODULE, "notPrincipal", '("QuoteDrop" "TakeDrop")'),
        ("TwoTwinsSameSort", TWO_TWINS_SAME_SORT_MODULE, "generalEquation", '"QuoteDrop2"'),
        ("CrossScopeBinder", CROSS_SCOPE_BINDER_MODULE, "notReaction", '"p"'),
        ("HomogPlusFlat", HOMOG_PLUS_FLAT_MODULE, "nonCompositionCollection", '"TagBag"'),
        ("NonSpaceBagInMake", NON_SPACE_BAG_IN_MAKE_MODULE, "otherCollection", '"BoxBag"'),
        # Theorem B counterexamples S1, S2, S3b, S3c, S4, S7b, S8, S10
        ("S1PlainBag", S1_PLAIN_BAG_ALONGSIDE_MODULE, "otherCollection", '"AltBag"'),
        ("S2HashSetSpace", S2_HASHSET_ON_SPACE_MODULE, "nonCompositionCollection", '"SetPar"'),
        ("S3bWrappedBag", S3B_WRAPPED_BAG_MODULE, "noBag", "none"),
        ("S3cFlattenNoUnit", S3C_FLATTEN_NO_UNIT_MODULE, "noBag", "none"),
        ("S4OtherHashSet", S4_OTHER_SORT_HASHSET_MODULE, "nonCompositionCollection", '"TagSet"'),
        ("S7bSubstEq", S7B_SUBST_EQUATION_MODULE, "composes", '"SubstEq"'),
        ("S8TaggedBag", S8_TWO_PARAM_TAGGED_BAG_MODULE, "nonCompositionCollection", '"TaggedBag"'),
        ("S10BareUnknown", S10_ZERO_HEAD_BARE_UNKNOWN_MODULE, "takesUnknown", '("DropAny" "p")'),
        ("S11ExtraEmptyVarEq", S11_EXTRA_EMPTY_VAR_EQ_MODULE, "generalEquation", '"QD"'),
        ("S27TwinRevSideEmptyVar", S27_TWIN_REV_SIDE_EMPTY_VAR_MODULE, "generalEquation", '"QD"'),
    ]
    for label, source, expected_code, expected_detail in cases:
        if label == "CCS_corpus":
            mod_path = CCS_MODULE
        elif label == "FullLambda":
            mod_path = LAMBDA_MODULE
        elif label == "ClosedInsideOpen":
            mod_path = ROOT / "tests/tcalc/closed_inside_open.module"
        else:
            mod_path = work / f"{label}.module"
            mod_path.write_text(source, encoding="utf-8")
        out_path = work / f"{label}.tcalc"
        status = compile_module(binary, "petta", "reflective", mod_path, out_path)
        assert not out_path.exists(), f"{label} has no direct reaction image"
        prefix = f"(SpaceShapeMismatch {expected_code} {expected_detail} "
        assert status.startswith(prefix), f"{label}: expected {prefix!r}..., got {status!r}"
        print(f"[PASS] outside {label}: {status}")


def check_reflective_await(binary, work):
    # 1. Rho.module in reflective-await: ZERO fixed transforms (PeTTa == HE).
    ra_petta = work / "rho_reflective_await_petta.tcalc"
    assert compile_module(binary, "petta", "reflective-await", RHO_MODULE, ra_petta) == "OK"
    got_p = ra_petta.read_text(encoding="utf-8")
    assert got_p == EXPECTED_RHO_REFLECTIVE_AWAIT, got_p
    assert "(transform " not in got_p

    ra_he = work / "rho_reflective_await_he.tcalc"
    assert compile_module(binary, "he", "reflective-await", RHO_MODULE, ra_he) == "OK"
    assert ra_he.read_text(encoding="utf-8") == got_p

    # 1a. Basic comm with 0 fixed transforms.
    ra_comm = work / "ra_comm.tcalc"
    assert compile_module(
        binary, "petta", "reflective-await", RHO_MODULE, ra_comm,
        terms=[
            '{"PInput"("NQuote"("PZero"), ^x."PDrop"(x)), '
            '"POutput"("NQuote"("PZero"), "POutput"("NQuote"("PZero"), "PZero"))}'
        ],
    ) == "OK"
    assert "(transform " not in ra_comm.read_text(encoding="utf-8")
    assert parse_outcomes(run_tcalc(binary, ra_comm)) == [
        "(outcome (POutput (NQuote (PZero)) (PZero)))"
    ]

    # 1b. Strict-core static PDrop(NQuote(...)) stays inert (one-directional NQuote/PDrop).
    ra_static = work / "ra_static_drop.tcalc"
    assert compile_module(
        binary, "petta", "reflective-await", RHO_MODULE, ra_static,
        terms=[
            '{"PInput"("NQuote"("PZero"), ^x."PDrop"(x)), '
            '"POutput"("NQuote"("PZero"), "PDrop"("NQuote"("POutput"("NQuote"("PZero"), "PZero"))))}'
        ],
    ) == "OK"
    assert parse_outcomes(run_tcalc(binary, ra_static)) == [
        "(outcome (PDrop (NQuote (POutput (NQuote (PZero)) (PZero)))))"
    ]

    # 1c. Nested dynamic channel-passing receiver + QuoteDrop cancellation + quoted receiver sent as data.
    ra_nested = work / "ra_nested.tcalc"
    assert compile_module(
        binary, "petta", "reflective-await", RHO_MODULE, ra_nested,
        terms=[
            '{"POutput"("NQuote"("PZero"), "PInput"("NQuote"("POutput"("NQuote"("PZero"), "PZero")), ^y."PDrop"(y))), '
            '"PInput"("NQuote"("PZero"), ^x."PDrop"(x)), '
            '"POutput"("NQuote"("POutput"("NQuote"("PZero"), "PZero")), "POutput"("NQuote"("PZero"), "PZero"))}'
        ],
    ) == "OK"
    assert "(transform " not in ra_nested.read_text(encoding="utf-8")
    assert parse_outcomes(run_tcalc(binary, ra_nested)) == [
        "(outcome (POutput (NQuote (PZero)) (PZero)))"
    ]

    # 1d. 2-way nondeterministic race matches reflective fixed-transform mode.
    ra_race = work / "ra_race.tcalc"
    rf_race = work / "rf_race.tcalc"
    race_term = [
        '{"PInput"("NQuote"("PZero"), ^x."PDrop"(x)), '
        '"POutput"("NQuote"("PZero"), "PZero"), '
        '"POutput"("NQuote"("PZero"), "POutput"("NQuote"("PZero"), "PZero"))}'
    ]
    assert compile_module(binary, "petta", "reflective-await", RHO_MODULE, ra_race, terms=race_term) == "OK"
    assert compile_module(binary, "petta", "reflective", RHO_MODULE, rf_race, terms=race_term) == "OK"
    assert parse_outcomes(run_tcalc(binary, ra_race)) == parse_outcomes(run_tcalc(binary, rf_race))
    assert len(parse_outcomes(run_tcalc(binary, ra_race))) == 2
    print("[PASS] reflective-await on Rho.module (0 fixed transforms, PeTTa == HE, static-drop inertness, nested/quoted receiver, race parity)")

    # 2. Non-Rho direct-payload two-partner language (proves zero language-specific hardcoding).
    dc_mod = work / "DirectChan.module"
    dc_mod.write_text(DIRECT_CHAN_MODULE, encoding="utf-8")
    dc_p = work / "dc_petta.tcalc"
    dc_h = work / "dc_he.tcalc"
    dc_terms = ['{"Wait"("C1", ^v."Done"(v)), "Emit"("C1", "V1")}']
    assert compile_module(binary, "petta", "reflective-await", dc_mod, dc_p, terms=dc_terms) == "OK"
    assert compile_module(binary, "he", "reflective-await", dc_mod, dc_h, terms=dc_terms) == "OK"
    dc_text = dc_p.read_text(encoding="utf-8")
    assert dc_text == dc_h.read_text(encoding="utf-8")
    assert "(transform " not in dc_text
    assert "(await (" in dc_text
    assert parse_outcomes(run_tcalc(binary, dc_p)) == ["(outcome (Done (V1)))"]
    print("[PASS] reflective-await on non-Rho DirectChan (0 fixed transforms, PeTTa == HE, live execution)")

    # 3. ActingRewrites.module: non-binder reaction preserves ordinary fixed transform route in both dialects.
    ar_r_p = work / "ar_refl_petta.tcalc"
    ar_r_h = work / "ar_refl_he.tcalc"
    ar_a_p = work / "ar_await_petta.tcalc"
    ar_a_h = work / "ar_await_he.tcalc"
    assert compile_module(binary, "petta", "reflective", ACTING_REWRITES_MODULE, ar_r_p) == "OK"
    assert compile_module(binary, "he", "reflective", ACTING_REWRITES_MODULE, ar_r_h) == "OK"
    assert compile_module(binary, "petta", "reflective-await", ACTING_REWRITES_MODULE, ar_a_p) == "OK"
    assert compile_module(binary, "he", "reflective-await", ACTING_REWRITES_MODULE, ar_a_h) == "OK"
    ar_text = ar_r_p.read_text(encoding="utf-8")
    assert ar_r_h.read_text(encoding="utf-8") == ar_text
    assert ar_a_p.read_text(encoding="utf-8") == ar_text
    assert ar_a_h.read_text(encoding="utf-8") == ar_text
    assert "(transform Install " in ar_text
    print("[PASS] ActingRewrites.module preserves ordinary generic route in reflective and reflective-await (PeTTa == HE)")

    # 4. Negative exclusion controls: overlapping consumer, binder-smuggling maker, receiver-spawning template, flat bag.
    for label, source, expected_transforms in [
        ("DirectChanOverlap", DIRECT_CHAN_OVERLAP_MODULE, ("(transform Deliver ", "(transform Cancel ")),
        ("DirectChanSmuggle", DIRECT_CHAN_SMUGGLE_MODULE, ("(transform Deliver ", "(transform Unbox ")),
        ("DirectChanSpawnTemplate", DIRECT_CHAN_SPAWN_TEMPLATE_MODULE, ("(transform Deliver ",)),
    ]:
        m = work / f"{label}.module"
        m.write_text(source, encoding="utf-8")
        op = work / f"{label}_petta.tcalc"
        oh = work / f"{label}_he.tcalc"
        assert compile_module(binary, "petta", "reflective-await", m, op) == "OK"
        assert compile_module(binary, "he", "reflective-await", m, oh) == "OK"
        txt = op.read_text(encoding="utf-8")
        assert txt == oh.read_text(encoding="utf-8")
        for tok in expected_transforms:
            assert tok in txt, f"{label}: expected fallback {tok!r} in:\n{txt}"
        assert "(await " not in txt
    petri_a = work / "petri_await.tcalc"
    assert compile_module(binary, "petta", "reflective-await", PETRI_MODULE, petri_a) == "OK"
    assert petri_a.read_text(encoding="utf-8") == EXPECTED_PETRI

    # 5. Unary 0-key receiver must distinguish non-canonical bvar and bag-literal arguments.
    uw_mod = work / "UnaryWait.module"
    uw_mod.write_text(UNARY_WAIT_MODULE, encoding="utf-8")
    for bad_tag, bad_term in [
        ("bvar", '{"Box"(^x."Wait"(x))}'),
        ("bag", '{"Wait"({"Empty"})}'),
    ]:
        bad_out = work / f"unary_wait_bad_{bad_tag}.tcalc"
        st = compile_module(binary, "petta", "reflective-await", uw_mod, bad_out, terms=[bad_term])
        assert st.startswith('(SpaceShapeMismatch nonCanonicalCode "Wait" '), f"{bad_tag}: {st}"
        assert not bad_out.exists()
    print("[PASS] reflective-await exclusion controls (overlapping consumer, noncanonical maker, spawn template, flat bag, unary noncanonical input)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path, help="path to cetta binary")
    parser.add_argument("work", type=Path, help="working directory for compiled outputs")
    args = parser.parse_args()
    binary = args.cetta.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    check_generic_purity()
    check_binding_fields(binary)
    check_rho(binary, work)
    check_petri(binary, work)
    check_iter_poll(binary, work)
    check_guard_labels(binary, work)
    check_scoped_guard(binary, work)
    check_guard_dependencies(binary, work)
    check_guard_boundary(binary, work)
    check_ccs_prefix(binary, work)
    check_single_member_and_quoted_par(binary, work)
    check_reflective_await(binary, work)
    check_reaction_shapes(binary, work)
    print("ALL SPACE-PROGRAM CHECKS PASSED!")


if __name__ == "__main__":
    main()
