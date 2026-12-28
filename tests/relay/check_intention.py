"""A paid change of plan, dependent repair, and separate publication."""
import argparse
from pathlib import Path

from check_principles import exact
from transport_support import ROOT, S, check, parse_row, run


EXAMPLE = ROOT / "examples/relay/revising_intention.metta"
START = """!(import! &self intent)
(: method (Definition (Pi f (Pi x Nat Nat) (Pi n Nat Nat)) (fn f (fn n (App f n)))))
!(bind! &q (quote (Call (Ref method) ((fn x (succ x))) (zero))))
!(bind! &r (quote (Call (Ref method) ((fn x x)) ((succ zero)))))
!(bind! &w (intent:start trial 2))
"""
PING = """
(= (from-left (Considered $route (Advice $turn $proof $view $value))) (Try &r from-right))
(= (from-right (Considered $route (Advice $turn $proof $view $value))) (Try &q from-left))
!(let $r (intent:pursue &w &q from-left 500000)
   (case $r
     (((Back $why (Considered $how (Advice (Turn $name $n $call) $proof $seen $v)))
         (Done $why $how $n (== $call &q) $v))
      ($bad $bad))))
"""


def opportunities(binary):
    exact(binary, START + """
!(let* (((Ready $a) (intent:order &w &q))
        ((Ready $b) (intent:order &w &r))
        ($old (App $a (New 500000)))
        ((Advice $t $proof $view $v) $old)
        ($g (intent:authorize &w &q $old 500000))
        ($draft (propose $g))
        ($again (App $a (New 500000)))
        ($late (App $b (New 500000)))
        ($new (intent:ask &w &r (New 500000)))
        ((Advice $t2 $p $u $a2) $new))
    (Race $v $a2 $again $late (preview $draft) (commit $g $draft)
       (intent:authorize &w &q $old 500000) (intent:order &w &q)))
!(world:facts &w)
""", "(Race (succ zero) (succ zero) (Refused spent) (Refused stale) ((Sent trial (succ zero))) "
          "stale (Refused changed-turn) (HandBack trial))",
          "((Turn trial 0 (Call (Ref method) ((Lam (idx 0))) ((succ zero)))))")
    for credit in range(7):
        program = START.replace("trial 2", f"trial {credit}") + PING
        at = "Fresh" if credit == 1 else "Switch"
        expected = (f"(Done (HandBack trial) {at} 0 {credit % 2 == 1} (succ zero))"
                    if credit else "(Back (HandBack trial) Start)")
        exact(binary, program, expected)
    exact(binary, START + """
!(bind! &advice (intent:ask &w &q (New 500000)))
!(bind! &g (intent:authorize &w &q &advice 500000))
!(bind! &p (propose &g))
!(let* (((Ready $ask) (intent:order &w &r))
         ($i (intent:stop &w)))
   (Interrupted $i (App $ask (New 500000)) (commit &g &p)
      (intent:authorize &w &q &advice 500000)
      (intent:order &w &q) (world:facts &w)))
""", "(Interrupted (Committed ((Stopped trial 1))) (Refused stale) stale "
          "(Refused inactive) (Interrupted trial 1) ((Stopped trial 1)))")


def permissions(binary):
    exact(binary, START + """
!(let* (($a (intent:ask &w &q (New 500000)))
        ((Advice $turn $proof $view $v) $a)
        ((Application $id $call $exact $reading) $view)
        ($fake (quote (Advice $turn $proof $view zero)))
        ($lie (quote (Advice $turn $proof (Application $id $call zero $reading) $v)))
        ($right (intent:authorize &w &q $a 500000))
        ($old (propose $right))
        ($_ (world:revoke &w $right))
        ($fresh (intent:authorize &w &q $a 500000))
        ($p (propose $fresh))
        ($check (Refusals (intent:authorize &w &q $fake 500000)
                 (intent:authorize &w &q $lie 500000)
                 (intent:authorize &w &r $a 500000)
                 (intent:authorize &w &q (quote (Advice VerifiedSuccess)) 500000)))
        ($denied (commit $right $old))
        ($wrong (commit $fresh $old))
        ($ok (commit $fresh $p)))
   (Permissions $check $denied $wrong $ok (commit $fresh $p)
      (intent:order &w &r) (world:facts &w)))
""", "(Permissions (Refusals (Refused value) (Refused (Rejected application)) "
          "(Refused changed-turn) (Outside advice)) revoked unauthorized "
          "(Committed ((Sent trial (succ zero)))) spent (Finished trial) ((Sent trial (succ zero))))")
    exact(binary, START + """
!(bind! &a (intent:ask &w &q (New 500000)))
!(bind! &g (intent:authorize &w &q &a 500000))
!(bind! &p (propose &g))
!(add-atom &self (quote (: another (Definition Nat zero))))
!(commit &g &p)
!(intent:authorize &w &q &a 500000)
!(remove-atom &self (quote (: another (Definition Nat zero))))
!(commit &g &p)
!(bind! &f (intent:authorize &w &q &a 500000))
!(commit &f &p)
!(commit &f (propose &f))
!(world:facts &w)
""", "changed-theory", "(Refused ChangedSignature)", "changed-theory", "unauthorized",
          "(Committed ((Sent trial (succ zero))))", "((Sent trial (succ zero)))")


def incomplete(binary):
    exact(binary, START + """
!(bind! &bad (world:new (quote ((Turn trial -1 Idle)))))
!(bind! &half (world:new (quote ((Turn trial 1.5 Idle)))))
!(intent:pursue &bad &q never-called 500000)
!(intent:order &half &q)
!(intent:stop &bad)
!(intent:authorize &bad &q (quote (Advice forged bogus viewed zero)) 500000)
!(world:facts &bad)
""", "(Back (Outside task) Start)", "(Outside task)", "(Outside active)",
          "(Refused inactive)", "((Turn trial -1 Idle))")
    exact(binary, START + """
!(intent:start 7 3)
!(intent:start test -1)
!(intent:start test 1.5)
!(intent:start test 0.0)
!(intent:start test 3/2)
!(intent:start test two)
!(intent:order &w (quote (Call (Ref id) ($k) ())))
!(intent:order &w (quote (Call (Ref id) zero ())))
!(let $t &w (intent:order &w (quote (Call (Ref id) ($t) ()))))
!(world:facts &w)
!(let $x (intent:ask &w &q (New 0))
   (case $x (((Advice $t $proof $v $a) (Unexpected $a)) ($other $x))))
!(intent:ask &w &q (Again bogus 50000))
!(intent:order &w &q)
""", *["(Outside task)"] * 6, "(Outside open)", "(Outside arguments)", "(Outside open)",
          "((Turn trial 2 Idle))", "(Reconsider (Turn trial 1 (Call (Ref method) "
          "((Lam (succ (idx 0)))) (zero))) (Pending budget))",
          "(Reconsider (Turn trial 0 (Call (Ref method) ((Lam (succ (idx 0)))) (zero))) "
          "(Outside request))", "(HandBack trial)")


def revision(binary):
    exact(binary, EXAMPLE, "(Inspection (Left 0) (Next (HandBack inspection)) "
          "(Proposed ((Sent inspection (Pair (succ (succ zero)) (Pair (succ (succ (succ zero))) "
          "(Refl (succ (succ (succ zero))))))))) (Commit revoked) (Unchanged True))")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    binary = parser.parse_args().binary.resolve(strict=True)
    revision(binary)
    opportunities(binary)
    permissions(binary)
    incomplete(binary)
    print("PASS: paid consultations, plan switching, interruption, repaired witnesses and live grants")


if __name__ == "__main__":
    main()
