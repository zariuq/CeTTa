"""Interpret a step with an additional resource and recover its evidence."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from proof import ask, replay
from structural import run

SOURCE = "tests/tcalc/purse_layers.module"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oslf", type=Path)
    parser.add_argument("--host", action="store_true")
    args = parser.parse_args()
    cmd = [args.oslf.resolve()] + (["--oslf"] if args.host else [])
    for stage in ["Paid", "Timed", "Passing", "CalledRest", "Counting", "Tolled",
                  "Folded", "Purse", "SameEndpoints", "EmptySource"]:
        hand = {"SameEndpoints": "Same", "EmptySource": "Empty"}.get(stage, stage)
        actual = run(cmd, "--transform", f"{SOURCE}#{stage}")
        written = run(cmd, "--transform", f"{SOURCE}#{hand}ByHand")
        assert actual == written, stage
    for stage in ["PolymorphicPaths", "StepsElsewhere", "AsksEach", "RemoteEquation",
                  "AsksLater", "TwoRewrites", "QuantifiedPurse", "TwoRests", "OnPaid"]:
        run(cmd, "--ntt", f"{SOURCE}#{stage}", ok=False)

    def pay(stage, start, end=None):
        q = f"(dia (is {end}))" if end else "(dia top)"
        return ask(cmd, f"{SOURCE}#{stage}", q, start, "established" if end else "refuted", rounds=7)

    pay("Paid", "(Paid A None)")
    pay("Paid", "(Paid (Wrap A) (Coin None))", "(Paid (Wrap B) None)")
    pay("Paid", "(Paid (Lam (lam y A)) (Coin None))", "(Paid (Lam (lam z B)) None)")
    pay("Paid", "(Paid (Two A A) (Coin (Coin (Coin None))))")
    pay("Paid", "(Paid (Two A A) (Coin (Coin (Coin (Coin None)))))", "(Paid (Two B B) (Coin None))")
    pay("Timed", "(Timed (Paid A (Coin None)) (Tick Now))", "(Timed (Paid B None) (Note None Now))")
    pay("Timed", "(Timed (Paid A (Coin None)) Now)")
    pay("Passing", "(Paid (bag A C) (Coin None))", "(Paid (bag B C) None)")
    pay("SameEndpoints", "(Paid (bag A C) (Coin None))")
    pay("Purse", "(With (Drop Coin Gold Stop) (Cons Coin Gold (Nil Coin)))", "(With Stop (Nil Coin))")
    with TemporaryDirectory(dir="runtime") as directory:
        path = Path(directory) / "Edited.module"
        path.write_text(Path(SOURCE).read_text().replace("Go: (Coin R) ~> R;", "Go: (Coin R) ~> (Coin R);", 1))
        q, start = "(dia (is (Paid B None)))", "(Paid A (Coin None))"
        proof = run(cmd, f"{SOURCE}#Paid", q, start, "7")
        edited = f"{path}#Paid"
        replay(cmd, edited, q, start, proof, accepted=False)
        ask(cmd, edited, q, start, "refuted", rounds=7)
    print("Ten resource layers agree with handwritten definitions, including scoped costs and frame guards")


if __name__ == "__main__":
    main()
