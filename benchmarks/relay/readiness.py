"""What does it cost to ask a strategy which arm it would choose after bind?

The subject is a varying series of continuation queries about one immutable
pair of computations. No answer is executed. All routes pay for checking the
declarations. The fused route lets the checker do its own demand reduction.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median

from normalize import measure


def workload(depth, count, route, pending):
    sig = "Nat (fn q Nat Nat)"
    zero = f"(Return {sig} Nat zero)"
    wait = f"(AskFor {sig} Nat zero (fn x (Return {sig} Nat x)))"
    tp = f"(Program {sig} Nat)"
    src = f"""!(import! &self effects (chainProgram Choose Program Return))
!(import! &self readiness (preferReady preparedChoice readiness))
(: arm0 (Definition {tp} {zero}))
(: duplicate (Definition (Pi p {tp} {tp})
    (fn p (Choose {sig} Nat p p))))
"""
    for i in range(1, depth+1):
        src += f"(: arm{i} (Definition {tp} (Ref duplicate (Ref arm{i-1}))))\n"
    left = f"(Ref arm{depth})"
    right = left if pending else zero
    tally = ["()"]*2
    if route == "prepared":
        src += f"!(bind! &s (let (Normal $T $s) (type:normal (Ref readiness {sig} Nat {right})) $s))\n"
        tally.append("()")
    for j in range(count):
        v = "(succ " * j + "zero" + ")" * j
        ret = f"(Return {sig} Nat {v})"
        wait_at = wait.replace("Nat zero (fn x", f"Nat {v} (fn x")
        f = f"(fn x {wait_at if j % 2 else ret})"
        if route == "prepared":
            src += (f"!(let $s &s (type:normal (Ref preparedChoice {sig} Nat $s Nat {f})))\n")
        else:
            l = f"(Ref chainProgram {sig} Nat Nat {left} {f})"
            r = f"(Ref chainProgram {sig} Nat Nat {right} {f})"
            if route == "fused":
                src += f"!(type:normal (Ref preferReady {sig} Nat {l} {r}))\n"
            else:
                src += f"""!(let* (((Normal $T $l) (type:normal {l}))
                    ((Normal $U $r) (type:normal {r})))
                  (type:normal (Ref preferReady {sig} Nat $l $r)))
"""
        tally.append("(Normal direction::Direction direction::" + ("Left" if pending or j % 2 else "Right") + ")")
    return src, "".join(f"[{x}]\n" for x in tally)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--depths", type=int, nargs="+", default=[1, 5, 8])
    parser.add_argument("--calls", type=int, nargs="+", default=[1, 8])
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    if min(*args.depths, *args.calls, args.repeat) < 1:
        parser.error("depths, call counts and repetitions must be positive")
    binary = args.binary.resolve(strict=True)
    print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("depth calls pending route instructions peak_KiB")
    for d in args.depths:
        for n in args.calls:
            for pending in [False, True]:
                samples = {r: [] for r in ("materialize", "fused", "prepared")}
                for i in range(args.repeat):
                    for route in list(samples)[::1 if i % 2 == 0 else -1]:
                        samples[route].append(measure(binary, *workload(d, n, route, pending)))
                for route, group in samples.items():
                    print(d, n, int(pending), route, *map(median, zip(*group)), flush=True)


if __name__ == "__main__":
    main()
