#!/usr/bin/env python3
"""Space lookups grow linearly with the space, in PeTTa.

Each workload is counted among N and 8N atoms of string keys (a notice
scan's tasks): the instructions of a program that makes its lookups less
those of the same program without them, or processor times where no
instructions can be counted.  That work must grow less than 16 times, twice
linear, where a pass over the space per lookup grows 64 times:

  - 8 lookups per atom of a head the space does not hold, the first argument
    unbound;
  - the same of a head one atom holds;
  - the same of a head without arguments, (Q);
  - a notice scan forgetting its tasks in one space: its seen records
    removed one by one through a function, as the scan does (they are
    removed by mark, so later lookups meet removed atoms), then per task a
    ground lookup of the removed seen record, a lookup of the pending
    record and its removal;
  - a rho payload per task that adds a record of its own, looks both up, the
    task's and the new one, and removes the task's: the payload reads the
    space through a layer above it, which must cost no pass over the space.

N is 500: a head with 4096 facts or more has its facts kept in a relation,
which lookups of another head pass over at once, so the costs measured here
are those of spaces below that size.  A lookup with no atom at all,
($h $x $x $a $b), reads every atom, as no index serves it: the check must
reject that control, or it could not tell a quadratic workload."""
import os
import resource
import shutil
import subprocess
import sys
import tempfile

SMALL, LARGE, THRESHOLD = 500, 4000, 16.0

PRELUDE = """!(import! &self (library str))
(= (name $i) (str:concat "task-" (repr $i)))
(= (put $p $s $t) (let $_ (add-atom $p (P $t 100.0 False "lane")) (add-atom $s (S $t))))
(= (fill $p $s $i $n) (if (>= $i $n) () (let $_ (put $p $s (name $i)) (fill $p $s (+ $i 1) $n))))
(= (unsee $s $t) (remove-atom $s (S $t)))
(= (unsee-all $s $i $n) (if (>= $i $n) () (let $_ (unsee $s (name $i)) (unsee-all $s (+ $i 1) $n))))
(= (seen? $s $t) (not (== (collapse (match $s (S $t) True)) ())))
(= (pending $p $t) (case (collapse (match $p (P $t $a $b $c) ($a $b $c))) ((() none) ($e (car-atom $e)))))
(= (forget $p $t) (case (pending $p $t) ((none ()) (($a $b $c) (remove-atom $p (P $t $a $b $c))))))
(= (step forget $p $i) (let $t (name $i) (if (seen? $p $t) () (forget $p $t))))
(= (step absent $p $i) (collapse (match $p (F $x) $x)))
(= (step rare $p $i) (collapse (match $p (Q $x) $x)))
(= (step bare $p $i) (collapse (match $p (Q) here)))
(= (step payload $p $i)
   (let $t (name $i)
     (rhometta:run (rho:par
       (rho:send (rho:quote rho:nil)
         (rhometta:eval (let* (($_1 (add-atom $p (S $i))) ($seen ((seen? $p $t) (seen? $p $i))) ($_2 (unsee $p $t)))
                          ($seen (seen? $p $t)))))
       (rho:recv (rho:quote rho:nil) $y (rho:drop $y))))))
(= (step control $p $i) (collapse (match $p ($h $x $x $a $b) $h)))
(= (loop $look $p $i $n) (if (>= $i $n) () (let $_ (step $look $p $i) (loop $look $p (+ $i 1) $n))))
(= (prepare absent $p $n) ())
(= (prepare rare $p $n) (add-atom $p (Q 7)))
(= (prepare bare $p $n) (add-atom $p (Q)))
(= (prepare forget $p $n) (unsee-all $p 0 $n))
(= (prepare payload $p $n) (import! &self rhometta))
(= (prepare control $p $n) ())
(= (run $look $n $lookups)
   (let* (($p (new-space)) ($_1 (fill $p $p 0 $n)) ($_2 (prepare $look $p $n))
          ($_3 (loop $look $p 0 $lookups)))
     (done $lookups)))
"""

WORKLOADS = [("absent", "a head the space does not hold", 8),
             ("rare", "a head one atom holds", 8),
             ("bare", "a head without arguments", 8),
             ("forget", "a notice scan forgetting its tasks", 1),
             ("payload", "a rho payload for each task", 1)]
CONTROL = ("control", "a lookup with no atom (control)", 1)


def instructions(command, directory):
    """What the command prints and the instructions that it takes, or None where they are not counted."""
    counts = os.path.join(directory, "instructions")
    if not shutil.which("perf"):
        return None
    done = subprocess.run(["perf", "stat", "-x,", "-e", "instructions:u", "-o", counts] + command,
                          capture_output=True, text=True, timeout=600)
    if not os.path.exists(counts):
        return None
    with open(counts) as handle:
        for line in handle:
            fields = line.split(",")
            if len(fields) > 2 and "instructions" in fields[2] and fields[0].isdigit():
                return done.stdout, int(fields[0])
    return None


def processor_time(command):
    """What the command prints and the least processor time of three runs, in microseconds."""
    best, printed = None, ""
    for _ in range(3):
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        printed = subprocess.run(command, capture_output=True, text=True, timeout=600).stdout
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        spent = (after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime) * 1e6
        best = spent if best is None else min(best, spent)
    return printed, best


def work(binary, directory, look, n, lookups):
    source = os.path.join(directory, f"{look}-{n}-{lookups}.metta")
    with open(source, "w") as handle:
        handle.write(PRELUDE + f"!(run {look} {n} {lookups})\n")
    command = [binary, "--lang", "petta", source]
    printed, spent = instructions(command, directory) or processor_time(command)
    if f"(done {lookups})" not in printed:
        raise SystemExit(f"FAIL: {look} at {n} did not end: {printed[-300:]}")
    return spent


def check_payload(binary, directory):
    """A payload reads its base and own writes. Its removal stays local."""
    source = os.path.join(directory, "payload-answers.metta")
    with open(source, "w") as handle:
        handle.write(PRELUDE + """
!(bind! &s (new-space))
!(fill &s &s 0 45)
!(prepare payload &s 45)
!(step payload &s 5)
!(step payload &s 99)
!(seen? &s (name 5))
!(seen? &s 5)
""")
    done = subprocess.run([binary, "--lang", "petta", source],
                          capture_output=True, text=True, timeout=60)
    expected = ["true", "()", "true", "(rho:val ((true true) false))",
                "(rho:val ((false true) false))", "true", "false"]
    if done.returncode or done.stderr or done.stdout.splitlines() != expected:
        raise SystemExit(f"FAIL: payload answers: {done.returncode}\n{done.stdout}{done.stderr}")


def main():
    binary = os.path.abspath(sys.argv[1])
    failures = []
    with tempfile.TemporaryDirectory(prefix="space-growth-") as directory:
        check_payload(binary, directory)
        for look, label, times in WORKLOADS + [CONTROL]:
            small, large = (work(binary, directory, look, n, times * n) - work(binary, directory, look, n, 0)
                            for n in (SMALL, LARGE))
            ratio = large / max(small, 1)
            print(f"{label}: {small / 1e6:.1f} million at {SMALL}, {large / 1e6:.1f} at {LARGE}, ratio {ratio:.1f}")
            if look == "control":
                if ratio < THRESHOLD:
                    failures.append(f"the check accepted the quadratic control ({ratio:.1f})")
            elif ratio >= THRESHOLD:
                failures.append(f"{label} grows {ratio:.1f} times for {LARGE // SMALL} times the atoms")
    for failure in failures:
        print("FAIL: " + failure)
    if not failures:
        print(f"PASS: space lookups grow linearly in PeTTa (threshold {THRESHOLD:.0f} "
              f"for {LARGE // SMALL} times the atoms)")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
