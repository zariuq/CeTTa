"""Exercise ordinary MeTTa search, Relay replay and durable proposal storage."""
import argparse
from pathlib import Path
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))

from relay_proof_workspace import Workspace, recheck, ground
from space_service_client import E, S, encode
from value_worker_client import Worker


def require(ok, value):
    if not ok:
        raise AssertionError(value)


def head(value, name):
    require(isinstance(value, tuple) and value[0] == S(name), value)


P, Q = S("p"), S("q")
SIG = E("Signature", (), ((P, 0), (Q, 0)))
ROWS = ((E("Pos", P), E("Pos", Q)), (E("Neg", P),), (E("Neg", Q),))
TASK = E("Request", S("r0"), (S("divide"), S("left"), S("right")), E("Tableau", SIG, ROWS))
HUMAN = E("Draft", TASK, S("Editor"), (E("Fill", S("divide"), E("Split", 0)),))


def parallel(worker, n):
    jobs = tuple(E("Seek", S(f"writer{i}"), S("right" if i % 2 else "left"), TASK,
                   ROWS + ((E("Pos", Q if i % 2 else P),),), 3, 2) for i in range(8))
    prover = Worker(worker, ROOT / "examples/atp/itp/relay_connection.metta", "bridge:parallel",
                    language="petta", num_threads=n, import_mode="relative")
    try:
        replies = prover.call(jobs)
        start = time.perf_counter()
        repeated = prover.call(jobs)
        elapsed = time.perf_counter() - start
        require(sorted(map(encode, replies)) == sorted(map(encode, repeated)), repeated)
        for item in replies:
            head(item, "Draft")
        indexed = {item[2]: item for item in replies}
        require(len(indexed) == len(replies) == len(jobs), replies)
        result = tuple(indexed[job[1]] for job in jobs)
        print(f"{n} workers: {len(result)} warm searches in {elapsed:.4f} s")
        return result
    finally:
        prover.close()


def exercise(binary, worker, directory):
    drafts = parallel(worker, 1)
    for n in (2, 4, 8):
        other = parallel(worker, n)
        require(encode(other) == encode(drafts), other)

    key = S("session")
    ids = (S("manual"), S("alpha"), S("beta"))
    revision = S("first")
    wrong = E("Request", S("r1"), *TASK[2:])
    with Workspace(binary, worker, directory) as ws:
        head(ws.invite(key, TASK), "KnowledgeCommittedV1")
        head(ws.propose(key, ids[1], drafts[0]), "KnowledgeCommittedV1")
        head(ws.inspect(key, ids), "Awaiting")
        head(ws.propose(key, ids[0], HUMAN), "KnowledgeCommittedV1")
        head(ws.propose(key, ids[2], drafts[1]), "KnowledgeCommittedV1")
        head(ws.propose(key, ids[2], drafts[1]), "KnowledgeReplayedV1")
        head(ws.propose(key, ids[2], drafts[0]), "KnowledgeRefusedV1")
        packet = ws.inspect(key, ids)
        head(packet, "Packet")
        require(encode(packet[2]) == encode((HUMAN, drafts[0], drafts[1])), packet)
        require(recheck(binary, TASK, packet), packet)
        require(not recheck(binary, wrong, packet), wrong)
        require(not recheck(binary, TASK, E("Packet", TASK, (HUMAN, drafts[0]))), "missing")
        bad = E("Draft", TASK, S("bad"), (E("Fill", S("right"), E("Connection", 3, (E("Extend", 1),))),))
        forged = E("Packet", TASK, (HUMAN, drafts[0], bad))
        require(ws.publish(key, ids, revision, TASK, forged) == S("Refused"), forged)
        require(ws.history(key, revision) == S("KbAbsent"), "forgery became visible")
        # A valid proof with a different provenance is a different proposed edit.
        changed = E("Packet", TASK, (HUMAN, drafts[2], drafts[1]))
        require(recheck(binary, TASK, changed), changed)
        require(ws.publish(key, ids, revision, TASK, changed) == S("Stale"), changed)
        head(ws.propose(key, S("unrelated"), drafts[4]), "KnowledgeCommittedV1")
        # Lose the result and restart the entire owner before recovery.
        ws.publish(key, ids, revision, TASK, packet)
    with Workspace(binary, worker, directory) as ws:
        head(ws.resolve(key, ids, revision, packet), "KnowledgeResolvedV1")
        head(ws.publish(key, ids, revision, TASK, packet), "KnowledgeReplayedV1")
        saved = ws.history(key, revision)
        head(saved, "KbFact")
        require(recheck(binary, TASK, saved[3][1]), saved)
        rival = Worker(worker, ROOT / "tests/relay/refinement_race.metta", "race:try",
                       language="petta", import_mode="relative")
        try:
            def race(op, rev):
                result = rival.call(E("Race", str(directory), op, ids, S(rev), ws.byte_budget))
                head(result, "Attempts")
                head(result[1], "KnowledgeCommittedV1")
                return result[2]

            head(race(E("Propose", key, S("elsewhere"), drafts[5]), "other"),
                 "KnowledgeCommittedV1")
            lost = race(E("Withdraw", key), "raced")
            require(lost == E("StoreRefused", S("conflict")), lost)
            require(ws.history(key, S("raced")) == S("KbAbsent"), "stale snapshot published")
        finally:
            rival.close()
        head(ws.withdraw(key), "KnowledgeReplayedV1")
        require(ws.inspect(key, ids) == S("Withdrawn"), "stale permission")
        require(ws.publish(key, ids, S("late"), TASK, packet) == S("Withdrawn"), "late publication")
        require(ws.history(key, S("late")) == S("KbAbsent"), "late revision appeared")
        head(ws.resolve(key, ids, revision, packet), "KnowledgeResolvedV1")
    for value in (S("bad)"), S("$free"), "text", 1.5, True):
        try:
            ground(value)
        except ValueError:
            continue
        raise AssertionError(value)
    print("PASS parallel connection, mixed-author replay, collisions, recovery and withdrawal")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--worker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        exercise(args.binary.resolve(), args.worker.resolve(), work)

