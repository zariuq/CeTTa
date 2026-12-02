"""Generate a prefix and a chain of separately checked theorem extensions."""

import json
import re
import subprocess


def write_program(path, bindings, result):
    for variable, call in reversed(bindings):
        result = f"(let {variable} {call} {result})"
    path.write_text("!(import! &self lib_lean)\n!" + result + "\n")
    return path


def repeated(directory, count):
    def write(stem, rows):
        file = directory / (stem + ".ndjson")
        meta = {"format": {"version": "3.1.0"}, "exporter": {"name": "lean4export", "version": "3.1.0"}}
        file.write_text("".join(json.dumps(row, separators=(",", ":")) + "\n" for row in [{"meta": meta}, *rows]))
        return json.dumps(str(file))

    def names(*texts):
        return [{"in": i, "str": {"pre": 0, "str": text}} for i, text in enumerate(texts, 1)]

    def const(ie, name):
        return {"ie": ie, "const": {"name": name, "us": []}}

    def ax(name, expr):
        return {"axiom": {"name": name, "levelParams": [], "isUnsafe": False, "type": expr}}

    prefix = write("prefix", names("P", "h") + [{"ie": 0, "sort": 0}, const(1, 1), ax(1, 0), ax(2, 1)])
    sequence = names("P","h") + [{"ie":0,"sort":0}, const(1,1), ax(1,0), ax(2,1)]
    last = "h"
    bindings = [("$env", f'(lean:environment {prefix} open)')]
    for i in range(count):
        new = f"proof{i}"
        rows = names("P", last, new) + [const(0, 1), const(1, 2),
            {"thm": {"all": [3], "name": 3, "levelParams": [], "type": 0, "value": 1}}]
        fragment = write(new, rows)
        bindings.append((f"$r{i}", f"(lean:add $env {fragment})"))
        sequence.extend([{"in": i+3, "str": {"pre": 0,"str": new}}, const(i+2,i+2),
                         {"thm": {"all": [i+3], "name": i+3, "levelParams": [], "type": 1, "value": i+2}}])
        last = new
    result = "(Loads " + " ".join(v for v, _ in bindings[1:]) + f' (lean:name (lean:theorem $env "{last}")) (lean:stats $env))'
    write("sequence", sequence)
    write("invalid-extension", names("P", "badExtension") + [const(0, 1),
          {"thm": {"all": [2], "name": 2, "levelParams": [], "type": 0, "value": 0}}])
    return write_program(directory / "repeated.metta", bindings, result)


def check_recovery(binary, directory, count, cwd, env):
    def file(stem):
        return json.dumps(str(directory / (stem + ".ndjson")))

    def observe(stem, bindings, result):
        path = write_program(directory / (stem + ".metta"), bindings, result)
        return subprocess.run([binary, "--lang", "petta", path], cwd=cwd, env=env,
                              text=True, capture_output=True, check=True)

    prefix = [("$env", f"(lean:environment {file('prefix')} open)")]
    for i in range(count - 1):
        prefix.append((f"$r{i}", f"(lean:add $env {file(f'proof{i}')})"))
    warm = "(Warm " + " ".join(variable for variable, _ in prefix[1:]) + ")"
    target = f"proof{count - 1}"
    earlier = f"proof{count - 2}" if count > 1 else "h"
    append = f"(lean:add $env {file(target)})"
    reference = observe("measure-publication", prefix + [
        ("$before", "(lean:stats $env)"), ("$added", append), ("$after", "(lean:stats $env)")],
        f"(Measure {warm} $before $added $after)")
    totals = [int(n) for n in re.findall(r"\(Steps (\d+)\)", reference.stdout)]
    if len(totals) != 2 or f'(Accepted "{target}")' not in reference.stdout:
        raise ValueError(f"could not measure publication of {target}: {reference.stdout[-500:]}")
    cost = totals[1] - totals[0]
    if cost < 2:
        raise ValueError(f"no firing before publication of {target}")
    trial = observe("recover-publication", prefix + [
        ("$cut", f"(lean:budget $env {cost - 1})"), ("$attempt", append),
        ("$prefix", f'(lean:name (lean:theorem $env "{earlier}"))'),
        ("$absent", f'(lean:theorem $env "{target}")'), ("$resume", "(lean:budget $env 100000)"),
        ("$invalid", f"(lean:add $env {file('invalid-extension')})"),
        ("$exact", f"(lean:budget $env {cost})"), ("$retry", append),
        ("$published", f'(lean:name (lean:theorem $env "{target}"))')],
        f"(Recovered {warm} (Boundary $attempt) (Prefix $prefix) (Absent $absent) "
        "(Intervening $invalid) (Retry $retry) (Published $published) (lean:stats $env))")
    clauses = (f'(Boundary (Declined "{target}"', f'(Prefix "{earlier}")',
               f'(Absent (Refused "{target}" "declaration not found in theory"))',
               '(Intervening (Refused "badExtension"', f'(Published "{target}")')
    accepted = re.findall(r'\(Accepted "(proof\d+)"\)', trial.stdout)
    if accepted != [f"proof{i}" for i in range(count)] or not all(c in trial.stdout for c in clauses):
        raise ValueError(f"failed to recover the declaration prefix: {trial.stdout[-1200:]}")
    samples = []
    for line in trial.stderr.splitlines():
        if line.startswith(("(TransformPool ", "(LeanTermCopies ")):
            samples.append({k: int(v) for k, v in re.findall(r"([a-z-]+)=(\d+)", line)})
    return {"prefix": earlier, "published": target, "interruption_budget": cost - 1,
            "publication_firings": cost, "pool_and_copy_samples": samples}
