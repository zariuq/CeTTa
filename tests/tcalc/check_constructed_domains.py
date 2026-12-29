#!/usr/bin/env python3
"""Exercise scoped domains, including the witnesses hidden in a support test."""

import argparse
import json
from pathlib import Path
import subprocess

from check_scoped_hypotheses import ask
from test_gslt_diagnostics import invoke
from transform_program import check_program, trees


SOURCE = """
Module ScopedWitness {
  Theory Base() {
    Inductives {
      Nat parameters () indices () : Type {
        Zero () : Nat;
        Succ (n : Nat) : Nat;
      }
      Ticket parameters () indices (n : Nat) : Type {
        Tag (n : Nat) : Ticket n;
      }
    }
    Types { Test; Void; }
    Terms {
      Probe . n:Nat |- "probe" n : Test;
      Pair . u:Nat, v:Nat |- "pair" u v : Test;
      Ok . |- "ok" : Test;
    }
  }
  Theory Subject() {
    Base()
    Rewrites {
       Hit[n : Nat, t : Ticket n] : if a # t then "Probe"(n) ~> "Ok"();
    }
  }
  Theory Empty() {
    Base()
    Rewrites {
      Miss[n : Nat, t : Void] : if a # t then "Probe"(n) ~> "Ok"();
    }
  }
  Theory Law() {
    Base()
    Equations {
       Shift[n : Nat, t : Ticket n] : if a # t then "Probe"(n) = "Pair"(n,n);
    }
  }
  Theory Duplicate() {
    Base()
    Rewrites {
       Fault[n : Nat, n : Ticket n] : "Probe"(n) ~> "Ok"();
    }
  }
  Theory Mention() {
    Base()
    Rewrites {
       Hit[n : Nat, t : Ticket n] : if a # "Tag"(n) then "Probe"(n) ~> "Ok"();
    }
  }
  Theory Section() {
    Base()
    Rewrites {
       Hit[n : Nat, f : [i : Nat] Ticket i] : if a # ?f[n] then "Probe"(n) ~> "Ok"();
    }
  }
  Theory Carriers() {
    Types { Item; }
    Terms { L . |- "left" : Item; R . |- "right" : Item; }
    Judgments {
      bag() -> (HashBag(Item));
      members() -> (HashSet(Item));
      sequence() -> (Vec(Item));
    }
    Inferences {
      Many . xs:HashBag(Item) |- bag(xs);
      Unique . xs:HashSet(Item) |- members(xs);
      Ordered . xs:Vec(Item) |- sequence(xs);
    }
  }
  theory Subject()
}
"""


def compile_all(binary, work, host):
    module = work / "ScopedWitness.module"
    module.write_text(SOURCE)
    commands = ['!(import! &self "lib/tcalc_gslt_transform.metta")', '!(import! &self fs)']
    files = {}
    for page in ("Subject", "Mention", "Empty", "Law", "Section", "Carriers", "TestedVoid", "TestedRest"):
        source = Path(__file__).with_name("member_values.module") if page.startswith("Tested") else module
        dest = files[page] = work / f"{host}-{page}.tcalc"
        dest.unlink(missing_ok=True)
        commands.append(f'''!(println! (case (gslt:compile-transform {json.dumps(str(source))} "{page}" LNil)
          (((Compiled $rules $n $text) (let () (fs:write {json.dumps(str(dest))} $text) (+ $rules $n)))
           ($bad $bad))))''')
    commands.append(f'!(println! (gslt:compile-transform {json.dumps(str(module))} "Duplicate" LNil))')
    lines = invoke(binary, "--lang", host, "--profile", "extended", "--no-results",
                   "-e", "\n".join(commands)).splitlines()
    assert len(lines) == len(files) + 1 and all(n.isdecimal() for n in lines[:-1]), (host, lines)
    assert lines[-1] == '(gslt:invalid "a telescope has distinct names" "n")', lines[-1]
    result = {page: dest.read_text() for page, dest in files.items()}
    for page, program in result.items():
        check_program(program, module, page)
    return result


def choose(runner, program, question, *, order="shortest"):
    def execute(options, extra=""):
        p = subprocess.run([runner, options, "/dev/stdin"], text=True, timeout=15, capture_output=True,
                           input=program + "\n" + question + "\n" + extra)
        assert not p.returncode and not p.stderr, (question, p.stderr)
        return p.stdout.splitlines()

    result = execute(f"{order}=answer,budget=30000,record=steps")
    assert len(result) == 4, (question, result)
    _, answer, word, summary = result
    assert answer == "(selected (answer ok))" and word.startswith("(steps "), (question, answer, word)
    assert summary.startswith("(explored "), summary
    _, hit, read, _ = execute("first=answer,budget=30000,replay=steps", word)
    assert hit == answer and read == "(checked steps)", (question, hit, read)


def controls(runner, programs):
    # The only witness in the fiber at n contains n. Using a fresh
    # stand-in of that type would incorrectly admit the a case.
    for n in ['("Zero")', '("Succ" ("Zero"))', '((Free "Nat") "a")', '((Free "Nat") "b")']:
        allowed = n != '((Free "Nat") "a")'
        src = f'("Probe" {n})'
        dest = f'("Pair" {n} {n})'
        for page in ("Subject", "Section", "Mention", "Empty"):
            q = f'(focus "Test" (e. {src}) (r. (@ (answer (@apply r unit)))))'
            actual = ask(runner, programs[page], q)
            assert actual == (trees('("Ok")') if allowed and page != "Empty" else []), (page, n, actual)
        for x, y in ((src, dest), (dest, src)):
            q = f'(exchange (e. "Test") (e. {x}) (r. (@ (answer (@apply r unit)))))'
            assert ask(runner, programs["Law"], q) == (trees(y) if allowed else []), q

    for head, kind in (("bag", "HashBag"), ("members", "HashSet"), ("sequence", "Vec")):
        for fields in ('', '("L")', '("L") ("R")', '("R") ("L")', '("L") ("L")'):
            q = f'(goal ({head} (({kind} "Item") {fields})) (@ (answer ok)))'
            choose(runner, programs["Carriers"], q)
    # Private witnesses belong to individual visits. The empty
    # collection has no obligation to exhibit a member of Void.
    empty = '(focus "T" (e. ("Bag")) (r. (@ (answer ok))))'
    nonempty = empty.replace('("Bag")', '("Bag" ("A"))')
    assert ask(runner, programs["TestedVoid"], empty) == ["ok"]
    assert ask(runner, programs["TestedVoid"], nonempty) == []
    # The empty tail suffices here. Its element type has recursive
    # constructors, so check the first choice without exploring all ties.
    choose(runner, programs["TestedRest"], nonempty, order="first")
    # No join key below @rest can predict the sorted physical position.
    # This applies to every named carrier, including outside a binder.
    nested = ('(step one) (native-binder lam) (collection "Bag" bag (rest (HashBag "T"))) '
              '(transform inner (take (read "key" ("Bag" $part (@rest $tail)))) '
              '(make (answer (pair $part $tail))))')
    values = ask(runner, nested, '(read "key" ("Bag" ("A") ("B")))')
    assert sorted(values) == sorted(trees('(pair ("A") ((HashBag "T") ("B"))) '
                                         '(pair ("B") ((HashBag "T") ("A")))')), values
    assert ask(runner, nested, '(read "other" ("Bag" ("A")))') == []


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for role in ("host", "runner", "work"):
        parser.add_argument(role, type=Path)
    opt = parser.parse_args()
    work = opt.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    programs = compile_all(opt.host.resolve(), work, "petta")
    assert programs == compile_all(opt.host.resolve(), work, "he")
    controls(opt.runner.resolve(), programs)
    print("Both hosts agree on indexed tests, dependent functions, typed collections and local remainders.")
