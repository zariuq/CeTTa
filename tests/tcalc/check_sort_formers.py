"""Test the sort and term actions of inductive families together."""

import json

from guest_derivations import execute


def collection_indices(binary):
    """Use a type both as a term argument and as an element sort."""
    for kind in ("HashBag", "HashSet", "Vec"):
        program = f'''(step one)
(native-binder lam)
(result-sort "T" "Sort")
(result-sort "U" "Sort")
(result-sort "Ans" "Sort")
(result-sort {kind} "Sort")
(congruence {kind} 0 "Sort")
(result-sort "A" "T")
(result-sort "Done" "Ans")
(telescope "Inspect" (Pi "Sort" (X. (Pi ({kind} X) (xs. (result ("Ans")))))))
(rewrite "Run" (at "Ans" ("Inspect" ("T") (({kind} "T") ("A") (@rest $xs))) ~> ("Done")))
'''
        def ask(sort):
            return f'(prove "Ans" ("Inspect" ("{sort}") (({kind} "T") ("A"))) ~> ("Done"))'
        witness, result = execute(binary, program, ask("T"), 30000)
        assert result.startswith("(proof proved "), (kind, result)
        [checked] = execute(binary, program, ask("T")[:-1] + f" {witness})", 30000)
        assert checked.startswith("(proof checked "), (kind, checked)
        [wrong] = execute(binary, program, ask("U"), 30000)
        assert wrong.startswith("(proof refused "), (kind, wrong)


def check_formers(binary, work, driver, replay):
    collection_indices(binary)
    source = work / "SortFormers.module"
    source.write_text('''Module SortFormers {
  Theory Source() {
    Inductives {
      Nat parameters () indices () : Type {
        Zero () : Nat;
        Succ (n : Nat) : Nat;
      }
      Box parameters (A : Type) indices () : Type { Put (value : A) : Box A; }
      Vec parameters () indices (n : Nat) : Type {
        Nil () : Vec Zero;
        More (n : Nat, xs : Vec n) : Vec (Succ n);
      }
    }
    Judgments { any[A : Type, v : Box A]; }
    Inferences { Any[A : Type, v : Box A] |- any(A, v); }
  }
  Theory Target() {
    Inductives {
      Num parameters () indices () : Type { O () : Num; N (n : Num) : Num; }
      Bit parameters () indices () : Type { I () : Bit; }
      Box parameters (A : Type) indices () : Type { Put (value : A) : Box A; }
      Row parameters () indices (n : Num) : Type {
        Null () : Row O;
        Next (n : Num, xs : Row n) : Row (N n);
      }
    }
    Judgments { any[A : Type, v : Box A]; }
    Inferences { Any[A : Type, v : Box A] |- any(A, v); }
  }
  Theory Builtin() {
    Types { Elem; }
    Terms { Atom . |- "atom" : Elem; }
    Operations { First (xs : Vec Elem) : Elem; }
    Judgments { seen[xs : Vec Elem]; }
    Inferences { Used[xs : Vec Elem] |- seen(xs); }
  }
  Theory Indexed() {
    Types { BoxP(X); }
    Inductives {
      Nat parameters () indices () : Type { Zero () : Nat; Succ (n : Nat) : Nat; }
      Tag parameters () indices (n : Nat) : Type { Make (n : Nat) : Tag n; }
    }
    Terms {
      Pred . n:Nat |- "pred" n : Nat;
      MkP[X] . x:X |- "mkp" x : BoxP(X);
      UnP[X] . b:BoxP(X) |- "unp" b : X;
    }
    Rewrites {
      PredSucc . n:Nat |- "Pred"("Succ"(n)) ~> n;
      Beta[X] . x:X |- "UnP"("MkP"(x)) ~> x;
    }
  }
  theory Source()
}
''')
    evaluate = driver(binary, work, source)

    def image(extra=""):
        return (r'(interpret (sorts ("Nat" "Num") ("Vec" "Row")) '
                r'(operators ("Zero" "\"O\"()") ("Succ" "\"N\"(n)") '
                r'("Nil" "\"Null\"()") ("More" "\"Next\"(n,xs)") ' + extra + ') (judgments))')

    implicit = image()
    explicit = image(r'("Nat" "\"Num\"()") ("Vec" "\"Row\"(n)")')
    conflict = image(r'("Nat" "\"Bit\"()")')
    a, b, bad = evaluate("former-actions", *(
        f'(am:status steps "Source" "Target" {action})' for action in (implicit, explicit, conflict)))
    assert a == b == "(checked steps)", (a, b)
    assert bad == '(gslt:invalid "a sort constructor image must agree with the sort map" "Nat")', bad
    claim = '(any ("Nat") ("Put" ("Nat") ("Zero")))'
    expected = '(Ok (any (arguments ("Num") ("Put" ("Num") ("O"))) arguments))'
    for i, action in enumerate((implicit, explicit)):
        checked, _ = replay(evaluate, f"former-{i}", "Source", "Target", action, claim,
                            ('("Put" ("Num")', '("Put" ("Bit")'))
        assert checked == expected, checked

    def ask(theory, goal):
        return (f'(let (Compiled $n $m $prog) (gslt:compile-inferences {json.dumps(str(source))} "{theory}" LNil) '
                f'(gslt:run-stage-goal $prog {goal} "budget=40000"))')

    def at(index):
        sort = f'("Tag_" {index})'
        value = '("Make" ("Zero"))'
        return ask("Indexed", f'(prove {sort} ("UnP" {sort} ("MkP" {sort} {value})) ~> {value})')

    seen, pred, right, crossed = evaluate("former-index",
        ask("Builtin", '(derive seen ((Vec "Elem") ("Atom")))'),
        ask("Indexed", '(prove "Nat_" ("Pred" ("Succ" ("Zero"))) ~> ("Zero"))'),
        at('("Zero")'), at('("Succ" ("Zero"))'))
    assert '(queried seen answered)' in seen, seen
    assert '(proof proved ' in pred and '(proof proved ' in right, (pred, right)
    assert '(proof refused ' in crossed, crossed
    print("Inductive type names follow the sort map. Indexed and structural Vec coexist.")
