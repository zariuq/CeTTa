"""Black-box inventory of ISO 13211-1 with corrigenda 1–3 and of 13211-3.

Every numbered provision has a case in iso_core.pl or iso_grammars.pl. Exercise reserved predicate indicators, arithmetic values, environment
and error classes independently of CeTTa's dispatch tables. See also
https://www.complang.tuwien.ac.at/ulrich/iso-prolog/prologue
"""
import math
from pathlib import Path
import re
import subprocess
import sys
import tempfile

exe = Path(sys.argv[1]).resolve()

# The subclauses that say what a text means or what a goal does. The others
# hold definitions, the notation, the models of execution and the headings.
provisions = {
    "iso_core.pl": """
        6.2.1.1-2 6.2.2 6.3.1.1-3 6.3.2 6.3.3 6.3.4.1-4 6.3.5-7
        6.4.1 6.4.2 6.4.2.1 6.4.3-8 6.5.1-5 6.6
        7.1.1-5 7.1.6.1 7.1.6.3-6 7.2 7.3.1-4 7.4.2.1-9 7.4.3 7.5.1-4 7.6.1-4 7.7.4-12
        7.8.1-10 7.9.1-2 7.10.1 7.10.2.1-6 7.10.2.8-9 7.10.2.11-13 7.10.3-5 7.11.1-2 7.12.1-2
        8.2.1-4 8.3.1-11 8.4.1-4 8.5.1-5 8.6.1 8.7.1 8.8.1-2 8.9.1-5 8.10.1-3 8.11.1-9
        8.12.1-3 8.13.1-3 8.14.1-6 8.15.1-5 8.16.1-8 8.17.1-4 9.1.1-7 9.3.1-15 9.4.1-6""",
    # The numbers of the edition of 2025.
    "iso_grammars.pl": """
        5.5.13 6.2.1 7.4.2 7.4.4 7.5.1 7.13.1-6 7.14.1-12 8.18.1.1
        8.18.1.3a 8.18.1.3b 8.18.1.3c 8.18.1.3d 8.18.1.3e 8.18.1.3f 8.18.1.3g 8.18.1.3h""",
}

# The two uses of ;/2 share one indicator.
indicators = {
    "7.8": "true/0 fail/0 !/0 call/1 ,/2 ;/2 ->/2 catch/3 throw/1",
    "8.2": r"=/2 unify_with_occurs_check/2 \=/2 subsumes_term/2",
    "8.3": ("var/1 atom/1 integer/1 float/1 atomic/1 compound/1 nonvar/1 number/1 "
            "callable/1 ground/1 acyclic_term/1"),
    "8.4": r"@=</2 ==/2 \==/2 @</2 @>/2 @>=/2 compare/3 sort/2 keysort/2",
    "8.5": "functor/3 arg/3 =../2 copy_term/2 term_variables/2",
    "8.6": "is/2",
    "8.7": r"=:=/2 =\=/2 </2 =</2 >/2 >=/2",
    "8.8": "clause/2 current_predicate/1",
    "8.9": "asserta/1 assertz/1 retract/1 abolish/1 retractall/1",
    "8.10": "findall/3 bagof/3 setof/3",
    "8.11": ("current_input/1 current_output/1 set_input/1 set_output/1 open/3 open/4 "
             "close/1 close/2 flush_output/0 flush_output/1 stream_property/2 "
             "at_end_of_stream/0 at_end_of_stream/1 set_stream_position/2"),
    "8.12": ("get_char/1 get_char/2 get_code/1 get_code/2 peek_char/1 peek_char/2 "
             "peek_code/1 peek_code/2 put_char/1 put_char/2 put_code/1 put_code/2 nl/0 nl/1"),
    "8.13": "get_byte/1 get_byte/2 peek_byte/1 peek_byte/2 put_byte/1 put_byte/2",
    "8.14": ("read_term/2 read_term/3 read/1 read/2 write_term/2 write_term/3 write/1 "
             "write/2 writeq/1 writeq/2 write_canonical/1 write_canonical/2 op/3 "
             "current_op/3 char_conversion/2 current_char_conversion/2"),
    "8.15": r"\+/1 once/1 repeat/0 call/2 call/3 call/4 call/5 call/6 call/7 call/8 false/0",
    "8.16": ("atom_length/2 atom_concat/3 sub_atom/5 atom_chars/2 atom_codes/2 char_code/2 "
             "number_chars/2 number_codes/2"),
    "8.17": "set_prolog_flag/2 current_prolog_flag/2 halt/0 halt/1",
}

arithmetic = {
    "3+2": 5, "3-2": 1, "3*2": 6, "-3//2": -1, "3/2": 1.5, "-3 rem 2": -1,
    "-3 mod 2": 1, "-(3)": -3, "abs(-3)": 3, "sign(-3)": -1,
    "float_integer_part(-1.25)": -1.0, "float_fractional_part(-1.25)": -0.25,
    "float(5)": 5.0, "floor(-1.25)": -2, "truncate(-1.25)": -1, "round(-1.75)": -2,
    "ceiling(1.25)": 2, "+(2)": 2, "-3 div 2": -2, "3**2": 9.0,
    "sin(1)": math.sin(1), "cos(1)": math.cos(1), "atan(1)": math.atan(1),
    "exp(1)": math.e, "log(2)": math.log(2), "sqrt(3)": math.sqrt(3),
    "max(2,3)": 3, "min(2,3)": 2, "3^2": 9, "asin(1)": math.pi/2, "acos(0)": math.pi/2,
    "atan2(3,2)": math.atan2(3,2), "tan(1)": math.tan(1), "pi": math.pi,
    "7>>1": 3, "4<<1": 8, r"3/\2": 2, r"3\/2": 3, r"\(1)": -2, "xor(3,2)": 1,
}

errors = {
    "instantiation_error": "call(_)",
    "type_error(compound,x)": "arg(1,x,_)",
    "domain_error(not_less_than_zero,-1)": "arg(-1,f(a),_)",
    "existence_error(procedure,missing/0)": "missing",
    "permission_error(modify,static_procedure,true/0)": "assertz(true)",
    "representation_error(character_code)": "char_code(_,-1)",
    "evaluation_error(zero_divisor)": "_ is 1/0",
    "representation_error(cyclic_term)": "G=(true,G),call(G)",
    "syntax_error(_)": "number_chars(_,[a])",
    "uninstantiation_error(taken)": "open('input',read,taken)",
}


def run(query, status=0):
    p = subprocess.run([exe, "--lang", "prolog", "--profile", "iso-strict", "--query", query],
                       input="", capture_output=True, timeout=10, text=True)
    if p.returncode != status:
        raise AssertionError((query, p.returncode, p.stdout, p.stderr))
    return p


def numbered(clauses):
    for clause in clauses.split():
        first, _, last = clause.partition("-")
        stem, _, number = first.rpartition(".")
        if last:
            yield from (f"{stem}.{n}" for n in range(int(number), int(last) + 1))
        else:
            yield first


def check_provisions():
    """The programs report the provisions whose cases have run. These are all."""
    for file, clauses in provisions.items():
        wanted = set(numbered(clauses))
        for profile in ("iso", "iso-strict") if file == "iso_core.pl" else ("iso",):
            with tempfile.TemporaryDirectory() as work:
                p = subprocess.run([exe, "--lang", "prolog", "--profile", profile,
                                    Path(__file__).resolve().with_name(file)], input="",
                                   cwd=work, capture_output=True, timeout=30, text=True)
            report = re.fullmatch(r"PASS: ([1-9]\d*) cases of [^\n]+\n([^\n]+)\n", p.stdout)
            if p.returncode or p.stderr or not report or int(report[1]) < len(wanted):
                raise AssertionError((file, profile, p.returncode, p.stdout, p.stderr))
            ran = set(report[2].split())
            if ran != wanted:
                raise AssertionError((file, "without a case", wanted - ran, "unknown", ran - wanted))
            print(f"PASS: {report[1]} cases, all {len(wanted)} provisions of {file} in {profile}")


def check_dispatch():
    # A missing leaf must not pass simply because its name is reserved.
    # Free arguments can cause a normal failure or an argument exception.
    seen = set()
    for section, group in indicators.items():
        for indicator in group.split():
            assert indicator not in seen, (section, indicator)
            seen.add(indicator)
            name, arity = indicator.split("/")
            name = name.replace("\\", "\\\\")
            run(f"functor(G,'{name}',{arity}),"
                "catch((assertz(G),fail),error(permission_error(modify,static_procedure,_),_),true),"
                r"catch((once(G)->true;true),E,E\=error(existence_error(procedure,_),_)),halt.")
    print(f"PASS: {len(seen)} control and predicate indicators")


def check_arithmetic():
    for expression, expected in arithmetic.items():
        kind = "integer" if isinstance(expected, int) else "float"
        raw = run(f"X is {expression},{kind}(X),write(X),halt.").stdout
        if not math.isclose(float(raw), expected, rel_tol=1e-14):
            raise AssertionError((expression, raw, expected))
    print(f"PASS: {len(arithmetic)} arithmetic functions")


def check_stream_errors():
    # ISO 7.10.2.5, 8.11–8.14. Vary one condition at a time and check
    # the culprit, including the distinction between an alias and a handle.
    checks = []
    count = 0

    def reject(goal, formal):
        nonlocal count
        count += 1
        checks.append(f"(catch((({goal}),fail),error({formal},_),true) -> true"
                      f" ; writeq(user_error,expected({goal},{formal})),fail)")

    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        (root / "empty").touch()
        path = root.as_posix().replace("'", "''")
        setup = (f"open('{path}/empty',read,I,[alias(tin)]),"
                 f"open('{path}/empty',read,B,[type(binary),alias(bin)]),"
                 f"open('{path}/out',write,O,[alias(tout)]),"
                 f"open('{path}/bytes',write,W,[type(binary),alias(bout)]),"
                 f"open('{path}/empty',read,D),close(D),")
        text_in = "get_char(_) get_code(_) peek_char(_) peek_code(_) read(_) read_term(_,[])"
        text_out = "put_char(a) put_code(65) write(a) writeq(a) write_canonical(a) write_term(a,[]) nl"
        for direction, kind, wrong, alias, opposite, calls in [
            ("input", "binary", "B", "bin", "O", text_in),
            ("output", "binary", "W", "bout", "I", text_out),
            ("input", "text", "I", "tin", "W", "get_byte(_) peek_byte(_)"),
            ("output", "text", "O", "tout", "B", "put_byte(65)"),
        ]:
            checks.append(f"set_{direction}({wrong})")
            for implicit in calls.split():
                name, _, args = implicit.partition("(")
                explicit = name + "({}" + ("," + args if args else ")")
                reject(explicit.format("_"), "instantiation_error")
                reject(explicit.format("42"), "domain_error(stream_or_alias,42)")
                reject(explicit.format("D"), "existence_error(stream,D)")
                reject(explicit.format("gone"), "existence_error(stream,gone)")
                reject(explicit.format(opposite), f"permission_error({direction},stream,{opposite})")
                for ref in (alias, wrong):
                    reject(explicit.format(ref), f"permission_error({direction},{kind}_stream,{ref})")
                reject(implicit, f"permission_error({direction},{kind}_stream,current_{direction}_stream)")
        checks += ["set_input(I)", "set_output(O)", "get_char(I,end_of_file)", "get_byte(B,-1)"]
        for stream, calls in [("I",text_in), ("B","get_byte(_) peek_byte(_)")]:
            for implicit in calls.split():
                call = implicit.replace("(", f"({stream},", 1)
                reject(call, f"permission_error(input,past_end_of_stream,{stream})")
        for fmt, kind in [(f"open('{path}/empty',read,_,{{}})", "stream"),
                          ("close(O,{})", "close"), ("read_term(user_input,_,{})", "read"),
                          ("write_term(O,term,{})", "write")]:
            for opt in ("_", "[_]", "[_|_]"):
                reject(fmt.format(opt), "instantiation_error")
            reject(fmt.format("bad"), "type_error(list,bad)")
            reject(fmt.format("[bad]"), f"domain_error({kind}_option,bad)")
        run(setup + ",".join(checks) + ",close(B),close(I),close(W),close(O),halt.")
    print(f"PASS: {count} stream and option errors")


def check_exceptions():
    count = 0

    def check(formal, *goals):
        nonlocal count
        for goal in goals:
            # Only the expected catcher can signal success, even for halt/1.
            run(f"catch((({goal}),fail),error({formal},_),halt(42)).", 42)
            count += 1

    # 7.8, 8.15. Controls and meta-calls, including every extra argument count.
    inst = "instantiation_error"
    check(inst, "call(_)", "throw(_)", r"\+ _", "once(_)", "catch(_,a,true)", "catch(throw(a),a,_)")
    check(
        "type_error(callable,1)",
        "call(1)",
        r"\+ 1",
        "once(1)",
        "catch(1,a,true)",
        "catch(throw(a),a,1)",
    )
    for n in range(1, 8):
        args = ",a" * n
        check(inst, "call(_" + args + ")")
        check("type_error(callable,1)", "call(1" + args + ")")
    check("type_error(callable,(a,1))", "call(',',a,1)", "call((a,1))")

    # 8.4–8.5. Ordering and term operations.
    check("type_error(atom,1)", "compare(1,a,b)")
    check("domain_error(order,z)", "compare(z,a,b)")
    check(inst, "keysort([_],_)", "keysort([a-b|_],_)", "sort([a|_],_)")
    check("type_error(pair,b)", "keysort([a-b,b],_)", "keysort([],[b])")
    check(
        "type_error(list,b)",
        "sort(b,_)",
        "sort([],b)",
        "keysort(b,_)",
        "keysort([],b)",
        "term_variables(a,b)",
        "a=..b",
        "_=..b",
    )
    check(
        inst,
        "functor(_,_,0)",
        "functor(_,x,_)",
        "arg(_,p(a),_)",
        "arg(1,_,_)",
        "_=..[_]",
        "_=..[a|_]",
    )
    check("type_error(atomic,p(1))", "functor(_,p(1),0)", "_=..[p(1)]", "a=..[p(1)]")
    check("type_error(atom,3)", "functor(_,3,1)", "_=..[3,a]", "a=..[3,a]")
    check("type_error(integer,x)", "functor(_,a,x)", "arg(x,p(a),_)")
    check("domain_error(not_less_than_zero,-1)", "functor(_,a,-1)", "arg(-1,p(a),_)")
    check("type_error(compound,1)", "arg(1,1,_)")
    check("domain_error(non_empty_list,[])", "_=..[]")

    # 8.6–8.7. Evaluation of each operand.
    for op in ["is", "<", ">", "=<", ">=", "=:=", r"=\="]:
        check(inst, f"_ {op} _")
        check("type_error(evaluable,bogus/1)", f"1 {op} bogus(2)")
        check("evaluation_error(zero_divisor)", f"1 {op} 1/0")
        if op != "is":
            check("type_error(evaluable,bogus/1)", f"bogus(2) {op} 1")

    # 8.8–8.10. Database operations and solution collection.
    check(inst, "clause(_,_)", "abolish(_)", "abolish(_/1)", "abolish(x/_)")
    check("type_error(callable,2)", "clause(2,_)", "clause(z,2)")
    check("permission_error(access,private_procedure,true/0)", "clause(true,_)")
    check("type_error(predicate_indicator,x)", "current_predicate(x)", "abolish(x)")
    check("type_error(atom,1)", "abolish(1/1)")
    check("type_error(integer,x)", "abolish(f/x)")
    check("domain_error(not_less_than_zero,-1)", "abolish(x/(-1))")
    for op in ("asserta", "assertz", "retract", "retractall"):
        check(inst, op + "(_)")
        check("type_error(callable,2)", op + "(2)")
        check("permission_error(modify,static_procedure,true/0)", op + "(true)")
        if op != "retractall":
            check(inst, op + "((_:-a))")
            check("type_error(callable,2)", op + "((2:-a))")
        if op.startswith("assert"):
            check("type_error(callable,2)", op + "((a:-2))")
    check("permission_error(modify,static_procedure,true/0)", "abolish(true/0)")
    for op in ("findall", "bagof", "setof"):
        check(inst, op + "(x,_,_)")
        check("type_error(callable,3)", op + "(_,3,_)")
        check("type_error(list,b)", op + "(_,true,b)")
        if op != "findall":
            check(inst, op + "(x,X^_,_)")
            check("type_error(callable,3)", op + "(_,X^3,_)")

    # 8.12–8.14, 8.16. Character, atom and number conversions.
    for op in ("get_code", "peek_code"):
        check("representation_error(in_character_code)", op + "(-2)")
        check("type_error(integer,a)", op + "(a)")
    for op in ("get_char", "peek_char"):
        check("type_error(in_character,x(y))", op + "(x(y))")
    check(
        "representation_error(character_code)", "put_code(-1)", "char_code(_,-1)", "char_code(a,-1)"
    )
    for op in ("char_conversion", "current_char_conversion"):
        check("type_error(character,abc)", op + "(abc,a)", op + "(b,abc)")
    check(
        inst,
        "char_conversion(a,_)",
        "char_conversion(_,a)",
        "char_code(_,_)",
        "atom_length(_,0)",
        "atom_concat(a,_,_)",
        "atom_concat(_,b,_)",
        "sub_atom(_,1,1,1,a)",
        "halt(_)",
    )
    check(
        "type_error(atom,1)",
        "atom_length(1,_)",
        "atom_concat(1,_,_)",
        "atom_concat(_,1,_)",
        "atom_concat(a,b,1)",
        "sub_atom(1,0,1,0,_)",
        "sub_atom(a,0,1,0,1)",
    )
    check("type_error(integer,x)", "atom_length(a,x)", "char_code(a,x)", "halt(x)")
    check("type_error(character,xy)", "char_code(xy,_)", "put_char(xy)")
    check("domain_error(not_less_than_zero,-1)", "atom_length(a,-1)")
    for pos in range(3):
        for term, err in (
            ("-1", "domain_error(not_less_than_zero,-1)"),
            ("x", "type_error(integer,x)"),
        ):
            seq = ["_", "_", "_"]
            seq[pos] = term
            check(err, "sub_atom(a," + ",".join(seq) + ",_)")
    for op in ("atom", "number"):
        for suff in ("chars", "codes"):
            name = op + "_" + suff
            valid = "foo" if op == "atom" else "1"
            invalid = "1" if op == "atom" else "foo"
            check(
                inst,
                name + "(_,[_])",
                name + "(_,[a|_])" if suff == "chars" else name + "(_,[66|_])",
            )
            check(f"type_error({op},{invalid})", f"{name}({invalid},_)")
            for head in ["_", valid]:
                check("type_error(list,3)", f"{name}({head},3)")
                if suff == "chars":
                    check("type_error(character,xy)", f"{name}({head},[xy])")
                else:
                    check("type_error(integer,xy)", f"{name}({head},[xy])")
                    check("representation_error(character_code)", f"{name}({head},[-1])")
                if op == "number":
                    check("syntax_error(_)", f"{name}({head},[])")

    # 8.14, 8.17. Operators and flags.
    check(inst, "op(_,fx,x)", "op(500,_,x)", "op(500,fx,_)", "op(500,fx,[_])", "op(500,fx,[a|_])")
    check("type_error(integer,x)", "op(x,fx,x)")
    check(
        "type_error(atom,1)",
        "op(500,1,a)",
        "op(500,fx,[1])",
        "current_op(_,_,1)",
        "set_prolog_flag(1,x)",
        "current_prolog_flag(1,_)",
    )
    check("domain_error(operator_priority,1201)", "current_op(1201,_,_)", "op(1201,fx,a)")
    check("domain_error(operator_specifier,xyz)", "op(100,xyz,a)", "current_op(_,xyz,_)")
    check("permission_error(modify,operator,',')", "op(1000,xfy,',')")
    for op in ["[]", "{}", "'|'"]:
        check(f"permission_error(create,operator,{op})", f"op(555,fx,{op})")
    check(inst, "set_prolog_flag(_,a)", "set_prolog_flag(unknown,_)")
    check(
        "domain_error(prolog_flag,nonexistent)",
        "set_prolog_flag(nonexistent,a)",
        "current_prolog_flag(nonexistent,_)",
    )
    for flag in ("unknown", "char_conversion", "debug", "double_quotes"):
        check(f"domain_error(flag_value,{flag}+wrong)", f"set_prolog_flag({flag},wrong)")
    for flag in ("bounded", "max_arity", "integer_rounding_function"):
        check(
            f"permission_error(modify,flag,{flag})",
            f"current_prolog_flag({flag},V),set_prolog_flag({flag},V)",
        )

    # 9. Integer and floating-point domains and exceptional values.
    for op in ["//", "rem", "mod", "div", "/\\", "\\/", ">>", "<<"]:
        check("type_error(integer,1.0)", f"_ is 1.0 {op} 1", f"_ is 1 {op} 1.0")
    check("type_error(integer,1.0)", "_ is xor(1.0,1)", "_ is xor(1,1.0)", r"_ is \1.0")
    for op in (
        "ceiling",
        "round",
        "truncate",
        "floor",
        "float_integer_part",
        "float_fractional_part",
    ):
        check("type_error(float,1)", f"_ is {op}(1)")
    for op in ("/", "//", "div", "rem", "mod"):
        check("evaluation_error(zero_divisor)", f"_ is 1 {op} 0")
    for arg in (
        "sqrt(-1)",
        "log(0)",
        "log(-1)",
        "asin(-2)",
        "acos(2)",
        "atan2(0,0)",
        "0^(-2)",
        "0**(-1)",
        "(-1)**0.5",
    ):
        check("evaluation_error(undefined)", f"_ is {arg}")
    # Integers are not bounded.
    for arg, digits in (
        ("abs(-9223372036854775808)", "9223372036854775808"),
        ("-(-9223372036854775808)", "9223372036854775808"),
        ("9223372036854775807+1", "9223372036854775808"),
        ("-9223372036854775808-1", "-9223372036854775809"),
        ("2^63", "9223372036854775808"),
        ("1<<63", "9223372036854775808"),
        ("-9223372036854775808//(-1)", "9223372036854775808"),
        ("round(1.0e21)", "1000000000000000000000"),
    ):
        run(f"X is {arg}, X == {digits}, halt(42).", 42)
        count += 1
    for arg in ("exp(1000)", "1.0e300*1.0e300", "10.0**500"):
        check("evaluation_error(float_overflow)", f"_ is {arg}")

    check("evaluation_error(underflow)", "_ is exp(-1000)")
    check(
        "permission_error(create,operator,foo)",
        "op(300,yf,foo),op(200,xfy,foo)",
        "op(200,xfy,foo),op(300,yf,foo)",
    )
    print(f"PASS: {count} ISO exception conditions")


def check_environment():
    actual = run("current_prolog_flag(N,_),write(N),nl,fail;halt.").stdout.split()
    defaults = {
        "bounded": "false",
        "integer_rounding_function": "toward_zero", "max_arity": "unbounded", "char_conversion": "on",
        "debug": "off", "unknown": "error", "double_quotes": "codes",
    }
    assert sorted(actual) == sorted(defaults)
    run(",".join(f"current_prolog_flag({name},{value})" for name, value in defaults.items()) + ".")
    run("current_input(I),current_output(O),stream_property(I,input),stream_property(O,output),"
        "stream_property(I,type(text)),stream_property(I,alias(user_input)),"
        "stream_property(O,mode(append)),stream_property(I,reposition(false)),"
        "stream_property(I,eof_action(reset)),stream_property(I,position(_)),"
        "get_code(-1),stream_property(I,end_of_stream(past)),halt.")
    run("read_term(end_of_file,[variables([]),variable_names([]),singletons([])]),halt.")
    assert run("write_term(f(A),[quoted(true),ignore_ops(true),numbervars(false),"
               "variable_names(['X'=A])]),halt.").stdout == "f(X)"
    for formal, call in errors.items():
        run(f"catch((({call}),fail),error({formal},_),true),halt.")
    assert "error(system_error,uncaught(ball))" in run("throw(ball).", 2).stderr
    print("PASS: core flags, stream and term options, 11 error classes")


check_provisions()
check_dispatch()
check_arithmetic()
check_environment()
check_stream_errors()
check_exceptions()
