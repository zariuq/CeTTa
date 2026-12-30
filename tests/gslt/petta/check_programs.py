#!/usr/bin/env python3
"""Every program of a folder through the definition of its language, and compared.

    check_programs.py CETTA FOLDER [--only NAME ...] [--names] [--by-steps]

By default, each file is unfolded with langdef/basis/PeTTa.module: its equations
at their places, its questions and other atoms as they are written. With
--by-steps, each program runs step by step through the definition itself using
lib/gslt/petta/outside.metta, and printed answers are compared as bags. A
program can be refused, with a reason. It must not answer differently, and no
program may be passed over in silence.
"""
import argparse
import collections
import concurrent.futures
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[3]
NO_END = "\nno end\n"

# What the README of lib/gslt says about effects and unknowns, in a program each.
UNMET = "PeTTa does not evaluate a value of which it sees that the pattern cannot meet it"
COUNTED = "PeTTa counts the operands of a partial call before it evaluates them"
CHECKED = "PeTTa checks a constant operand before it evaluates the others"
DIFFERENT = {
    "collapse_copies_answers": "an unknown is the operand of a function that collects",
    "corrected_stable_forward_application_plans": COUNTED,
    "curry": COUNTED,
    "identity_forwarding": UNMET,
    "imported_call_admission": "a partial call of a Prolog function has its operands as they are written",
    "let_destination_calls": UNMET,
    "search_machine_filter_atom": "a condition written in place runs also where it cannot be true",
    "search_machine_relational_output_phases": UNMET,
    "native_integer_constraints": "a constraint raises where a let gives the value, and fails where superpose does",
    "search_machine_occurrence_activation": "after a change of types CeTTa decides on a call through a variable before its operands have run, PeTTa after them",
    "type_calls_once_per_tuple": CHECKED,
    "type_policy_call_routes": "CeTTa hands an Atom operand on as it is written through a variable too, PeTTa evaluates it",
    "typed_partial_arguments": CHECKED,
}

BATCH = """!(import! &self (library gslt_programs))
!(bind! &languages (new-space))
!(let $definition (gslt:definition-of "langdef/basis/PeTTa.module" "PeTTa" LNil) (add-atom &languages (language $definition)))
(= (tried $name $text $there)
   (match &languages (language $definition)
     ; Functions of CeTTa itself are here too.
     (let $program (catch (gslt:unfolded-in-with &self $definition $text $there))
       (case $program
         (((Error $what1 $where) (println! (Refused $name "the compiler stopped with an error" $what1)))
          ((PeTTa $count $texts $data $stay) (let* (($written (gslt:metta-text $program)) ($staying (stays $name 0 $stay))) (println! (Written $name $staying $data $written))))
          ((gslt:invalid $why $what) (println! (Refused $name $why $what))))))))
"""

BATCH += """(= (stays $name $functions LNil) $functions)
(= (stays $name $functions (LCons $entry $rest))
   (case $entry
     (((Function $function) (stays $name (+ $functions 1) $rest))
      ((Equation $of $why2 $what2) (let $_ (println! (Remains $name equation $why2 $what2)) (stays $name $functions $rest)))
      ((Question $why $what) (let $_ (println! (Remains $name question $why $what)) (stays $name $functions $rest))))))
"""

STEPS_BEGIN = "---STEPS-BEGIN---"
STEPS_END = "---STEPS-END---"


def metta_quote(text):
    return text.replace("\\", "\\\\").replace('"', '\\"').replace("\n", " ")


def metta_unquote(text):
    return re.sub(r"\\(.)", lambda c: "\n" if c[1] == "n" else c[1], text)


def split_sexpr_top(form):
    """Top-level items inside a balanced parenthesized form, or None."""
    s = form.strip()
    if len(s) < 2 or s[0] != "(" or s[-1] != ")":
        return None
    items, i, n = [], 1, len(s) - 1
    while i < n:
        while i < n and s[i].isspace():
            i += 1
        if i >= n:
            break
        if s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            items.append(s[i:j + 1])
            i = j + 1
        elif s[i] == "(":
            depth, j = 0, i
            while j < n:
                if s[j] == '"':
                    j += 1
                    while j < n and s[j] != '"':
                        j += 2 if s[j] == "\\" else 1
                elif s[j] == "(":
                    depth += 1
                elif s[j] == ")":
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            items.append(s[i:j + 1])
            i = j + 1
        else:
            j = i
            while j < n and not s[j].isspace() and s[j] not in "()":
                j += 1
            items.append(s[i:j])
            i = j
    return items


def has_import_call(form):
    """True if an asked expression calls import!/transfer!/register-module!/load-ascii anywhere."""
    parts = split_sexpr_top(form)
    if not parts:
        return False
    if parts[0] in ("import!", "import-as!", "transfer!", "register-module!", "load-ascii"):
        return True
    return any(has_import_call(p) for p in parts[1:] if p.startswith("("))


def step_directives(program):
    """Partition a program into (refuse_reason, non_asked_forms, directives) for --by-steps."""
    non_asked, directives = [], []
    for asked, form in program:
        if not asked:
            non_asked.append(form)
            continue
        parts = split_sexpr_top(form)
        head = parts[0] if parts else ""
        if has_import_call(form):
            return "imports external module", non_asked, directives
        if head == "bind!":
            if parts and len(parts) == 3:
                rhs = split_sexpr_top(parts[2])
                if rhs == ["new-space"]:
                    directives.append(("bind-space", parts[1]))
                    continue
                if rhs and len(rhs) == 2 and rhs[0] == "new-state":
                    directives.append(("bind-state", parts[1], rhs[1]))
                    continue
            return "bind! outside new-space or new-state", non_asked, directives
        directives.append(("ask", form))
    return None, non_asked, directives


def steps_batch_header(language, theory):
    return f"""!(import! &self (library gslt_programs))
!(bind! &languages (new-space))
!(bind! &batch-state (new-state none))
!(let $definition (gslt:definition-of "{metta_quote(language)}" "{metta_quote(theory)}" LNil) (add-atom &languages (language $definition)))
(= (tried-program $name $text)
   (match &languages (language $definition)
     (let* (((Unfoldable $env $table $labels $host) $definition)
            ((token $value) (petta:function $env "value")))
       (if (== $text "")
           (let $_1 (change-state! &batch-state (some ($name $value (Words LNil $labels $host))))
             (println! (Asked $name "")))
           (let $program (gslt:asked-program $definition $text)
             (case $program
               (((MeTTa $count $equations)
                 (let* (($words
                         (case (program:read $text)
                           (((Read $forms) (Words (program:functions-of $host $forms) $labels $host))
                            ($_ (Words LNil $labels $host)))))
                        ($_2 (change-state! &batch-state (some ($name $value $words))))
                        ($written (gslt:metta-text $program)))
                   (println! (Asked $name $written))))
                ((gslt:invalid $why $what)
                 (let $_3 (change-state! &batch-state none)
                   (println! (Refused $name $why $what)))))))))))
(= (tried-question $name $idx $expr)
   (case (get-state &batch-state)
     (((some ($cur $value $words))
       (if (== $cur $name)
           (case (program:read $expr)
             (((Read (LCons $form LNil))
               (let $body (program:body $words LNil $form)
                 (case (program:wrong (LCons $body LNil))
                   (((some (gslt:bad $why $what)) (println! (StepQBad $name $idx $why)))
                    (none (println! (StepQ $name $idx (gslt:transform-text (petta:form1 $value (program:nameless $body))))))))))
              ((gslt:bad $why2 $_) (println! (StepQBad $name $idx $why2)))
              ($_1 (println! (StepQFail $name $idx)))))
           True))
      (none True))))
"""


def normalize_output_lines(text):
    lines = []
    for raw in text.splitlines():
        line = raw.rstrip("\r")
        if not line:
            continue
        m = re.match(r"^\(outside:stopped (.*)\)$", line)
        if m:
            line = f"error: uncaught PeTTa error: {m.group(1)}"
        lines.append(line)
    return lines


def sort_sexpr_lists(text):
    """Canonicalize every parenthesized list's element order for collapse-bag detection."""
    s = text.strip()
    if len(s) >= 2 and s[0] == "[" and s[-1] == "]":
        inner = s[1:-1].strip()
        if not inner:
            return "[]"
        parts = split_he_items(inner)
        return "[" + ", ".join(sorted(sort_sexpr_lists(x) for x in parts)) + "]"
    if len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        items = split_sexpr_top(s)
        if items is not None:
            return "(" + " ".join(sorted(sort_sexpr_lists(x) for x in items)) + ")"
    return s


def bag_diff_summary(orig_bag, steps_bag):
    missing = list((orig_bag - steps_bag).elements())[:2]
    extra = list((steps_bag - orig_bag).elements())[:2]
    parts = []
    if missing:
        parts.append("orig=" + " | ".join(x[:80] for x in missing))
    if extra:
        parts.append("steps=" + " | ".join(x[:80] for x in extra))
    return "; ".join(parts)


def he_forms(text):
    """Top-level forms of an HE file, including bare `! atom` queries."""
    found, at, asked = [], 0, False
    n = len(text)
    while at < n:
        ch = text[at]
        if ch.isspace():
            at += 1
        elif ch == ";":
            at = text.find("\n", at) % (n + 1)
        elif ch == "!":
            asked, at = True, at + 1
        elif ch == "(":
            depth, end = 0, at
            while end < n:
                if text[end] == '"':
                    end += 1
                    while end < n and text[end] != '"':
                        end += 2 if text[end] == "\\" else 1
                elif text[end] == ";":
                    end = text.find("\n", end) % (n + 1)
                    continue
                elif text[end] == "(":
                    depth += 1
                elif text[end] == ")":
                    depth -= 1
                    if depth == 0:
                        break
                end += 1
            found.append((asked, re.sub(r';[^\n"]*\n', "\n", text[at:end + 1])))
            asked, at = False, end + 1
        elif ch == '"':
            end = at + 1
            while end < n and text[end] != '"':
                end += 2 if text[end] == "\\" else 1
            found.append((asked, text[at:end + 1]))
            asked, at = False, end + 1
        else:
            end = at
            while end < n and not text[end].isspace() and text[end] not in "();":
                end += 1
            found.append((asked, text[at:end]))
            asked, at = False, end
    return found


def split_he_items(inner):
    """Split top-level `, ` items inside an HE bracketed answer list."""
    items, buf, depth, in_str, esc = [], [], 0, False, False
    i = 0
    while i < len(inner):
        c = inner[i]
        if in_str:
            buf.append(c)
            if esc:
                esc = False
            elif c == "\\":
                esc = True
            elif c == '"':
                in_str = False
        elif c == '"':
            in_str = True
            buf.append(c)
        elif c == "(":
            depth += 1
            buf.append(c)
        elif c == ")":
            depth -= 1
            buf.append(c)
        elif c == "," and depth == 0:
            items.append("".join(buf).strip())
            buf = []
            if i + 1 < len(inner) and inner[i + 1] == " ":
                i += 1
        else:
            buf.append(c)
        i += 1
    if buf:
        items.append("".join(buf).strip())
    return items


def normalize_he_line(line):
    """Canonicalize an HE bracketed answer line `[a, b]` by sorting its bag items."""
    s = line.strip()
    if len(s) >= 2 and s[0] == "[" and s[-1] == "]":
        inner = s[1:-1].strip()
        if not inner:
            return "[]"
        return "[" + ", ".join(sorted(split_he_items(inner))) + "]"
    return s


def forms(text):
    """The top forms of a file, each with whether it is a question."""
    found, at, asked = [], 0, False
    while at < len(text):
        if text[at] == ";":
            at = text.find("\n", at) % (len(text) + 1)
        elif text[at] == "!":
            asked, at = True, at + 1
        elif text[at] == "(":
            depth, end = 0, at
            while end < len(text):
                if text[end] == '"':
                    end += 1
                    while end < len(text) and text[end] != '"':
                        end += 2 if text[end] == "\\" else 1
                elif text[end] == ";":
                    end = text.find("\n", end) % (len(text) + 1)
                    continue
                elif text[end] == "(":
                    depth += 1
                elif text[end] == ")":
                    depth -= 1
                    if depth == 0:
                        break
                end += 1
            found.append((asked, re.sub(r';[^\n"]*\n', "\n", text[at:end + 1])))
            asked, at = False, end + 1
        else:
            at += 1
    return found


def is_equation(asked, form):
    return not asked and re.match(r"\(=\s", form)


def is_type(asked, form):
    return not asked and re.match(r"\(:\s", form)


def joined(first, second):
    """Two MeTTa lists (LCons ... LNil) as one."""
    if not second:
        return first
    end = first.rindex("LNil")
    return first[:end] + second + first[end + 4:]


def text_of(program):
    """The equations, and the types of the functions that have some."""
    equations = [form for asked, form in program if is_equation(asked, form)]
    functions = {name[1] for name in (re.match(r"\(=\s+\(([^\s()]+)", form) for form in equations) if name}
    types = [form for asked, form in program if is_type(asked, form) and form.split()[1] in functions]
    return " ".join(types + equations)


class Check:
    def __init__(self, cetta, folder, jobs, seconds):
        self.cetta, self.folder, self.jobs, self.seconds = cetta, folder, jobs, seconds
        self.work = pathlib.Path(tempfile.mkdtemp(prefix="programs-"))
        self.remaining = {}
        self.cost, self.costs = False, {}
        # Beside the programs lies what they import.
        self.beside = self.work / "tests" / folder.name
        self.beside.mkdir(parents=True)
        for above in folder.parent.iterdir():
            if above.name != folder.name:
                (self.beside.parent / above.name).symlink_to(above)
        for name in ("lib", "langdef"):
            (self.work / name).symlink_to(ROOT / name)
        for above in folder.parent.parent.iterdir():
            if above.name != folder.parent.name and not (self.work / above.name).exists() and above.name != "tests":
                (self.work / above.name).symlink_to(above)
        for name in ("lib", "langdef"):
            if not (self.beside.parent / name).exists():
                (self.beside.parent / name).symlink_to(ROOT / name)

    def run(self, path, cwd, seconds, lang="petta"):
        command = [self.cetta, "--quiet", "--lang", lang]
        if lang == "petta":
            command.extend(["--profile", "extended"])
        command.append(str(path))
        try:
            done = subprocess.run(command, cwd=cwd, stdin=subprocess.DEVNULL, capture_output=True, text=True, errors="replace", timeout=seconds)
            return done.stdout + done.stderr
        except subprocess.TimeoutExpired as late:
            return (late.stdout or b"").decode(errors="replace") + NO_END

    def translated(self, programs, there={}):
        """Each program as (functions that stay as written, data, text), or the reason why it is refused."""
        names = list(programs)
        # A large file by itself, and first.
        large = [name for name in names if (self.folder / f"{name}.metta").stat().st_size > 40000]
        small = [name for name in names if name not in large]
        parts = [[name] for name in large] + [small[k::max(1, len(small) // 12)] for k in range(max(1, len(small) // 12))]

        def batch(numbered):
            number, part = numbered
            path = self.work / f"batch{number}.{part[0]}.metta"
            quoted = lambda text: text.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
            texts = {name: (self.folder / f"{name}.metta").read_text(errors="replace") for name in part}
            questions = [f'!(tried "{name}" "{quoted(texts[name])}" {there.get(name, "LNil")})' for name in part]
            path.write_text(BATCH + "\n".join(questions) + "\n")
            printed = self.run(path, ROOT, 120 + 10 * len(part))
            if NO_END not in printed:
                return printed
            if len(part) == 1:
                return f'\n(Refused "{part[0]}" "the compiler has not finished it in time" "")\n'
            # Each one that has no answer yet by itself.
            left = [name for name in part if not re.search(rf'^\((Written|Refused) "{re.escape(name)}" ', printed, re.M)]
            return printed + "\n" + "".join(batch((number, [name])) for name in left)

        self.run_first(BATCH)
        with concurrent.futures.ThreadPoolExecutor(self.jobs) as pool:
            printed = "".join(pool.map(batch, enumerate(parts)))
        unquoted = lambda text: re.sub(r"\\(.)", lambda c: "\n" if c[1] == "n" else c[1], text)
        written = {m[1]: (int(m[2]), m[3], unquoted(m[4])) for m in
                   re.finditer(r'^\(Written "([^"]*)" (\d+) (.*?) "((?:[^"\\]|\\.)*)"\)$', printed, re.M | re.S)}
        refused = {m[1]: (m[2], m[3]) for m in re.finditer(r'^\(Refused "([^"]*)" "([^"]*)" (.*)\)$', printed, re.M)}
        for name in names:
            self.remaining[name] = re.findall(rf'^\(Remains "{re.escape(name)}" (\w+) "([^"]*)" (.*)\)$', printed, re.M)
        return written, refused

    def run_first(self, text):
        """The definition is read once, and the others find it kept."""
        path = self.work / "first.metta"
        path.write_text(text)
        self.run(path, ROOT, 300)

    def functions_there(self, name, program, data):
        """The functions that the program has as data and that it finds where it is defined, or None."""
        imports = [f"!{form}" for asked, form in program if asked and re.match(r"\((import|bind)", form)]
        if data == "LNil" or not imports:
            return None
        path = self.beside / f"{name}.data.metta"
        # An import can depend on what the program has done before, as on library_path.
        whole = (self.folder / f"{name}.metta").read_text(errors="replace")
        for before in [whole] if "library_path" in whole else ["\n".join(imports), whole]:
            path.write_text(before + f"\n!(import! &self (library gslt_petta))\n!(println! (Found (petta:functions-there &self {data})))\n")
            found = re.search(r'^\(Found (.*)\)$', self.run(path, self.beside, self.seconds), re.M)
            if found:
                break
        path.unlink()
        return found[1] if found and found[1] != "LNil" else None

    def with_functions_there(self, programs, written, refused):
        """Programs that find functions where they are defined, once more with these."""
        known = {}
        for _ in range(4):
            with concurrent.futures.ThreadPoolExecutor(self.jobs) as pool:
                found = dict(zip(written, pool.map(lambda name: self.functions_there(name, programs[name], written[name][1]), written)))
            more = {name: there for name, there in found.items() if there}
            if not more:
                break
            for name, there in more.items():
                known[name] = joined(there, known.get(name))
            now, no = self.translated({name: programs[name] for name in more}, known)
            for name in more:
                written.pop(name)
            written.update(now)
            refused.update(no)
        return known

    def compared(self, name, program, staying, data, text):
        """same, different, or the word that refuses it."""
        path, source = self.beside / f"{name}.unfolded.metta", self.folder / f"{name}.metta"
        path.write_text(text + "\n")
        original = self.printed(source)
        if original.endswith(NO_END):
            return name, ("without an end", None)
        if self.printed(path) == original:
            if self.cost:
                self.costs[name] = [self.instructions(source), self.instructions(path)]
            return name, ("same", None)
        # Some print the time, or an order that threads give.
        return name, ("different" if self.printed(source) == original else "its own output varies", None)

    def instructions(self, path):
        """How many instructions a run takes, by perf."""
        counted = self.work / f"{path.name}.count"
        command = ["perf", "stat", "-x,", "-e", "instructions:u", "-o", str(counted)]
        subprocess.run([*command, self.cetta, "--quiet", "--lang", "petta", "--profile", "extended", str(path)],
                       cwd=self.beside, stdin=subprocess.DEVNULL, capture_output=True, timeout=20 * self.seconds)
        return int(next(line for line in counted.read_text().splitlines() if "instructions" in line).split(",")[0])

    def printed(self, path, lang="petta"):
        return self.run(path, self.beside, self.seconds, lang=lang).replace(str(self.beside), "FOLDER").replace(str(path.parent), "FOLDER").replace(".unfolded.", ".").replace(".steps.", ".")

    def warm_steps_definition(self, language, theory):
        """Ensure the prepared definition cache is warm before parallel batches run."""
        self.run_first(
            f'!(import! &self (library gslt_programs))\n'
            f'!(let $_ (gslt:definition-of "{metta_quote(language)}" "{metta_quote(theory)}" LNil) True)\n'
        )

    def prepare_steps_language(self, language, theory):
        """Compile the language definition once into work/language.metta and warm the cache."""
        out_path = self.work / "language.metta"
        script = self.work / "compile_language.metta"
        script.write_text(
            f'!(import! &self (library gslt_programs))\n'
            f'!(import! &self (library fs))\n'
            f'!(let $_ (gslt:definition-of "{metta_quote(language)}" "{metta_quote(theory)}" LNil) True)\n'
            f'!(let* (($m (gslt:to-metta "language" petta "{metta_quote(language)}" "{metta_quote(theory)}" LNil))\n'
            f'        ($txt (gslt:metta-text $m)))\n'
            f'   (fs:write "{metta_quote(str(out_path))}" $txt))\n'
        )
        out = self.run(script, ROOT, 300)
        if not out_path.exists() or out_path.stat().st_size == 0:
            raise RuntimeError(f"failed to compile {language} ({theory}): {out[:400]}")
        return out_path

    def translate_steps(self, programs, directives_by_name, language, theory):
        """Translate equations and !(...) questions for --by-steps in batches."""
        names = list(programs)
        if not names:
            return {}, {}, {}
        # Isolate oversized programs (> 20 KB) so one slow translation cannot starve siblings.
        large, small = [], []
        for name in names:
            size = sum(len(form) for _, form in programs[name])
            (large if size > 20000 else small).append(name)
        parts = [[name] for name in large]
        if small:
            num_parts = max(1, min(len(small), max(1, len(small) // 10)))
            parts.extend(small[k::num_parts] for k in range(num_parts))
        header = steps_batch_header(language, theory)

        def batch(numbered):
            number, part = numbered
            path = self.work / f"steps_batch{number}.metta"
            lines = [header]
            for name in part:
                eq_txt = metta_quote(text_of(programs[name]))
                lines.append(f'!(tried-program "{name}" "{eq_txt}")')
                for idx, item in enumerate(directives_by_name[name]):
                    if item[0] == "ask":
                        lines.append(f'!(tried-question "{name}" {idx} "{metta_quote(item[1])}")')
                    elif item[0] == "bind-state":
                        lines.append(f'!(tried-question "{name}" {idx} "{metta_quote(item[2])}")')
            path.write_text("\n".join(lines) + "\n")
            return self.run(path, ROOT, max(60, 20 * len(part)))

        with concurrent.futures.ThreadPoolExecutor(self.jobs) as pool:
            printed = "".join(pool.map(batch, enumerate(parts)))
        asked = {m[1]: metta_unquote(m[2]) for m in
                 re.finditer(r'^\(Asked "([^"]*)" "((?:[^"\\]|\\.)*)"\)$', printed, re.M | re.S)}
        refused = {m[1]: (m[2], m[3]) for m in
                   re.finditer(r'^\(Refused "([^"]*)" "([^"]*)" (.*)\)$', printed, re.M)}
        questions = collections.defaultdict(dict)
        q_bad = {}
        q_failed = collections.defaultdict(list)
        for m in re.finditer(r'^\(StepQ "([^"]*)" (\d+) "((?:[^"\\]|\\.)*)"\)$', printed, re.M | re.S):
            questions[m[1]][int(m[2])] = metta_unquote(m[3])
        for m in re.finditer(r'^\(StepQBad "([^"]*)" (\d+) "([^"]*)"\)$', printed, re.M):
            q_bad.setdefault(m[1], (m[3], int(m[2])))
        for m in re.finditer(r'^\(StepQFail "([^"]*)" (\d+)\)$', printed, re.M):
            q_failed[m[1]].append(int(m[2]))
        for name in list(asked):
            if name in refused:
                asked.pop(name, None)
                continue
            if name in q_bad:
                why, bad_idx = q_bad[name]
                asked.pop(name, None)
                refused[name] = (why, directives_by_name[name][bad_idx][-1][:80])
                continue
            bad_reason = None
            for idx, item in enumerate(directives_by_name[name]):
                if item[0] in ("ask", "bind-state"):
                    q = questions[name].get(idx)
                    if q is None or idx in q_failed[name]:
                        bad_reason = ("question could not be translated", item[-1][:80])
                        break
                    m_bad = re.search(r'\(gslt:bad "([^"]*)"', q)
                    if m_bad:
                        bad_reason = (m_bad.group(1), item[-1][:80])
                        break
                    if "(gslt:invalid " in q:
                        bad_reason = ("invalid question", item[-1][:80])
                        break
            if bad_reason:
                asked.pop(name, None)
                refused[name] = bad_reason
        return asked, questions, refused

    def printed_he_reference(self, path, reference_he):
        """Run a reference HE binary (e.g. metta-repl) on a file."""
        try:
            finished = subprocess.run(
                [reference_he, str(path)],
                cwd=self.work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=self.seconds,
            )
        except subprocess.TimeoutExpired:
            return NO_END
        return finished.stdout

    def compared_by_steps(self, name, program, non_asked, directives, asked_text, questions, lang_file, language, theory, dialect="petta", reference_he=None):
        """Run a program step by step through the definition and compare answer bags."""
        outside_name = "outside_he.metta" if dialect == "he" else "outside.metta"
        outside_path = self.work / "lib" / "gslt" / "petta" / outside_name
        eq_txt = metta_quote(text_of(program))
        lines = [
            f'!(import! &self "{metta_quote(str(lang_file))}")',
            f'!(import! &self "{metta_quote(str(outside_path))}")',
        ]
        if dialect == "he":
            he_mode = "rust" if reference_he else "cetta"
            lines.append(f'!(outside:set-he-mode "{he_mode}")')
        if asked_text.strip():
            lines.append(asked_text.strip())
        lines.append(
            f'!(let $d (gslt:definition-of "{metta_quote(language)}" "{metta_quote(theory)}" LNil) '
            f'(outside:use-program $d "{eq_txt}"))'
        )
        for form in non_asked:
            lines.append(f'!(outside:seed-self (quote {form}))')
        lines.append(f'!(println! {STEPS_BEGIN})')
        for idx, item in enumerate(directives):
            kind = item[0]
            if kind == "bind-space":
                if dialect == "he" and reference_he:
                    lines.append(
                        f'!(let $_ (if (get-state &outside-halted) True '
                        f'(let* (($_a (outside:bind-space (quote {item[1]}))) ($_b (println! (atom_concat "[()]" "")))) True)) (empty))'
                    )
                else:
                    lines.append(
                        f'!(let $_ (if (get-state &outside-halted) True '
                        f'(outside:bind-space (quote {item[1]}))) (empty))'
                    )
            elif kind == "bind-state":
                q = questions[idx]
                if dialect == "he":
                    emit_unit = '(println! (atom_concat "[()]" ""))' if reference_he else 'True'
                    lines.append(
                        f'!(let $_ (if (get-state &outside-halted) True '
                        f'(let* (($_r (collapse (let $v {q} (outside:bind-state (quote {item[1]}) $v)))) ($_u {emit_unit})) True)) (empty))'
                    )
                else:
                    lines.append(
                        f'!(let $_ (if (get-state &outside-halted) True '
                        f'(let $_r (collapse (let $v {q} '
                        f'(let* (($_a (outside:bind-state (quote {item[1]}) $v)) ($_b (outside:record-answer True))) True))) True)) (empty))'
                    )
            elif dialect == "he":
                q = questions[idx]
                lines.append(f'!(let $_ (outside:emit-he (quote {q})) (empty))')
            else:
                q = questions[idx]
                lines.append(f'!(let $_ (collapse (outside:emit-question (quote {q}))) (empty))')
        if dialect != "he":
            lines.append('!(let $_ (outside:flush-answers) (empty))')
        lines.append(f'!(let $_ (println! {STEPS_END}) (empty))')

        steps_path = self.beside / f"{name}.steps.metta"
        source = self.folder / f"{name}.metta"
        steps_path.write_text("\n".join(lines) + "\n")

        if dialect == "he" and reference_he:
            original_raw = self.printed_he_reference(source, reference_he)
        else:
            original_raw = self.printed(source, lang=dialect)
        if original_raw.endswith(NO_END):
            return name, ("without an end", None)

        steps_raw = self.printed(steps_path, lang="petta")
        if steps_raw.endswith(NO_END):
            return name, ("timed out", None)

        if STEPS_BEGIN not in steps_raw:
            return name, ("different", f"runner failed before {STEPS_BEGIN}: {steps_raw.strip()[:140]}")
        after_begin = steps_raw.split(STEPS_BEGIN, 1)[1]
        if STEPS_END in after_begin:
            steps_body = after_begin.split(STEPS_END, 1)[0]
        else:
            steps_body = after_begin

        orig_lines = normalize_output_lines(original_raw)
        steps_lines = normalize_output_lines(steps_body)
        if dialect == "he":
            orig_bag = collections.Counter(normalize_he_line(x) for x in orig_lines)
            steps_bag = collections.Counter(normalize_he_line(x) for x in steps_lines)
        else:
            orig_bag = collections.Counter(orig_lines)
            steps_bag = collections.Counter(steps_lines)
        if orig_bag == steps_bag:
            return name, ("same", None)
        # Re-run original once to detect nondeterministic/time-varying programs.
        if dialect == "he" and reference_he:
            orig2_raw = self.printed_he_reference(source, reference_he)
        else:
            orig2_raw = self.printed(source, lang=dialect)
        orig2_lines = normalize_output_lines(orig2_raw)
        orig2_bag = collections.Counter(normalize_he_line(x) for x in orig2_lines) if dialect == "he" else collections.Counter(orig2_lines)
        if orig2_bag != orig_bag:
            return name, ("its own output varies", None)
        # Listing.module leaves collapse list order open (HashBag).
        if "collapse" in source.read_text(errors="replace"):
            orig_canon = collections.Counter(sort_sexpr_lists(x) for x in orig_lines)
            steps_canon = collections.Counter(sort_sexpr_lists(x) for x in steps_lines)
            if orig_canon == steps_canon:
                return name, ("same up to collapse order", None)
        return name, ("different", bag_diff_summary(orig_bag, steps_bag))


def main():
    arguments = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    arguments.add_argument("cetta")
    arguments.add_argument("folder", type=pathlib.Path)
    arguments.add_argument("--only", nargs="+", default=[])
    arguments.add_argument("--cost", action="store_true", help="also count the instructions of both runs, with perf")
    arguments.add_argument("--names", action="store_true", help="also name the programs that are refused")
    arguments.add_argument("--by-steps", action="store_true", help="run each program step by step through the definition and compare answer bags")
    arguments.add_argument("--language", default="langdef/basis/PeTTa.module", help="language module path for --by-steps")
    arguments.add_argument("--theory", default="PeTTa", help="theory name for --by-steps")
    arguments.add_argument("--dialect", choices=("petta", "he"), default="petta", help="reference dialect for --by-steps comparison")
    arguments.add_argument("--reference-he", default=None, help="external reference HE binary (e.g. metta-repl) for --by-steps --dialect he")
    arguments.add_argument("--compiled-language", type=pathlib.Path, default=None, help="reuse a precompiled language.metta for --by-steps")
    arguments.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    arguments.add_argument("--seconds", type=int, default=60)
    given = arguments.parse_args()
    folder = given.folder.resolve()
    check = Check(os.path.abspath(given.cetta), folder, given.jobs, given.seconds)
    # A copy, because a program can write into its folder.
    shutil.copytree(folder, check.beside, ignore_dangling_symlinks=True, dirs_exist_ok=True)

    if given.by_steps:
        programs, non_asked_by_name, directives_by_name, refused = {}, {}, {}, {}
        parse_forms = he_forms if given.dialect == "he" else forms
        for path in sorted(folder.glob("*.metta")):
            if given.only and path.stem not in given.only:
                continue
            program = parse_forms(path.read_text(errors="replace"))
            if not any(asked for asked, _ in program):
                continue
            why, non_asked, directives = step_directives(program)
            if why:
                refused[path.stem] = (why, "")
            else:
                programs[path.stem] = program
                non_asked_by_name[path.stem] = non_asked
                directives_by_name[path.stem] = directives
        lang_path = str((ROOT / given.language).resolve())
        if given.compiled_language:
            check.warm_steps_definition(lang_path, given.theory)
            lang_file = given.compiled_language.resolve()
        else:
            lang_file = check.prepare_steps_language(lang_path, given.theory)
        asked, questions, more = check.translate_steps(programs, directives_by_name, lang_path, given.theory)
        refused.update(more)
        silent = [name for name in programs if name not in asked and name not in more]
        with concurrent.futures.ThreadPoolExecutor(given.jobs) as pool:
            results = dict(pool.map(
                lambda name: check.compared_by_steps(
                    name, programs[name], non_asked_by_name[name], directives_by_name[name],
                    asked[name], questions[name], lang_file, lang_path, given.theory,
                    dialect=given.dialect, reference_he=given.reference_he),
                asked,
            ))
        count = collections.Counter(result for result, _ in results.values())
        count["refused"] = len(refused)
        different = sorted((name, detail) for name, (result, detail) in results.items() if result == "different")
        timed_out = sorted(name for name, (result, _) in results.items() if result == "timed out")
        failed = bool(different or silent)
        print(f"{sum(count.values()) + len(silent)} programs by steps:", ", ".join(f"{number} {result}" for result, number in count.most_common()))
        for why, number in collections.Counter(why for why, _ in refused.values()).most_common():
            named = [f"{name} {what}".strip() for name, (reason, what) in sorted(refused.items()) if reason == why]
            print(f"  {number} refused: {why}" + ("".join(f"\n      {name[:150]}" for name in named) if given.names else ""))
        for name, detail in different:
            print(f"  different: {name}" + (f" ({detail})" if detail else ""))
        if timed_out and given.names:
            print("  timed out: " + ", ".join(timed_out))
        for name in silent:
            print(f"  no answer from the compiler: {name}")
        if failed:
            print(f"the programs are in {check.work}")
        else:
            shutil.rmtree(check.work)
        return int(failed)

    programs, refused = {}, {}
    for path in sorted(folder.glob("*.metta")):
        if given.only and path.stem not in given.only:
            continue
        program = forms(path.read_text(errors="replace"))
        if any(is_equation(*form) for form in program):
            programs[path.stem] = program
    check.cost = given.cost
    written, more = check.translated(programs)
    imported = check.with_functions_there(programs, written, more)
    refused.update(more)
    silent = [name for name in programs if name not in written and name not in more]
    with concurrent.futures.ThreadPoolExecutor(given.jobs) as pool:
        results = dict(pool.map(lambda name: check.compared(name, programs[name], *written[name]), written))
    count = collections.Counter(result for result, _ in results.values())
    count["refused"] = len(refused)
    staying = [name for name, (result, _) in results.items() if result == "same" and written[name][0]]
    different = sorted(name for name, (result, _) in results.items() if result == "different")
    failed = bool(set(different) - set(DIFFERENT) or silent)
    print(f"{sum(count.values()) + len(silent)} programs with equations:", ", ".join(f"{number} {result}" for result, number in count.most_common()))
    print(f"  {sum(1 for name in imported if results.get(name, ('',))[0] == 'same')} of the same use functions that they import")
    print(f"  {len(staying)} of the same read or change equations of their own, which stay as they are written")
    whole = [name for name, (result, _) in results.items() if result == "same" and not written[name][0] and not check.remaining.get(name)]
    print(f"  {len(whole)} of the same go through the definition as a whole")
    counted = {"equation": sum(1 for name in results for form in programs[name] if is_equation(*form)),
               "question": sum(1 for name in results for asked, _ in programs[name] if asked)}
    for kind, number in counted.items():
        remaining = [(why, what) for name in results for which, why, what in check.remaining.get(name, []) if which == kind]
        print(f"  {number} {kind}s are in these programs, and {len(remaining)} of them stay as they are written")
        for why, times in collections.Counter(why for why, _ in remaining).most_common():
            words = collections.Counter(what for reason, what in remaining if reason == why).most_common(12)
            print(f"    {times}: {why}" + (" (" + ", ".join(f"{what[:40]} {count}" for what, count in words) + ")" if given.names else ""))
    for why, number in collections.Counter(why for why, _ in refused.values()).most_common():
        named = [f"{name} {what}".strip() for name, (reason, what) in sorted(refused.items()) if reason == why]
        print(f"  {number} refused: {why}" + ("".join(f"\n      {name[:150]}" for name in named) if given.names else ""))
    if check.costs:
        before, after = (sum(cost[k] for cost in check.costs.values()) for k in (0, 1))
        print(f"  instructions of the same ones: {before / 1e9:.2f} billion before, {after / 1e9:.2f} after")
        for name, (first, second) in sorted(check.costs.items(), key=lambda entry: entry[1][0] - entry[1][1])[:12]:
            if second > 1.05 * first:
                print(f"    {name}: {first / 1e6:.0f} million before, {second / 1e6:.0f} after")
    for name in different:
        print(f"  different: {name}" + (f" ({DIFFERENT[name]})" if name in DIFFERENT else ""))
    for name in silent:
        print(f"  no answer from the compiler: {name}")
    if failed:
        print(f"the programs are in {check.work}")
    else:
        shutil.rmtree(check.work)
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
