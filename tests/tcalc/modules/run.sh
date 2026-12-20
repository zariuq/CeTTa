#!/bin/sh
# Rule modules read as tcalc programs by demand (lib/tcalc_modules.metta, docs/tcalc.md section 10).
#   sh tests/tcalc/modules/run.sh CETTA WORK        (from the CeTTa root)
# - NAME.module with NAME.atoms: the module read by demand, with the atoms (a relation's atoms and the
#   calls asked), runs as NAME.expected says;
# - refused_NAME.module: the reading refuses it as refused_NAME.expected says;
# - choice.module: the overlap whose call the reading answers with two values: rulec compiles the
#   judgment nondet, giving both values, and refuses it as a function (--functional);
# - the lambda client of rulec (tests/rulec/lambda): rulec's compiled C and the reading agree on
#   every case;
# - the Megalodon kernel (megalodon_kernel.tcalc, the reading of the module mgmodule is compiled
#   from): the calls of tests/rulec/mgmodule/handles.metta, captured from mgmodule as it runs, and
#   the proof checks of megalodon_proofs.cap agree with the compiled module's results.
# The first line of a module, "-- theory: NAME", names the theory to read (Lambda's is Calc).
#
# GSLT modules compiled to transform programs by their steps modulo their equations
# (lib/tcalc_gslt.metta, docs/tcalc.md section 11), in gslt/:
# - NAME.reach: a module, a sort, a number of moves, a start term and target terms in the module's
#   notation, the atoms of relations, and the labels of the supply; the program's run reaches every
#   term within that many moves of the start, and NAME.expected says which targets it reaches and
#   whether a term with a move left takes a step.  Optional lines: "typing T" and "search S", the
#   policies; "allocate R", a relation backed by allocation; "marker NAME PATTERN", a rule making
#   (marker NAME) once an atom matching the tcalc PATTERN is made, NAME.expected saying whether it is;
# - NAME.query: the same, written as a query (it stops once every target is reached), and
#   NAME.expected says whether (found) is made and which targets are reached;
# - NAME.type: a module, a binder context (sorts, innermost first), a term, a sort and a typing
#   policy; NAME.expected says whether the term has the sort;
# - NAME.lang: a typing question about a language given as a MeTTa value ("language" and "term"
#   lines), under a policy; NAME.expected says whether the term has the sort;
# - NAME.observe: an observation of a module's runs from a start (an "observe" line, the declaration
#   of lib/tcalc_gslt_observe.metta, an optional "under" line, an observation whose cut run it
#   reads, or "policy yes", for the first line of its program); NAME.expected is its answer;
# - NAME.checks: a module's critical pairs and the overlaps of its rules with its oriented
#   equations, checked; NAME.expected is the (checks ...) line, or its refusal;
# - NAME.classes: a reach case run by the coverage search: the rule steps of each reached
#   representative and of its spellings within two equation moves, read at their classes;
#   NAME.expected says whether the representative's steps reach every class its spellings' do,
#   or the refusal of the search by representatives for the case's module;
# - NAME.run: one run of the program from (current START) under step one ends at its target;
# - NAME.static: a module's static program (term formation and well-formedness) asks each
#   constructor applied to least terms, and with an argument of another sort, at its category, and
#   NAME.expected says how many check;
# - refused_NAME.module: the compiler refuses the module as refused_NAME.expected says.
set -eu
bin=$1
work=$2
here=tests/tcalc/modules
root=$(pwd)
mkdir -p "$work"   # every file below is written afresh on each run
fail=0
cc=${CC:-cc}

$cc -O2 -std=c11 -DRC_CHECK_BINDERS -I. tests/rulec/spill_capacity.c -o "$work/spill_capacity"
"$work/spill_capacity"

translate() {   # translate MODULE OUT [THEORY]: prints the reading's answer
    theory=${3:-$(sed -n '1s/^-- theory: //p' "$1")}
    printf '!(import! &self "%s/lib/tcalc_modules.metta")\n!(tcalc:module-write "%s/%s" "%s" "%s")\n' \
        "$root" "$root" "$1" "$theory" "$2" > "$work/translate.metta"
    "$bin" "$work/translate.metta" 2>&1 | tail -1
}

# the readings with their atoms, and the refusals
for m in "$here"/*.module; do
    n=$(basename "$m" .module)
    case $n in
        refused_*)
            got=$(translate "$m" "$work/$n.tcalc")
            if [ "$got" != "$(cat "$here/$n.expected")" ]; then
                echo "FAIL: $n: $got"; fail=1
            fi
            continue ;;
    esac
    [ -f "$here/$n.atoms" ] || continue
    got=$(translate "$m" "$work/$n.tcalc")
    case $got in
        "(tcalc:module-written "*) ;;
        *) echo "FAIL: $n is not read: $got"; fail=1; continue ;;
    esac
    cat "$here/$n.atoms" >> "$work/$n.tcalc"
    "$bin" --lang tcalc --profile observe=outcomes "$work/$n.tcalc" > "$work/$n.out" 2>&1 || true
    if ! cmp -s "$work/$n.out" "$here/$n.expected"; then
        echo "FAIL: $n runs otherwise"; diff "$here/$n.expected" "$work/$n.out" | head -10; fail=1
    fi
done

# rulec, its runtime and components, as tests/rulec/lambda/gate.sh builds them
$cc -O2 -o "$work/rulec" "$root"/tools/rulec/compiler/*.c
wire() {   # wire MODULE THEORY OUT: the module's core declarations, printed by CeTTa's own module reader
    printf '!(import! &self "%s/tools/rulec/dump_wire.metta")\n!(wire:dump "%s" "%s")\n' \
        "$root" "$root/$1" "$2" > "$work/dump.metta"
    "$bin" "$work/dump.metta" | grep '^(' > "$3"
}

# choice: what the reading answers with two values rulec compiles nondet, both values given; as a
# function (--functional) it is refused
wire "$here/choice.module" Calc "$work/choice.wire"
if ! "$work/rulec" "$work/choice.wire" --census "$work/choice.census" --emit "$work/choice.c" > "$work/choice.rulec" 2>&1; then
    echo "FAIL: rulec refuses choice.module:"; cat "$work/choice.rulec"; fail=1
elif ! grep -q '^  c:toss  *nondet' "$work/choice.census"; then
    echo "FAIL: rulec does not compile c:toss nondet"; fail=1
else
    $cc -O2 -std=gnu11 -I. -Inative/rule_runtime -Inative/rule_components -DCHOICE_C="\"$work/choice.c\"" "$here/choice_values.c" -o "$work/choice_values"
    values=$("$work/choice_values" | sort | tr '\n' ' ')
    if [ "$values" != "c:heads c:tails " ]; then echo "FAIL: c:toss gives $values, not c:heads c:tails"; fail=1; fi
fi
if "$work/rulec" "$work/choice.wire" --functional --emit "$work/choice.c" > "$work/choice.rulec" 2>&1; then
    echo "FAIL: rulec compiles choice.module as a function"; fail=1
elif ! grep -q 'left side overlaps rule' "$work/choice.rulec"; then
    echo "FAIL: rulec refuses choice.module as a function for another reason:"; cat "$work/choice.rulec"; fail=1
fi

# lambda: the compiled module (every rule as written) against the reading, case by case
L=tests/rulec/lambda
wire "$L/Lambda.module" Calc "$work/Lambda.wire"
"$work/rulec" "$work/Lambda.wire" --cache-constants --emit "$work/lambda.c" --emit-h "$work/lambda_ids.h" 2> "$work/lambda.rulec"
$cc -O2 -std=gnu11 -I. -Inative/rule_runtime -Inative/rule_components -I"$work" \
    "$work/lambda.c" "$here/lam_tcalc.c" native/rule_runtime/rc_rt.c -o "$work/lam_tcalc"
got=$(translate "$L/Lambda.module" "$work/lambda.tcalc" Calc)
case $got in "(tcalc:module-written "*) ;; *) echo "FAIL: Lambda.module is not read: $got"; fail=1 ;; esac
mkdir -p "$work/lambda"
if out=$("$work/lam_tcalc" "$bin" "$work/lambda.tcalc" "$L/cases.txt" "$work/lambda"); then
    printf '%s\n' "$out" | tail -1
else
    printf '%s\n' "$out"; fail=1
fi

# The compiled kernel and its Transform image must be readings of the same
# authored revision; the module regeneration command produces both digests.
mg_digest=$(sed -n '1s/^; source-digest //p' native/megalodon_module/generated/MegalodonKernel.wire)
if [ -z "$mg_digest" ] || [ "$(head -n 1 "$here/megalodon_kernel.tcalc")" != "; source-digest $mg_digest" ]; then
    echo "FAIL: compiled and Transform Megalodon kernels have different module digests" >&2
    exit 1
fi

# Megalodon: calls captured from mgmodule now, and the recorded proof checks
$cc -O2 -std=gnu11 -o "$work/cap_tcalc" "$here/cap_tcalc.c"
mkdir -p "$work/megalodon"
capture=$(mktemp -d "$work/capture.XXXXXX")
RCM_CAPTURE="$capture" "$bin" --lang he tests/rulec/mgmodule/handles.metta > "$work/handles.out" 2>&1
set -- "$capture"/mgm.*.cap
[ -f "$1" ] || { echo "FAIL: mgmodule wrote no capture"; fail=1; }
for c in "handles:$1" "proofs:$here/megalodon_proofs.cap"; do
    if out=$("$work/cap_tcalc" "$bin" "$here/megalodon_kernel.tcalc" "$work/megalodon" "megalodon ${c%%:*}" "${c#*:}"); then
        printf '%s\n' "$out" | tail -1
    else
        printf '%s\n' "$out"; fail=1
    fi
done
rm -f "$capture"/mgm.*.cap
rmdir "$capture"

# GSLT modules: the compiled program of each case, run by tcalc, and the refusals
gslt=$here/gslt
gwork=$work/gslt
mkdir -p "$gwork"
q() { printf '%s' "$1" | sed 's/\\/\\\\/g; s/"/\\"/g'; }   # the contents of a MeTTa string
field() { sed -n "s/^$1 //p" "$2"; }
strings() {   # strings LINES: the lines, in order, as a MeTTa list of strings
    out=LNil
    while IFS= read -r line; do
        [ -n "$line" ] || continue
        out="(LCons \"$(q "$line")\" $out)"
    done <<EOT
$(printf '%s\n' "$1" | sed '1!G;h;$!d')
EOT
    printf '%s' "$out"
}
relations() {   # relations CASE: its "relation NAME T ; T ..." lines as (NAME (T ...)) atoms
    out=LNil
    while IFS= read -r line; do
        [ -n "$line" ] || continue
        out="(LCons (\"$(q "${line%% *}")\" $(strings "$(printf '%s' "${line#* }" | sed 's/ ; /\n/g')")) $out)"
    done <<EOT
$(field relation "$1" | sed '1!G;h;$!d')
EOT
    printf '%s' "$out"
}
policies() {   # policies CASE [SEARCH]: its typing and search lines as a MeTTa list of (AXIS VALUE)
    out=LNil
    t=$(field typing "$1"); [ -n "$t" ] && out="(LCons (typing $t) $out)"
    s=${2:-$(field search "$1")}; [ -n "$s" ] && out="(LCons (search $s) $out)"
    printf '%s' "$out"
}
backed() {   # backed CASE: its relation atoms, after its allocated relations
    out=$(relations "$1")
    for r in $(field allocate "$1"); do out="(LCons (allocate \"$(q "$r")\") $out)"; done
    printf '%s' "$out"
}
reach_program() {   # reach_program CASE OUT KIND [SEARCH]: the reach (or query) program of a case
    cat > "$2.metta" <<EOT
!(import! &self "$root/lib/tcalc_gslt.metta")
!(tcalc:gslt-$3-write-with $(policies "$1" "${4:-}") "$root/$gslt/$(field module "$1")" "" $(strings "$(field supply "$1")") "$(field sort "$1")" "$(q "$(field start "$1")")" $(field depth "$1") $(strings "$(field target "$1")") $(backed "$1") "$2.tcalc")
EOT
    got=$("$bin" "$2.metta" 2>&1 | tail -1)
    case $got in
        "(tcalc:gslt-written "*)
            field marker "$1" | while read -r name pattern; do
                printf '(rule marker.%s (read %s) (make (marker %s)))\n' "$name" "$pattern" "$name"
            done >> "$2.tcalc"
            return 0 ;;
        *) echo "FAIL: $(basename "$2") is not compiled: $got"; return 1 ;;
    esac
}
reach_markers() {   # reach_markers CASE MARKERS: the lines of what a run reached
    printf '%s\n' "$2" | grep -q '(finished true)' || echo "the run does not finish"
    i=0
    for t in $(field target "$1" | sed 's/.*/x/'); do
        i=$((i + 1))
        if printf '%s\n' "$2" | grep -qx "(reached $i)"; then echo "target $i reached"; else echo "target $i not reached"; fi
    done
    if printf '%s\n' "$2" | grep -qx '(stepped)'; then echo "a step fires"; else echo "no step fires"; fi
    field marker "$1" | while read -r name pattern; do
        if printf '%s\n' "$2" | grep -qx "(marker $name)"; then echo "marker $name reached"; else echo "marker $name not reached"; fi
    done
}
greached=0
for c in "$gslt"/*.reach; do
    n=$(basename "$c" .reach)
    reach_program "$c" "$gwork/$n" reach || { fail=1; continue; }
    markers=$("$bin" --lang tcalc --profile budget=10000000 "$gwork/$n.tcalc" 2>&1 \
        | grep -o '(reached [0-9]*)\|(stepped)\|(marker [a-z-]*)\|(finished [a-z]*)' | sort -u)
    reach_markers "$c" "$markers" > "$gwork/$n.out"
    if cmp -s "$gwork/$n.out" "$gslt/$n.expected"; then greached=$((greached + 1));
    else echo "FAIL: $n runs otherwise"; diff "$gslt/$n.expected" "$gwork/$n.out" | head -10; fail=1; fi
done
for c in "$gslt"/*.query; do
    n=$(basename "$c" .query)
    reach_program "$c" "$gwork/$n" query || { fail=1; continue; }
    markers=$("$bin" --lang tcalc --profile budget=10000000 "$gwork/$n.tcalc" 2>&1 \
        | grep -o '(reached [0-9]*)\|(stepped)\|(found)\|(marker [a-z-]*)\|(finished [a-z]*)' | sort -u)
    {
        if printf '%s\n' "$markers" | grep -qx '(found)'; then echo "found"; else echo "not found"; fi
        reach_markers "$c" "$markers"
    } > "$gwork/$n.out"
    if cmp -s "$gwork/$n.out" "$gslt/$n.expected"; then greached=$((greached + 1));
    else echo "FAIL: $n runs otherwise"; diff "$gslt/$n.expected" "$gwork/$n.out" | head -10; fail=1; fi
done
for c in "$gslt"/*.type; do
    n=$(basename "$c" .type)
    cat > "$gwork/$n.metta" <<EOT
!(import! &self "$root/lib/tcalc_gslt.metta")
!(tcalc:gslt-type-write-with $(policies "$c") "$root/$gslt/$(field module "$c")" "" $(strings "$(field context "$c" | tr ' ' '\n')") "$(q "$(field term "$c")")" "$(field sort "$c")" "$gwork/$n.tcalc")
EOT
    got=$("$bin" "$gwork/$n.metta" 2>&1 | tail -1)
    case $got in
        "(tcalc:gslt-written "*) ;;
        *) echo "FAIL: $n is not compiled: $got"; fail=1; continue ;;
    esac
    if "$bin" --lang tcalc --profile budget=10000000 "$gwork/$n.tcalc" 2>&1 | grep -q '(typed)'; then echo "typed"; else echo "not typed"; fi > "$gwork/$n.out"
    if cmp -s "$gwork/$n.out" "$gslt/$n.expected"; then greached=$((greached + 1));
    else echo "FAIL: $n types otherwise"; diff "$gslt/$n.expected" "$gwork/$n.out" | head -10; fail=1; fi
done
for c in "$gslt"/*.lang; do
    n=$(basename "$c" .lang)
    cat > "$gwork/$n.metta" <<EOT
!(import! &self "$root/lib/tcalc_gslt.metta")
!(tcalc:gslt-type-write-language-with $(policies "$c") $(field language "$c") LNil $(field term "$c") "$(field sort "$c")" "$gwork/$n.tcalc")
EOT
    got=$("$bin" "$gwork/$n.metta" 2>&1 | tail -1)
    case $got in
        "(tcalc:gslt-written "*) ;;
        *) echo "FAIL: $n is not compiled: $got"; fail=1; continue ;;
    esac
    if "$bin" --lang tcalc --profile budget=10000000 "$gwork/$n.tcalc" 2>&1 | grep -q '(typed)'; then echo "typed"; else echo "not typed"; fi > "$gwork/$n.out"
    if cmp -s "$gwork/$n.out" "$gslt/$n.expected"; then greached=$((greached + 1));
    else echo "FAIL: $n types otherwise"; diff "$gslt/$n.expected" "$gwork/$n.out" | head -10; fail=1; fi
done
for c in "$gslt"/*.observe; do
    n=$(basename "$c" .observe)
    if [ -n "$(field under "$c")" ]; then call="tcalc:gslt-observe-under $(field under "$c") $(field observe "$c")"
    elif [ -n "$(field policy "$c")" ]; then call="tcalc:gslt-observe-policy $(field observe "$c")"
    else call="tcalc:gslt-observe $(field observe "$c")"; fi
    cat > "$gwork/$n.metta" <<EOT
!(import! &self "$root/lib/tcalc_gslt_observe.metta")
!($call "$root/$gslt/$(field module "$c")" "" $(strings "$(field supply "$c")") "$(field sort "$c")" "$(q "$(field start "$c")")" $(backed "$c"))
EOT
    "$bin" "$gwork/$n.metta" 2>&1 | tail -1 > "$gwork/$n.out"
    if cmp -s "$gwork/$n.out" "$gslt/$n.expected"; then greached=$((greached + 1));
    else echo "FAIL: $n observes otherwise"; diff "$gslt/$n.expected" "$gwork/$n.out" | head -10; fail=1; fi
done
for c in "$gslt"/*.checks; do
    n=$(basename "$c" .checks)
    cat > "$gwork/$n.metta" <<EOT
!(import! &self "$root/lib/tcalc_gslt.metta")
!(tcalc:gslt-checks "$root/$gslt/$(field module "$c")" "")
EOT
    "$bin" "$gwork/$n.metta" 2>&1 | tail -1 > "$gwork/$n.out"
    if cmp -s "$gwork/$n.out" "$gslt/$n.expected"; then greached=$((greached + 1));
    else echo "FAIL: $n checks otherwise"; diff "$gslt/$n.expected" "$gwork/$n.out" | head -10; fail=1; fi
done
for c in "$gslt"/*.classes; do
    n=$(basename "$c" .classes)
    r="$gslt/$(field case "$c").reach"
    if ! reach_program "$r" "$gwork/$n" reach coverage > "$gwork/$n.compiled"; then
        sed -n 's/^FAIL: .* is not compiled: (tcalc:gslt-refused \(.*\))$/refused: \1/p' "$gwork/$n.compiled" > "$gwork/$n.out"
        if cmp -s "$gwork/$n.out" "$gslt/$n.expected"; then greached=$((greached + 1));
        else cat "$gwork/$n.compiled"; diff "$gslt/$n.expected" "$gwork/$n.out" | head -10; fail=1; fi
        continue
    fi
    "$bin" --lang tcalc --profile 'observe=outcomes;budget=50000000' "$gwork/$n.tcalc" > "$gwork/$n.outcome" 2>&1 || true
    python3 - "$gwork/$n.outcome" > "$gwork/$n.out" <<'EOT'
import sys
def atoms(text, head):   # the arguments of the atoms (HEAD ARG ...) of an outcome, as text
    out, i, key = [], 0, '(' + head + ' '
    while (k := text.find(key, i)) >= 0:
        d, j, quoted, args, start = 0, k + len(key), False, [], k + len(key)
        while True:
            c = text[j]
            if quoted:
                if c == '\\': j += 1
                elif c == '"': quoted = False
            elif c == '"': quoted = True
            elif c == '(': d += 1
            elif c == ')':
                if d == 0: break
                d -= 1
            elif c.isspace() and d == 0:
                if text[start:j].strip(): args.append(' '.join(text[start:j].split()))
                start = j + 1
            j += 1
        if text[start:j].strip(): args.append(' '.join(text[start:j].split()))
        out.append(args); i = j + 1
    return out
text = open(sys.argv[1], encoding='utf-8').read()
reached = {(r[0], r[1]) for r in atoms(text, 'successor')}
covered = all((r[0], r[1]) in reached for r in atoms(text, 'spelled'))
print("the representatives' steps reach every class their spellings' steps reach" if covered
      else "a spelling's step reaches a class its representative's steps miss")
EOT
    if cmp -s "$gwork/$n.out" "$gslt/$n.expected"; then greached=$((greached + 1));
    else echo "FAIL: $n compares otherwise"; diff "$gslt/$n.expected" "$gwork/$n.out" | head -10; fail=1; fi
done
for c in "$gslt"/*.run; do
    n=$(basename "$c" .run)
    module="$root/$gslt/$(field module "$c")"
    cat > "$gwork/$n.metta" <<EOT
!(import! &self "$root/lib/tcalc_gslt.metta")
!(tcalc:gslt-run-write "$module" "" LNil "$(field sort "$c")" "$(q "$(field start "$c")")" LNil "$gwork/$n.tcalc")
!(tcalc:gslt-place-text "$module" "" "$(field sort "$c")" "$(q "$(field target "$c")")")
EOT
    "$bin" "$gwork/$n.metta" > "$gwork/$n.compiled" 2>&1
    target=$(tail -1 "$gwork/$n.compiled" | sed 's/^"//; s/"$//; s/\\"/"/g')
    last=$("$bin" --lang tcalc --profile 'step=one;observe=run;budget=1000000' "$gwork/$n.tcalc" 2>&1 | grep '^(state ' | tail -1)
    case $last in
        *"(current $target)"*) echo "the run ends at the target" ;;
        *) echo "the run ends elsewhere" ;;
    esac > "$gwork/$n.out"
    if cmp -s "$gwork/$n.out" "$gslt/$n.expected"; then greached=$((greached + 1));
    else echo "FAIL: $n runs otherwise"; diff "$gslt/$n.expected" "$gwork/$n.out" | head -10; fail=1; fi
done
for c in "$gslt"/*.static; do
    n=$(basename "$c" .static)
    printf '!(import! &self "%s/lib/tcalc_gslt.metta")\n!(tcalc:gslt-static-write "%s/%s/%s" "" LNil "%s/%s.tcalc")\n' \
        "$root" "$root" "$gslt" "$(field module "$c")" "$gwork" "$n" > "$gwork/$n.metta"
    got=$("$bin" "$gwork/$n.metta" 2>&1 | tail -1)
    case $got in
        "(tcalc:gslt-static-written "*) ;;
        *) echo "FAIL: $n is not compiled: $got"; fail=1; continue ;;
    esac
    set -- $(printf '%s' "$got" | sed 's/^(tcalc:gslt-static-written "[^"]*" \(.*\))$/\1/')
    markers=$("$bin" --lang tcalc --profile budget=10000000 "$gwork/$n.tcalc" 2>&1 \
        | grep -o '(wellformed [0-9]*)\|(misformed [0-9]*)\|(finished [a-z]*)' | sort -u) || true
    well=$(printf '%s\n' "$markers" | grep -c '(wellformed ') || true
    mis=$(printf '%s\n' "$markers" | grep -c '(misformed ') || true
    {
        if printf '%s\n' "$markers" | grep -q '(finished true)'; then echo "the run finishes"; else echo "the run does not finish"; fi
        echo "$well of $4 formed terms well-formed"
        echo "$mis of $5 misformed terms accepted"
    } > "$gwork/$n.out"
    if cmp -s "$gwork/$n.out" "$gslt/$n.expected"; then greached=$((greached + 1));
    else echo "FAIL: $n runs otherwise"; diff "$gslt/$n.expected" "$gwork/$n.out" | head -10; fail=1; fi
done
grefused=0
for m in "$gslt"/refused_*.module; do
    n=$(basename "$m" .module)
    printf '!(import! &self "%s/lib/tcalc_gslt.metta")\n!(tcalc:gslt-text "%s/%s" "" LNil reach)\n' \
        "$root" "$root" "$m" > "$gwork/$n.metta"
    expected=$gslt/$n.expected
    if [ ! -s "$expected" ]; then
        echo "FAIL: $n has no refusal oracle"
        fail=1
    elif got=$("$bin" "$gwork/$n.metta" 2>&1) &&
         [ "$got" = "$(printf 'true\n'; cat "$expected")" ]; then
        grefused=$((grefused + 1))
    else
        echo "FAIL: $n: $got"
        fail=1
    fi
done
echo "GSLT modules: $greached runs as expected, $grefused refusals as expected"

[ $fail -eq 0 ] || exit 1
echo "PASS: rule modules read as tcalc programs: readings, refusals, rulec against the reading (lambda, Megalodon); GSLT modules modulo their equations"
