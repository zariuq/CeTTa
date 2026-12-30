// Enumerate inputs only. All answers come from the compiled .module theories.
import assert from "node:assert/strict";
import {spawnSync} from "node:child_process";
import {fileURLToPath} from "node:url";

const term = (head, ...args) => "(" + [JSON.stringify(head), ...args].join(" ") + ")";
const atoms = (...heads) => heads.map(h => term(h));
const call = (name, args) => args.map(x => term(name, x));
const product = (xs, ys, f) => xs.flatMap(x => ys.map(y => f(x, y)));
const pair = (head, xs, ys) => product(xs, ys, (x, y) => term(head, x, y));
const size = goal => (goal.match(/\("/g) ?? []).length - 1 + (goal.match(/\(idx /g) ?? []).length;

// Exact size layers for the finite fragments in the catalogue. Loop is
// deliberately absent. A stuck process is never an empty observation.
function expressions(leaves, unary, binary, ternary, bound) {
    const layers = [[], leaves];
    for (let n = 2; n <= bound; ++n) {
        const out = unary.flatMap(h => call(h, layers[n - 1]));
        for (let i = 1; i < n - 1; ++i) {
            for (const h of binary) out.push(...pair(h, layers[i], layers[n - 1 - i]));
            for (let j = 1; j < n - 1 - i; ++j) {
                for (const h of ternary) {
                    for (const a of layers[i]) for (const b of layers[j])
                        for (const c of layers[n - 1 - i - j]) out.push(term(h, a, b, c));
                }
            }
        }
        layers.push(out);
    }
    return layers.flat();
}

// Every index is introduced by an enclosing binder. A scope is represented
// by the same native binding:scope as in tests/gslt/petta/lambda.metta.
function closed(n, depth = 0) {
    if (n === 1) return [...atoms("Ok", "Err"), ...Array.from({length: depth}, (_, i) => "(idx " + i + ")")];
    const out = closed(n - 1, depth + 1).map(body => term("Lam", "(binding:scope " + body + ")"));
    for (let i = 1; i < n - 1; ++i)
        out.push(...pair("App", closed(i, depth), closed(n - 1 - i, depth)));
    return out;
}

const [red, blue] = atoms("Red", "Blue");
const colours = [red, blue];
const levels = atoms("A", "B", "C");
const tags = expressions(atoms("A", "B"), [], ["Pair"], [], 3);
const positions = expressions(levels, [], ["Two"], [], 3);
const lists = [term("Nil")];
lists.push(...pair("Cons", colours, lists));
lists.push(...pair("Cons", colours, lists.slice(1)));
const bits = atoms("Off", "On");
const questions = {
    Limits: [...call("flip", bits), ...call("back", bits), ...pair("same", bits, bits), ...pair("other", bits, bits)],
    Choice: call("value", expressions([...colours, term("None")], ["Once", "Collapse"], ["Either", "Else"], [], 3)),
    Evaluation: call("value", expressions([...colours, ...atoms("None", "True", "False")], ["Quote", "Eval"], ["Either"], ["If"], 4)),
    Aliases: call("value", expressions([...colours, ...atoms("None", "True", "False")], ["Frame", "Eval"], ["Either"], ["Unless"], 4)),
    Movement: [...["leads", "stuck", "far"].flatMap(h => call(h, positions)), ...call("opens", call("Box", positions))],
    Scopes: ["copy", "both", "choice", "leak"].flatMap(h => call(h, tags)),
    Binders: call("step", [1, 2, 3, 4].flatMap(n => closed(n))),
    Ledgers: ["agree", "left", "right"].flatMap(h => call(h, tags)),
    Mimics: call("value", [...call("Superpose", lists), ...pair("Call", colours, lists)])
};

// Minimum distinguishing input size, counting constructors and variable
// occurrences, excluding the judgment. null means no difference on this domain.
const minima = {
    Limits: ["Flip", {Mirror: 2, Shadow: 2}],
    Choice: ["Choices", {Accountant: 1, Optimist: 1, Understudy: 3, Pickpocket: 2, Bureaucrat: null}],
    Evaluation: ["Small", {Shredder: 2, Sleepwalker: 2, Gambler: 4}],
    Aliases: ["Backwards", {Forgery: 2}],
    Movement: ["Steps", {Lenient: 2, Shortcut: 1, Both: 1, Stutter: 1}],
    Scopes: ["Notebook", {Graffiti: 1, Amnesiac: 1, Gossip: 1}],
    Binders: ["Lambda", {Brood: 2, Narcissus: 4}],
    Ledgers: ["Books", {Overpaid: 1, Overdrawn: 1, Balanced: 1, Laundered: 1}],
    Mimics: ["Stock", {Echo: 4, Diet: null, Food: null, Fed: 5}]
};

// Read the ground fragment printed by search.metta. Bag order is free at
// every depth. Preserve all occurrences, every index and other field order.
// For comparing syntax aliases, transport Frame and Unless back to Small.
function normal(text, aliases = false) {
    const tokens = text.match(/\(|\)|[^\s()]+/g);
    let at = 0;
    function read() {
        let head = tokens[at++];
        assert(head && head !== ")", text);
        if (head !== "(") {
            assert(/^(true|True|\d+)$/.test(head), "Unexpected atom in " + text);
            return head === "true" ? "True" : head;
        }
        head = tokens[at++];
        assert(/^(HashBag|binding:scope|idx|"\w+")$/.test(head), "Unexpected head in " + text);
        const fields = [];
        while (tokens[at] !== ")") fields.push(read());
        ++at;
        if (head === "HashBag" || head === '"Bag"') fields.sort();
        if (aliases && head === '"Frame"') head = '"Quote"';
        if (aliases && head === '"Unless"') {
            assert.equal(fields.length, 3);
            head = '"If"';
            [fields[1], fields[2]] = [fields[2], fields[1]];
        }
        return "(" + [head, ...fields].join(" ") + ")";
    }
    const result = read();
    assert.equal(at, tokens.length, text);
    return result;
}

const counts = {Limits: 12, Choice: 39, Evaluation: 375, Aliases: 375, Movement: 48,
                Scopes: 24, Binders: 39, Ledgers: 18, Mimics: 21};
const args = process.argv.slice(2);
const full = args.length === 1 && args[0] === "--all";
const families = args.length && !full ? args : Object.keys(questions);
const targets = new Map();
const data = families.map(family => {
    assert(Object.hasOwn(questions, family), "Unknown family " + family);
    const goals = questions[family];
    assert.equal(goals.length, counts[family]);
    assert.equal(new Set(goals).size, goals.length);
    goals.sort((a, b) => size(a) - size(b));
    const [base, variants] = minima[family];
    for (const name of [base, ...Object.keys(variants)]) {
        assert(!targets.has(name), "Repeated theory " + name);
        targets.set(name, goals);
    }
    const indexed = goals.map((g, i) => "(" + i + " " + g + ")");
    return term(family, "(" + indexed.join(" ") + ")");
});

function run(lang, file, ...inputs) {
    const result = spawnSync(process.env.CETTA ?? "./cetta", [
        "--quiet", "--no-results", "--lang", lang, "--profile", "extended",
        "tests/gslt/zoo/" + file + ".metta", ...inputs
    ], {cwd: fileURLToPath(new URL("../../../", import.meta.url)), encoding: "utf8"});
    if (result.error) throw result.error;
    assert.equal(result.status, 0, (result.signal ?? "") + result.stderr + result.stdout.slice(-600));
    assert.equal(result.stderr, "");
    assert(result.stdout.trim(), lang + " " + file +
        ".metta gave no observations. Rerun without --no-results to expose evaluator diagnostics.");
    return result.stdout.trim().split("\n");
}

// Check whole transcripts. A silent exit, missing case, duplicate success,
// unexpected diagnostic or malformed answer must fail the run.
function fixed(lang) {
    const rows = {Limits: 8, Choice: 13, Evaluation: 12, Aliases: 7, Movement: 8,
                  Scopes: 6, Binders: 5, Ledgers: 7, Mimics: 13};
    const plans = ["(ZOO zoo:audit-family " + families.length + ")"];
    const cases = ["(ZOO zoo:test-family " + families.length + ")"];
    let n = 0;
    for (const f of families) {
        const worlds = 1 + Object.keys(minima[f][1]).length;
        const prefix = '(PASS "' + f + '" ' + worlds;
        plans.push(prefix + ")");
        cases.push(prefix + " " + rows[f] + ")");
        n += worlds * rows[f];
    }
    assert.deepEqual(run(lang, "audit").sort(), plans.sort());
    console.log("PASS", lang, targets.size, "declaration checks");
    assert.deepEqual(run(lang, "check").sort(), cases.sort());
    assert.deepEqual(run(lang, "limits"), ["(PASS limits 9)"]);
    console.log("PASS", lang, n, "fixed bags and 9 compiler outcomes");
    assert.deepEqual(run(lang, "substitution"), [
        '(PASS substitution (96 96 96 96) (("False") ("False") ("False") ("True")))'
    ]);
    console.log("PASS", lang, "4 binder combinations and 384 bags");
    assert.deepEqual(run(lang, "selection"), ["(PASS selection 5 (13 13 13 13 13))"]);
    console.log("PASS", lang, "5 selection plans and 65 selected bags");
}

function observe(lang) {
    const outputs = new Map();
    const summaries = new Set();
    for (const [name, goals] of targets) outputs.set(name, Array(goals.length).fill(null));
    for (const line of run(lang, "search", ...data)) {
        const done = /^\(searched "(\w+)" (\d+) (\d+)\)$/.exec(line);
        if (done) {
            const [, family, worlds, goals] = done;
            assert(families.includes(family) && !summaries.has(family), line);
            assert.equal(+worlds, 1 + Object.keys(minima[family][1]).length);
            assert.equal(+goals, questions[family].length);
            summaries.add(family);
            continue;
        }
        const row = /^\(answer "(\w+)" (\d+) (\(HashBag(?: .*)?\))\)$/.exec(line);
        assert(row, "Unexpected output " + line.slice(0, 400));
        const [, name, index, bag] = row;
        const answers = outputs.get(name);
        assert(answers && +index < answers.length && answers[index] === null, line);
        answers[index] = normal(bag);
    }
    assert.equal(summaries.size, families.length);
    for (const [name, answers] of outputs)
        assert(!answers.includes(null), "Missing answer for " + name);
    return outputs;
}

// The extra Pickpocket rule makes Collapse c return both c and Bag(c).
// An enclosing once can choose either. These four queries are the only
// such ties among the enumerated inputs. Check both choices explicitly.
const ties = new Map();
for (const c of colours) {
    const inside = term("Collapse", c);
    const alternatives = [c, term("Bag", c)];
    const all = term("Bag", ...alternatives);
    const bag = (...values) => normal("(HashBag " + values.join(" ") + ")");
    ties.set(term("value", term("Once", inside)), alternatives.map(x => bag(x)));
    ties.set(term("value", term("Collapse", inside)), alternatives.map(x => bag(x, all)));
}

function check(lang, answers, verbose) {
    let total = 0;
    for (const family of families) {
        const [base, variants] = minima[family];
        const goals = questions[family];
        const original = answers.get(base);
        total += goals.length * (Object.keys(variants).length + 1);
        if (verbose) console.log(family, "—", goals.length, "questions");
        for (const [name, expected] of Object.entries(variants)) {
            const actual = answers.get(name);
            const first = original.findIndex((a, i) => a !== actual[i]);
            const found = first < 0 ? null : size(goals[first]);
            assert.equal(found, expected, name + " first differs on " + (goals[first] ?? "nothing"));
            if (!verbose) continue;
            if (first < 0) console.log(" ", name, "agrees throughout this fragment");
            else console.log(" ", name, goals[first], original[first], "→", actual[first]);
        }
    }
    if (answers.has("Pickpocket")) {
        for (const [goal, allowed] of ties) {
            const got = answers.get("Pickpocket")[questions.Choice.indexOf(goal)];
            assert(allowed.includes(got), lang + " expected one of " + allowed + " on " + goal + ", got " + got);
        }
    }
    if (answers.has("Small") && answers.has("Backwards")) {
        const small = new Map(questions.Evaluation.map((q, i) => [q, answers.get("Small")[i]]));
        questions.Aliases.forEach((q, i) =>
            assert.equal(normal(answers.get("Backwards")[i], true), small.get(normal(q, true)), q));
        console.log("PASS", lang, small.size, "questions through both spellings");
    }
    console.log("PASS", lang, total, "observations");
}

const hosts = process.env.CETTA_LANG ? [process.env.CETTA_LANG] : ["petta", "he"];
if (full) for (const host of hosts) fixed(host);
const first = observe(hosts[0]);
check(hosts[0], first, true);
if (hosts.length > 1) {
    const other = observe(hosts[1]);
    check(hosts[1], other, false);
    for (const [name, goals] of targets) {
        goals.forEach((q, i) => {
            if (name === "Pickpocket" && ties.has(q)) return;
            assert.equal(first.get(name)[i], other.get(name)[i], name + " " + q);
        });
    }
    console.log("PASS PeTTa and HE agree on every deterministic bag");
}
