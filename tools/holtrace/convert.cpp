// HOLTrace 1 to ordinary HOLR. Plan lifetimes on target identifiers,
// where repeated claims and repeated type witnesses may be aliases.
#include "hol_replay.h"
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <memory>
#include <set>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <zstd.h>
using Id = uint32_t;
using Text = std::string_view;
constexpr Id invalid = UINT32_MAX, atom = invalid - 1, variable = invalid - 2, binder = 1u << 31;
static void check(bool accepted, const char *reason) {
    if (!accepted)
        throw std::runtime_error(reason);
}

// Fixed-size segments keep earlier entries stable while growing.
template <class T> struct Table {
    std::vector<std::unique_ptr<T[]>> pages;
    Id length = 0;
    Id push(T x) {
        check(length < binder - 1, "table size outside supported range");
        if (!(length % 16384))
            pages.push_back(std::make_unique<T[]>(16384));
        Id i = length++;
        (*this)[i] = x;
        return i;
    }
    T &operator[](Id i) {
        check(i < length, "missing table entry");
        return pages[i / 16384][i % 16384];
    }
};

struct Source {
    std::ifstream file;
    std::vector<char> in, output;
    ZSTD_DCtx *decoder = nullptr;
    ZSTD_inBuffer compressed{};
    size_t pos = 0, used = 0;
    bool ended = false, readAny = false;
    explicit Source(const std::string &path)
        : file(path, std::ios::binary), in(1 << 18), output(1 << 18) {
        check(bool(file), "cannot read input");
        if (path.size() >= 4 && path.substr(path.size() - 4) == ".zst") {
            decoder = ZSTD_createDCtx();
            check(decoder, "no decompressor");
            check(!ZSTD_isError(ZSTD_DCtx_setParameter(decoder, ZSTD_d_windowLogMax, 28)),
                  "invalid zstd setting");
        }
    }
    ~Source() { ZSTD_freeDCtx(decoder); }
    bool refill() {
        pos = used = 0;
        if (!decoder) {
            file.read(output.data(), output.size());
            used = file.gcount();
            check(!file.bad(), "input error");
            return used > 0;
        }
        while (!used) {
            if (compressed.pos == compressed.size) {
                file.read(in.data(), in.size());
                check(!file.bad(), "zstd read failed");
                if (!file.gcount()) {
                    check(ended && readAny, "truncated zstd stream");
                    return false;
                }
                compressed = {in.data(), static_cast<size_t>(file.gcount()), 0};
            }
            ZSTD_outBuffer out{output.data(), output.size(), 0};
            auto status = ZSTD_decompressStream(decoder, &out, &compressed);
            check(!ZSTD_isError(status), "bad zstd frame");
            readAny = true;
            ended = (status == 0);
            used = out.pos;
        }
        return true;
    }
    bool line(std::string &text) {
        text.clear();
        for (;;) {
            if (pos == used && !refill()) {
                check(text.empty(), "no terminating LF");
                return false;
            }
            const char *from = output.data() + pos;
            auto split = static_cast<const char *>(std::memchr(from, '\n', used - pos));
            size_t len = split ? size_t(split - from) : used - pos;
            check(text.size() + len < (1u << 24), "line limit");
            text.append(from, len);
            pos += len;
            if (split) {
                ++pos;
                return true;
            }
        }
    }
};

struct Fields {
    Text input;
    static int digit(char c) {
        if (c >= '0' && c <= '9')
            return c - '0';
        if (c >= 'A' && c <= 'V')
            return c - 'A' + 10;
        return -1;
    }
    static unsigned width(Id i) {
        unsigned digits = 1;
        while (i >= 32) {
            ++digits;
            i /= 32;
        }
        return digits;
    }

    // HOLTrace 1 numbers. Only an arity uses the absolute-only context.
    // The ten most recent IDs use single-character references. Older IDs
    // use the shorter spelling, with a tie resolved in favor of a minus.
    Id number(Id next, bool raw = false) {
        check(input.size(), "missing operand");
        size_t delta = Text("!@#$%^&*()").find(input.front());
        if (delta != Text::npos) {
            check(!raw && delta < next, "invalid relative id");
            input.remove_prefix(1);
            return next - 1 - Id(delta);
        }
        bool minus = input.front() == '-';
        if (minus)
            input.remove_prefix(1);
        check(!input.empty() && digit(input.front()) >= 0, "expected base32 id");
        check(input.front() != '0' || input.size() == 1 || digit(input[1]) < 0,
              "leading zero in base32 integer");
        Id value = 0;
        while (!input.empty() && digit(input.front()) >= 0) {
            Id k = digit(input.front());
            check(value <= (invalid - k) / 32, "id overflow");
            input.remove_prefix(1);
            value = value * 32 + k;
        }
        // The delimiter depends on the next argument's first byte.
        // A text argument starting with a space retains that space.
        if (!input.empty() && input.front() == ' ') {
            check(input.size() > 1 && (digit(input[1]) >= 0 || input[1] == ' '),
                  "unnecessary integer separator");
            input.remove_prefix(1);
        }
        if (minus) {
            check(!raw && value <= next, "relative id underflow");
            value = next - value;
        }
        check(raw || value < next, "future id");
        if (!raw) {
            Id distance = next - value;
            check(distance > 10, "expected single-character relative id");
            bool relative = width(distance) + 1 <= width(value);
            check(minus == relative, "noncanonical base32 reference");
        }
        return value;
    }
    std::string name() {
        check(!input.empty() && input.size() <= 1048576, "missing or oversized name");
        std::string text(input);
        input = {};
        return text;
    }
};

struct Writer {
    std::ofstream out;
    uint64_t records = 0, checksum = 14695981039346656037ULL;
    std::unordered_map<std::string, Id> names;
    explicit Writer(const std::string &path, HolAxiomPolicy policy) : out(path, std::ios::binary) {
        check(bool(out), "output unavailable");
        HolWriter *head = hol_writer_new(0, policy);
        check(head, "no native writer");
        size_t len;
        const uint8_t *p = hol_writer_data(head, &len);
        check(p && len == 44, "unexpected HOLR version");
        for (size_t j = 0; j < len; ++j)
            put(p[j]);
        hol_writer_free(head);
    }
    void put(uint8_t b) {
        out.put(char(b));
        checksum = (checksum ^ b) * 1099511628211ULL;
    }
    void number(uint64_t n) {
        while (n > 127) {
            put((n & 127) | 128);
            n >>= 7;
        }
        put(n);
    }
    void op(uint8_t opcode, std::initializer_list<uint64_t> args = {}) {
        ++records;
        put(opcode);
        for (auto n : args)
            number(n);
    }
    Id name(const std::string &s) {
        auto [p, inserted] = names.emplace(s, names.size());
        if (inserted) {
            op(HOLR_NAME, {s.size()});
            for (unsigned char c : s)
                put(c);
        }
        return p->second;
    }
    void finish() {
        uint64_t hash = checksum;
        put(HOLR_END);
        number(records);
        for (int i = 0; i < 8; i++) {
            put(uint8_t(hash));
            hash >>= 8;
        }
        out.flush();
        check(bool(out), "output failure");
    }
};

struct Ty {
    bool variable;
    std::string head;
    std::vector<Id> args;
    bool operator<(const Ty &o) const {
        return std::tie(variable, head, args) < std::tie(o.variable, o.head, o.args);
    }
};
struct Tm {
    Id type, fn, arg;
};
struct Plan {
    Table<Id> typeLast, termLast, proofLast;
    Table<Id> proofs, claims;
    std::vector<Id> second, inserted, claimsExtra;
    bool choice = false, infinity = false;
    Id finalClaim = 0;
    Id aliases = 0;
    Id metadata = 0;
    Id typeBase() const { return choice ? 4 : 0; }
    Id targetTerm(Id i) const {
        return i + Id(std::upper_bound(inserted.begin(), inserted.end(), i) - inserted.begin());
    }
    void bootstrap(Writer &w, bool drop) const {
        if (infinity)
            w.op(HOLR_NEW_TYPE, {w.name("ind"), 0});
        if (choice) {
            auto a = w.name("A"), b = w.name("bool"), f = w.name("fun"), sel = w.name("@");
            w.op(HOLR_TYVAR, {a});
            w.op(HOLR_TYAPP, {b, 0});
            w.op(HOLR_TYAPP, {f, 2, 0, 1});
            w.op(HOLR_TYAPP, {f, 2, 2, 0});
            w.op(HOLR_NEW_CONSTANT, {sel, 3});
            if (drop)
                for (Id j = 0; j < 4; ++j)
                    w.op(HOLR_DROP_TYPE, {j});
        }
    }
};

struct Typed {
    std::map<Ty, Id> canonical;
    std::vector<Ty> types;
    std::vector<Id> raw;
    Table<Tm> terms;
    std::unordered_map<std::string, Id> names;
    Id symbol(const std::string &s) { return names.emplace(s, names.size()).first->second; }
    void add(bool var, const std::string &head, const std::vector<Id> &args) {
        Ty t{var, head, {}};
        for (auto i : args)
            t.args.push_back(raw.at(i));
        auto [it, own] = canonical.emplace(t, types.size());
        if (own)
            types.push_back(t);
        raw.push_back(it->second);
    }
    void compound(char tag, Id ty, Id left, Id right) {
        auto id = raw.at(ty);
        const auto &arrow = types.at(tag == 'e' ? terms[left].type : id);
        check(!arrow.variable && arrow.head == "fun" && arrow.args.size() == 2, "expected arrow");
        if (tag == 'e') {
            check(arrow.args[0] == terms[right].type && arrow.args[1] == id,
                  "wrong COMB type annotation");
        } else {
            check(terms[left].fn == variable, "nonvariable binder");
            check(arrow.args[0] == terms[left].type && arrow.args[1] == terms[right].type,
                  "wrong ABS type annotation");
        }
        terms.push({id, left | (tag == 'f' ? binder : 0), right});
    }
    void definition(Id i, const std::string &s) {
        auto t = terms[i];
        check(t.fn < binder && terms[t.fn].fn < binder, "bad definition shape");
        const auto &lhs = terms[terms[t.fn].arg], &eq = terms[terms[t.fn].fn];
        check(lhs.fn == variable && lhs.arg == symbol(s) && eq.fn == atom && eq.arg == symbol("="),
              "wrong definition annotation");
    }
    Id witness(Id rep, Id predicate, Id claim, const std::vector<std::string> &fields) {
        auto conclusion = terms[claim];
        check(conclusion.fn < binder && terms[conclusion.arg].type == raw.at(rep),
              "bad witness type");
        std::unordered_set<Id> seen, tys;
        std::set<std::string> vars;
        std::vector<Id> more{predicate};
        while (!more.empty()) {
            Id i = more.back();
            more.pop_back();
            if (!seen.insert(i).second)
                continue;
            const auto &t = terms[i];
            if (t.fn < variable) {
                more.push_back(t.fn & ~binder);
                more.push_back(t.arg);
            }
            std::vector<Id> path{t.type};
            while (!path.empty()) {
                Id j = path.back();
                path.pop_back();
                if (!tys.insert(j).second)
                    continue;
                const auto &a = types[j];
                if (a.variable)
                    vars.insert(a.head);
                path.insert(path.end(), a.args.begin(), a.args.end());
            }
        }
        check(std::equal(vars.begin(), vars.end(), fields.begin() + 3, fields.end()),
              "bad type parameters");
        return conclusion.arg;
    }
};

struct Pass {
    Plan &p;
    Writer *w;
    bool all, drops;
    Id line = 0, nt = 0, nm = 0, nh = 0, na = 0, nout = 0, inf = 0, pending = invalid;
    uint64_t checks = 0, dropped = 0, labels = 0;
    Typed typed;
    std::set<std::string> labelled;
    std::vector<std::pair<int, Id>> touched;
    std::vector<Id> args;
    Pass(Plan &p, Writer *w, bool all, bool drops) : p(p), w(w), all(all), drops(drops) {}
    void touch(int k, Id key) {
        if (w) {
            if (drops)
                touched.emplace_back(k, key);
        } else
            (k == 0 ? p.typeLast : k == 1 ? p.termLast : p.proofLast)[key] = line;
    }
    void emitDrops() {
        for (auto [k, j] : touched) {
            auto &last = (k == 0 ? p.typeLast : k == 1 ? p.termLast : p.proofLast)[j];
            if (last == line) {
                w->op(HOLR_DROP_TYPE + k, {k == 0 ? p.typeBase() + j : k == 1 ? p.targetTerm(j) : j});
                ++dropped;
                last = 0;
            }
        }
        touched.clear();
    }
    Id newOutput() {
        if (!w)
            p.proofLast.push(line);
        touch(2, nout);
        return nout++;
    }
    void parse(Text row) {
        check(row.size() && std::all_of(row.begin(), row.end(),
                                        [](unsigned char c) { return c >= 32 && c <= 126; }),
              "invalid line");
        char code = row.front();
        Fields f{row.substr(1)};
        auto type = [&] {
            Id i = f.number(nt);
            touch(0, i);
            return i;
        };
        auto term = [&] {
            Id i = f.number(nm);
            touch(1, i);
            return i;
        };
        auto theorem = [&] {
            Id i = f.number(nh);
            touch(2, p.proofs[i]);
            return i;
        };
        auto ty = [&](Id i) { return p.typeBase() + i; };
        auto tm = [&](Id i) { return p.targetTerm(i); };
        auto th = [&](Id i) { return p.proofs[i]; };
        args.clear();
        switch (code) {
        case 'a':
        case 'b': {
            if (code == 'b') {
                Id ar = f.number(0, true);
                check(ar <= 1048576 && ar <= f.input.size(), "invalid arity");
                while (ar--)
                    args.push_back(type());
            }
            auto s = f.name();
            if (!w) {
                if (code == 'b' && s == "ind")
                    p.infinity = true;
                typed.add(code == 'a', s, args);
                p.typeLast.push(line);
            } else {
                Id id = w->name(s);
                if (code == 'a')
                    w->op(HOLR_TYVAR, {id});
                else {
                    w->op(HOLR_TYAPP, {id, args.size()});
                    for (Id i : args)
                        w->number(ty(i));
                }
            }
            touch(0, nt++);
            break;
        }
        case 'c':
        case 'd':
        case 'e':
        case 'f': {
            Id typ = type();
            if (code == 'c' || code == 'd') {
                auto s = f.name();
                if (!w) {
                    typed.terms.push(
                        {typed.raw.at(typ), code == 'c' ? atom : variable, typed.symbol(s)});
                    if (code == 'c' && s == "@")
                        p.choice = true;
                } else
                    w->op(code == 'c' ? HOLR_CONST : HOLR_VAR, {w->name(s), ty(typ)});
            } else {
                Id l = term(), r = term();
                if (!w)
                    typed.compound(code, typ, l, r);
                else
                    w->op(code == 'e' ? HOLR_COMB : HOLR_ABS, {tm(l), tm(r)});
            }
            if (!w)
                p.termLast.push(line);
            touch(1, nm++);
            break;
        }
        case 't': {
            check(pending != invalid, "claim without an inference");
            while (f.input.size())
                args.push_back(term());
            check(!args.empty(), "empty claim");
            if (!w) {
                if (nh && p.proofs[nh - 1] == pending)
                    ++p.aliases;
                p.proofs.push(pending);
                p.claims.push(args.back());
                p.finalClaim = line;
            } else {
                check(p.proofs[nh] == pending, "changed proof claim");
                if (all || line == p.finalClaim) {
                    w->op(HOLR_EXPECT_ALPHA, {pending, args.size() - 1});
                    for (auto i : args)
                        w->number(tm(i));
                    ++checks;
                }
                if (line == p.finalClaim)
                    w->op(HOLR_EMIT, {pending});
            }
            ++nh;
            touch(2, pending);
            break;
        }
        case '/': {
            Id h = theorem();
            auto s = f.name();
            check(labelled.insert(s).second, "duplicate theorem name");
            if (w)
                w->op(HOLR_LABEL, {th(h), w->name(s)});
            ++labels;
            break;
        }
        case 'X':
        case 'U':
        case 'R':
        case 'B':
        case 'C': {
            Id t = term();
            int op = code == 'R'   ? HOLR_REFL
                     : code == 'U' ? HOLR_ASSUME
                     : code == 'B' ? HOLR_BETA
                     : code == 'C' ? HOLR_NEW_DEFINITION
                                   : HOLR_NEW_AXIOM;
            if (code == 'C') {
                auto name = f.name();
                if (!w)
                    typed.definition(t, name);
            }
            if (w)
                w->op(op, {tm(t)});
            pending = newOutput();
            ++inf;
            break;
        }
        case 'V':
        case 'Z':
        case 'E':
        case 'P': {
            Id a = theorem(), b = theorem();
            int op = code == 'V'   ? HOLR_TRANS
                     : code == 'Z' ? HOLR_DEDUCT
                     : code == 'E' ? HOLR_MK_COMB
                                   : HOLR_EQ_MP;
            if (w)
                w->op(op, {th(a), th(b)});
            pending = newOutput();
            ++inf;
            break;
        }
        case 'F': {
            Id a = term(), b = theorem();
            if (w)
                w->op(HOLR_ABS_RULE, {tm(a), th(b)});
            pending = newOutput();
            ++inf;
            break;
        }
        case 'S':
        case 'T': {
            Id h = theorem();
            bool subst = (code == 'S');
            while (f.input.size())
                args.push_back(subst ? term() : type());
            check(args.size() % 2 == 0, "odd substitution list");
            if (w) {
                w->op(subst ? HOLR_INST : HOLR_INST_TYPE, {args.size() / 2});
                for (size_t j = 0; j < args.size(); j += 2) {
                    auto old = args[j], v = args[j + 1];
                    w->number(subst ? tm(v) : ty(v));
                    w->number(subst ? tm(old) : ty(old));
                }
                w->number(th(h));
            }
            pending = newOutput();
            ++inf;
            break;
        }
        case 'A': {
            Id rep = type(), pred = term(), h = theorem();
            auto tail = f.input;
            f.input = {};
            check(tail.size() > 1 && tail.front() == ']' && tail.back() == ']',
                  "bad type declaration header");
            tail.remove_prefix(1);
            std::vector<std::string> parts;
            while (!tail.empty()) {
                auto j = tail.find(']');
                check(j != Text::npos && j > 0, "empty type declaration name");
                parts.emplace_back(tail.substr(0, j));
                tail.remove_prefix(j + 1);
            }
            check(parts.size() >= 3, "missing type declaration names");
            if (!w) {
                auto arg = typed.witness(rep, pred, p.claims[h], parts);
                p.inserted.push_back(nm);
                p.claimsExtra.push_back(arg);
            }
            Id arg = p.claimsExtra.at(na);
            touch(1, arg);
            if (w) {
                // Pin the predicate and witness argument independently of D
                // and of the decision to check intermediate t annotations.
                w->op(HOLR_COMB, {tm(pred), tm(arg)});
                w->op(HOLR_EXPECT_ALPHA, {th(h), 0, nm + na});
                ++p.metadata;
                if (drops) {
                    w->op(HOLR_DROP_TERM, {nm + na});
                    ++dropped;
                }
                w->op(HOLR_NEW_TYPEDEF,
                      {w->name(parts[0]), w->name(parts[1]), w->name(parts[2]), th(h)});
            }
            pending = newOutput();
            auto other = newOutput();
            if (!w)
                p.second.push_back(other);
            ++na;
            ++inf;
            break;
        }
        case 'D': {
            Id i = f.number(na);
            pending = p.second.at(i);
            touch(2, pending);
            ++inf;
            break;
        }
        case ',':
        case ';':
            throw std::runtime_error("ProofTrace reconstruction metadata is unsupported");
        default:
            throw std::runtime_error("unsupported trace opcode");
        }
        check(f.input.empty(), "trailing operand");
        if (w && drops)
            emitDrops();
    }
    void run(const std::string &path) {
        Source input(path);
        std::string row;
        check(input.line(row) && row == "HOLTrace 1", "bad trace header");
        if (w)
            p.bootstrap(*w, drops);
        while (input.line(row)) {
            check(line != invalid, "line overflow");
            ++line;
            if (!(line % 20000000u))
                std::cerr << (w ? "emitted" : "planned") << " line=" << line << " terms=" << nm
                          << " claims=" << nh << "\n";
            try {
                parse(row);
            } catch (const std::exception &e) {
                throw std::runtime_error("line " + std::to_string(line + 1) + ": " + e.what());
            }
        }
        check(nh > 0, "no theorem");
        if (w)
            check(p.typeLast.length == nt && p.termLast.length == nm && p.proofs.length == nh &&
                      p.proofLast.length == nout && p.second.size() == na,
                  "changed trace shape");
    }
};

int main(int argc, char **argv) {
    if (argc != 6) {
        std::cerr << "trace_to_holr input.50 output.holr all|final drop|keep standard|sealed|open\n";
        return 2;
    }
    try {
        std::string mode = argv[3], churn = argv[4], policy = argv[5];
        check(mode == "all" || mode == "final", "unknown check mode");
        check(churn == "drop" || churn == "keep", "unknown drop mode");
        check(policy == "standard" || policy == "sealed" || policy == "open", "unknown axiom policy");
        Plan p;
        Pass(p, nullptr, mode == "all", churn == "drop").run(argv[1]);
        Writer w(argv[2], policy == "sealed"     ? HOL_AXIOMS_SEALED
                          : policy == "standard" ? HOL_AXIOMS_STANDARD
                                                 : HOL_AXIOMS_OPEN);
        Pass emit(p, &w, mode == "all", churn == "drop");
        emit.run(argv[1]);
        w.finish();
        std::cout << "records=" << w.records << " lines=" << emit.line << " types=" << emit.nt
                  << " terms=" << emit.nm << " outputs=" << emit.nout << " inferences=" << emit.inf
                  << " claims=" << emit.nh << " checked=" << emit.checks
                  << " witnesses=" << p.metadata << " typedefs=" << emit.na
                  << " drops=" << emit.dropped << " repeated=" << p.aliases
                  << " labels=" << emit.labels << "\n";
        return 0;
    } catch (const std::exception &e) {
        std::cerr << "conversion refused: " << e.what() << "\n";
        return 3;
    }
}
