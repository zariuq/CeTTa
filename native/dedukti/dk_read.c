/* Reads .dk files and checks their entries one after the other. The language
 * is the one of langdef/dedukti/DkSyntax.module.
 *
 * A word is the longest run of the characters that a name may have, so
 * "a->b" is one name and an arrow needs spaces around it. A module name with
 * a dot and a word after it is one name, too. Comments nest. */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include "native/dedukti/dk_kernel.h"

#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

typedef enum {
    T_END, T_NAME, T_QUALIFIED, T_STRING, T_DOT, T_COMMA, T_COLON, T_SAME, T_DEFINED, T_ARROW, T_FAT, T_RULE,
    T_OPEN, T_CLOSE, T_SQUARE, T_UNSQUARE, T_BRACE, T_UNBRACE,
    T_TYPE, T_DEF, T_DEFAC, T_DEFACU, T_INJECTIVE, T_THM, T_PRIVATE, T_REQUIRE, T_ASSERT, T_ASSERTNOT,
    T_CHECK, T_CHECKNOT, T_EVAL, T_INFER, T_PRINT, T_GDT, T_MODULE, T_PRAGMA
} Token;

typedef struct Module {
    struct Module *next;
    DkTerm name;
    bool read;                      /* or still being read */
    uint64_t entries;
    DkTerm *visible;                /* what its file has asked for */
    size_t visible_count;
} Module;

/* The variables of a rule, and behind them its places {t}. */
typedef struct {
    DkTerm *names, *types, *values;
    uint32_t count, room, unnamed;
} Slots;

/* A binder has a name, or zero, and can hide another one with the same name. */
typedef struct {
    DkTerm name;
    uint32_t hidden;                /* the entry of that one in `innermost` */
} Binder;

typedef struct Reader {
    DkKernel *k;
    const DkOptions *options;
    Module **modules, *module;
    const char *folder;
    size_t folder_length;
    const char *p, *end;
    unsigned line, token_line;
    Token token;
    DkTerm name, qualifier;         /* of the token */
    Binder *scope;                  /* the binders around */
    uint32_t depth, room;
    TcTermMemo innermost;           /* a name -> how many binders there are with its innermost one */
    uint32_t outside;               /* so many binders cannot be cited now */
    const Slots *slots;             /* of the rule that is being read */
} Reader;

static bool refuse(Reader *r, const char *what) {
    return dk_fail(r->k, DK_REFUSED, "line %u: %s", r->token_line, what);
}

static bool letter(unsigned char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') ||
           (c && strchr("_!?'+*~&^@=$%/<|-\\>", c));
}
static bool module_letter(unsigned char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_';
}

static DkTerm word(Reader *r, const char *s, size_t n) {
    DkTerm t = tc_symbol(r->k->terms, s, n);
    if (!t) dk_fail(r->k, DK_LIMIT, "memory");
    return t;
}

/* The end of "...|}" that begins behind "{|", or null. */
static const char *quoted(Reader *r, const char *s) {
    for (; s + 1 < r->end && *s != '\n'; ++s) if (s[0] == '|' && s[1] == '}') return s;
    refuse(r, "a quoted name does not end on its line");
    return NULL;
}

static bool skip_comment(Reader *r) {
    unsigned deep = 1;
    for (r->p += 2; r->p < r->end; ) {
        if (r->p + 1 < r->end && r->p[0] == '(' && r->p[1] == ';') { ++deep; r->p += 2; }
        else if (r->p + 1 < r->end && r->p[0] == ';' && r->p[1] == ')') {
            r->p += 2;
            if (!--deep) return true;
        } else if (*r->p++ == '\n') ++r->line;
    }
    return refuse(r, "a comment does not end");
}

static const struct { const char *text; Token token; } words[] = {
    {"-->", T_RULE}, {"->", T_ARROW}, {"=>", T_FAT}, {"==", T_SAME}, {"Type", T_TYPE}, {"def", T_DEF},
    {"defac", T_DEFAC}, {"defacu", T_DEFACU}, {"injective", T_INJECTIVE}, {"thm", T_THM},
    {"private", T_PRIVATE}, {"require", T_REQUIRE}, {"assert", T_ASSERT},
}, commands[] = {
    {"#ASSERTNOT", T_ASSERTNOT}, {"#CHECKNOT", T_CHECKNOT}, {"#REQUIRE", T_REQUIRE}, {"#ASSERT", T_ASSERT},
    {"#CHECK", T_CHECK}, {"#INFER", T_INFER}, {"#PRINT", T_PRINT}, {"#EVAL", T_EVAL}, {"#NAME", T_MODULE},
    {"#GDT", T_GDT},
};

/* A name behind "module." or alone. A quoted one keeps its marks. */
static bool name_token(Reader *r, DkTerm qualifier) {
    const char *s = r->p;
    if (r->end - s > 1 && s[0] == '{' && s[1] == '|') {
        const char *e = quoted(r, s + 2);
        if (!e) return false;
        r->p = e + 2;
    } else while (r->p < r->end && letter((unsigned char)*r->p)) ++r->p;
    r->qualifier = qualifier;
    r->token = qualifier ? T_QUALIFIED : T_NAME;
    return (r->name = word(r, s, (size_t)(r->p - s))) != 0;
}

static bool begins_name(const Reader *r, const char *s) {
    return s < r->end && (letter((unsigned char)*s) || (r->end - s > 1 && s[0] == '{' && s[1] == '|'));
}

static bool next(Reader *r) {
    for (;;) {
        while (r->p < r->end && (*r->p == ' ' || *r->p == '\t' || *r->p == '\r' || *r->p == '\n'))
            if (*r->p++ == '\n') ++r->line;
        r->token_line = r->line;
        if (r->end - r->p < 2 || r->p[0] != '(' || r->p[1] != ';') break;
        if (!skip_comment(r)) return false;
    }
    if (r->p >= r->end) { r->token = T_END; return true; }
    const char *s = r->p;
    size_t left = (size_t)(r->end - s);
    if (letter((unsigned char)*s)) {
        const char *e = s;
        while (e < r->end && module_letter((unsigned char)*e)) ++e;
        if (e > s && e < r->end && *e == '.' && begins_name(r, e + 1)) {
            DkTerm module = word(r, s, (size_t)(e - s));
            r->p = e + 1;
            return module && name_token(r, module);
        }
        while (e < r->end && letter((unsigned char)*e)) ++e;
        size_t n = (size_t)(e - s);
        for (size_t i = 0; i < sizeof words / sizeof *words; ++i)
            if (strlen(words[i].text) == n && !memcmp(words[i].text, s, n)) {
                r->p = e;
                r->token = words[i].token;
                return true;
            }
        return name_token(r, 0);
    }
    switch (*s) {
    case '.': r->token = T_DOT; break;
    case ',': r->token = T_COMMA; break;
    case '(': r->token = T_OPEN; break;
    case ')': r->token = T_CLOSE; break;
    case '[': r->token = T_SQUARE; break;
    case ']': r->token = T_UNSQUARE; break;
    case '}': r->token = T_UNBRACE; break;
    case ':':
        r->token = left > 1 && s[1] == '=' ? T_DEFINED : T_COLON;
        r->p += r->token == T_DEFINED;
        break;
    case '{':
        if (left > 1 && s[1] == '|') {
            const char *e = quoted(r, s + 2);
            if (!e) return false;
            if (e + 2 < r->end && e[2] == '.' && begins_name(r, e + 3)) {
                /* Names of modules are kept without the marks. */
                DkTerm module = word(r, s + 2, (size_t)(e - s) - 2);
                r->p = e + 3;
                return module && name_token(r, module);
            }
            return name_token(r, 0);
        }
        r->token = T_BRACE;
        break;
    case '"':
        for (++s; s < r->end && *s != '"'; ++s) {
            if (*s == '\\' && s + 1 < r->end) ++s;
            if (*s == '\n') ++r->line;
        }
        if (s >= r->end) return refuse(r, "a text does not end");
        r->p = s + 1;
        r->token = T_STRING;
        return true;
    case '#':
        for (size_t i = 0; i < sizeof commands / sizeof *commands; ++i) {
            size_t n = strlen(commands[i].text);
            if (left >= n && !memcmp(s, commands[i].text, n)) {
                r->p += n;
                r->token = commands[i].token;
                return true;
            }
        }
        /* Another command is a remark up to a dot at the end of a word. */
        for (++s; s < r->end; ++s) {
            if (*s == '\n') ++r->line;
            if (*s == '.' && (s + 1 == r->end || strchr(" \t\r\n", s[1]))) {
                r->p = s + 1;
                r->token = T_PRAGMA;
                return true;
            }
        }
        return refuse(r, "a command does not end");
    default: return refuse(r, "a character that begins nothing");
    }
    ++r->p;
    return true;
}

static bool expect(Reader *r, Token token, const char *what) {
    return r->token == token ? next(r) : refuse(r, what);
}

static bool bind_name(Reader *r, DkTerm name) {
    if (r->depth == r->room) {
        uint32_t room = r->room ? 2 * r->room : 64;
        Binder *grown = realloc(r->scope, room * sizeof *grown);
        if (!grown) return dk_fail(r->k, DK_LIMIT, "memory");
        r->scope = grown;
        r->room = room;
    }
    r->scope[r->depth++] = (Binder){name, name ? tc_memo_get(&r->innermost, name) : 0};
    return !name || tc_memo_put(&r->innermost, name, r->depth) || dk_fail(r->k, DK_LIMIT, "memory");
}
static void leave(Reader *r, uint32_t depth) {
    while (r->depth > depth) {
        Binder b = r->scope[--r->depth];
        if (b.name) tc_memo_replace(&r->innermost, b.name, b.hidden);
    }
}
static DkTerm bound_variable(const Reader *r, DkTerm name) {
    uint32_t at = tc_memo_get(&r->innermost, name);
    return at > r->outside ? dk_var(r->k, r->depth - at) : 0;
}

static bool need(Reader *r, DkTerm module);

static bool visible(const Reader *r, DkTerm module) {
    if (!r->options->explicit_import || module == r->module->name) return true;
    for (size_t i = 0; i < r->module->visible_count; ++i) if (r->module->visible[i] == module) return true;
    return false;
}

static DkTerm constant(Reader *r, DkTerm module, DkTerm name) {
    if (!module) module = r->module->name;
    else if (!visible(r, module)) { refuse(r, "a name of a module that is not required"); return 0; }
    else if (!need(r, module)) return 0;
    const DkSymbol *s = dk_find(r->k, module, name);
    if (!s) { refuse(r, "an unknown name"); return 0; }
    if (s->hidden && module != r->module->name) { refuse(r, "a private name of another module"); return 0; }
    return dk_const(r->k, module, name);
}

static DkTerm term(Reader *r);

static DkTerm variable_or_constant(Reader *r, DkTerm name) {
    DkTerm bound = bound_variable(r, name);
    if (bound) return bound;
    for (uint32_t i = r->slots ? r->slots->count : 0; i; --i)
        if (r->slots->names[i-1] == name) return dk_rule_variable(r->k, i-1);
    return constant(r, 0, name);
}

/* What stands below a binder with this name. */
static DkTerm below(Reader *r, DkTerm name) {
    if (!bind_name(r, name)) return 0;
    DkTerm body = term(r);
    leave(r, r->depth - 1);
    return body;
}

static DkTerm call(Reader *r, DkTerm f);

/* "x : A" was read up to A. The rest makes a product or a function. */
static DkTerm typed_binder(Reader *r, DkTerm name) {
    DkTerm domain = call(r, 0);
    if (!domain) return 0;
    Token arrow = r->token;
    if (arrow != T_ARROW && arrow != T_FAT) { refuse(r, "an arrow is expected"); return 0; }
    if (!next(r)) return 0;
    DkTerm body = below(r, name);
    return !body ? 0 : arrow == T_ARROW ? dk_pi(r->k, domain, body) : dk_lam(r->k, domain, body);
}

/* Behind a parenthesis stands a term, or a binder: (x : A) -> B, or
 * (x : A := t) => b, which is the function at t. *whole says that what
 * was read is no argument, because it reaches to the end of the term. */
static DkTerm parenthesis(Reader *r, bool *whole) {
    *whole = false;
    if (!next(r)) return 0;
    DkTerm t;
    if (r->token == T_NAME) {
        DkTerm name = r->name;
        if (!next(r)) return 0;
        if (r->token == T_COLON) {
            if (!next(r)) return 0;
            DkTerm domain = call(r, 0);
            if (!domain) return 0;
            if (r->token == T_CLOSE) {
                if (!next(r)) return 0;
                *whole = true;
                if (!expect(r, T_ARROW, "an arrow is expected")) return 0;
                DkTerm body = below(r, name);
                return body ? dk_pi(r->k, domain, body) : 0;
            }
            if (r->token == T_DEFINED) {
                if (!next(r)) return 0;
                DkTerm value = call(r, 0);
                *whole = true;
                if (!value || !expect(r, T_CLOSE, "a closing parenthesis is expected") ||
                    !expect(r, T_FAT, "=> is expected")) return 0;
                DkTerm body = below(r, name);
                return body ? dk_app(r->k, dk_lam(r->k, domain, body), value) : 0;
            }
            Token arrow = r->token;
            if (arrow != T_ARROW && arrow != T_FAT) { refuse(r, "an arrow is expected"); return 0; }
            if (!next(r)) return 0;
            DkTerm body = below(r, name);
            t = !body ? 0 : arrow == T_ARROW ? dk_pi(r->k, domain, body) : dk_lam(r->k, domain, body);
        } else if (r->token == T_FAT) {
            if (!next(r)) return 0;
            DkTerm body = below(r, name);
            t = body ? dk_lam(r->k, 0, body) : 0;
        } else {
            DkTerm head = variable_or_constant(r, name);
            t = head ? call(r, head) : 0;
            if (t && r->token == T_ARROW) {
                if (!next(r)) return 0;
                DkTerm body = below(r, 0);
                t = body ? dk_pi(r->k, t, body) : 0;
            }
        }
    } else t = term(r);
    return t && expect(r, T_CLOSE, "a closing parenthesis is expected") ? t : 0;
}

/* f and all arguments that follow it, or a term's first part and them. */
static DkTerm call(Reader *r, DkTerm f) {
    for (;;) {
        DkTerm x;
        bool whole = false;
        if (r->token == T_NAME) { x = variable_or_constant(r, r->name); if (x && !next(r)) return 0; }
        else if (r->token == T_QUALIFIED) { x = constant(r, r->qualifier, r->name); if (x && !next(r)) return 0; }
        else if (r->token == T_TYPE) { x = r->k->type; if (!next(r)) return 0; }
        else if (r->token == T_OPEN) {
            x = parenthesis(r, &whole);
            if (x && whole) { refuse(r, "a binder stands among arguments"); return 0; }
        } else if (f) return f;
        else { refuse(r, "a term is expected"); return 0; }
        if (!x) return 0;
        f = f ? dk_app(r->k, f, x) : x;
    }
}

static DkTerm term(Reader *r) {
    DkTerm t;
    if (r->token == T_NAME) {
        DkTerm name = r->name;
        if (!next(r)) return 0;
        if (r->token == T_COLON) return next(r) ? typed_binder(r, name) : 0;
        if (r->token == T_FAT) {
            if (!next(r)) return 0;
            DkTerm body = below(r, name);
            return body ? dk_lam(r->k, 0, body) : 0;
        }
        DkTerm head = variable_or_constant(r, name);
        t = head ? call(r, head) : 0;
    } else if (r->token == T_OPEN) {
        bool whole;
        t = parenthesis(r, &whole);
        if (t && whole) return t;
        if (t) t = call(r, t);
    } else t = call(r, 0);
    if (t && r->token == T_ARROW) {
        if (!next(r)) return 0;
        DkTerm body = below(r, 0);
        return body ? dk_pi(r->k, t, body) : 0;
    }
    return t;
}

/* ---- Entries ---- */

/* Parameters (x : A) before a colon. Their types wait on the scope's side. */
typedef struct { DkTerm *types; uint32_t count, room; } Parameters;

static bool parameters(Reader *r, Parameters *ps) {
    while (r->token == T_OPEN) {
        if (!next(r) || r->token != T_NAME) return refuse(r, "a parameter is expected");
        DkTerm name = r->name;
        if (!next(r) || !expect(r, T_COLON, "a colon is expected")) return false;
        DkTerm type = term(r);
        if (!type || !expect(r, T_CLOSE, "a closing parenthesis is expected") || !bind_name(r, name)) return false;
        if (ps->count == ps->room) {
            uint32_t room = ps->room ? 2 * ps->room : 8;
            DkTerm *grown = realloc(ps->types, room * sizeof *grown);
            if (!grown) return dk_fail(r->k, DK_LIMIT, "memory");
            ps->types = grown;
            ps->room = room;
        }
        ps->types[ps->count++] = type;
    }
    return true;
}

static DkTerm over(Reader *r, const Parameters *ps, bool product, DkTerm t) {
    for (uint32_t i = ps->count; t && i; --i)
        t = product ? dk_pi(r->k, ps->types[i-1], t) : dk_lam(r->k, ps->types[i-1], t);
    return t;
}

static bool constant_entry(Reader *r, DkStanding standing, bool hidden, Token word_before) {
    DkSymbol s = {.module = r->module->name, .standing = standing, .hidden = hidden};
    if (r->token != T_NAME) return refuse(r, "a name is expected");
    s.name = r->name;
    Parameters ps = {0};
    bool ok = next(r) && parameters(r, &ps);
    if (ok && r->token == T_COLON) {
        ok = next(r) && (s.type = term(r)) && (s.type = over(r, &ps, true, s.type));
    } else if (ok && (word_before == T_NAME || r->token != T_DEFINED)) ok = refuse(r, "a type is expected");
    if (ok && word_before != T_NAME && r->token == T_DEFINED) {
        ok = next(r) && (s.value = term(r)) && (s.value = over(r, &ps, false, s.value));
    } else if (ok && word_before == T_THM) ok = refuse(r, "a proof is expected");
    leave(r, 0);
    free(ps.types);
    if (!ok) return false;
    if (r->token != T_DOT) return refuse(r, "a dot is expected");
    return (s.value ? dk_define(r->k, s, word_before == T_THM) : dk_declare(r->k, s)) && next(r);
}

/* ---- Answers ---- */

static bool within(const char *s, size_t n, const char *text) { return strlen(text) == n && !memcmp(s, text, n); }

/* In the notation of the files. A bound variable is called by its depth. */
static void print(const Reader *r, DkTerm t, uint32_t depth, int inside) {
    const DkKernel *k = r->k;
    size_t n;
    switch (dk_tag(k, t)) {
    case DK_VAR: printf("x%u", depth - 1 - dk_index(k, t)); break;
    case DK_TYPE: fputs("Type", stdout); break;
    case DK_KIND: fputs("Kind", stdout); break;
    case DK_CONST: {
        const char *s;
        if (dk_part(k, t, 1) != r->module->name) { s = tc_bytes(k->terms, dk_part(k, t, 1), &n); printf("%.*s.", (int)n, s); }
        s = tc_bytes(k->terms, dk_part(k, t, 2), &n);
        printf("%.*s", (int)n, s);
        break;
    }
    case DK_APP:
        if (inside > 1) putchar('(');
        print(r, dk_part(k, t, 1), depth, 1);
        putchar(' ');
        print(r, dk_part(k, t, 2), depth, 2);
        if (inside > 1) putchar(')');
        break;
    default: {
        bool product = dk_tag(k, t) == DK_PI;
        if (inside) putchar('(');
        printf("x%u", depth);
        if (dk_part(k, t, 1) != k->nil) { fputs(" : ", stdout); print(r, dk_part(k, t, 1), depth, 1); }
        fputs(product ? " -> " : " => ", stdout);
        print(r, dk_body(k, t), depth + 1, 0);
        if (inside) putchar(')');
    }
    }
}

/* How far a term is computed for display: a form, a strategy and a number of
 * steps, each at most once. They decide nothing about the file. */
typedef struct { bool weak, limited; uint64_t steps; } Display;

static bool configuration(Reader *r, Display *display) {
    if (r->token != T_SQUARE) return true;
    unsigned seen = 0;
    do {
        if (!next(r) || r->token != T_NAME) return refuse(r, "an option of a command is expected");
        size_t n;
        const char *s = tc_bytes(r->k->terms, r->name, &n);
        unsigned kind = n ? 4 : 0;
        for (size_t i = 0; i < n; ++i) if (s[i] < '0' || s[i] > '9') kind = 0;
        if (within(s, n, "SNF") || within(s, n, "WHNF")) kind = 1;
        if (within(s, n, "CBN") || within(s, n, "CBV") || within(s, n, "CBSV")) kind = 2;
        if (!kind || (seen & kind)) return refuse(r, "an option of a command is expected");
        seen |= kind;
        display->weak |= within(s, n, "WHNF");
        if (kind == 4) {
            display->limited = true;
            for (size_t i = 0; i < n; ++i)
                display->steps = display->steps > (UINT64_MAX - 9) / 10 ? UINT64_MAX : 10 * display->steps + (uint64_t)(s[i] - '0');
        }
        if (!next(r)) return false;
    } while (r->token == T_COMMA);
    return expect(r, T_UNSQUARE, "a closing bracket is expected");
}

/* t : A, or t == u. A check only looks. An assertion has to hold, or not to. */
static bool question(Reader *r, Token command) {
    DkKernel *k = r->k;
    DkTerm t = call(r, 0);
    if (!t) return false;
    bool holds, typing = r->token == T_COLON;
    if (!typing && r->token != T_SAME) return refuse(r, "a type or == is expected");
    if (!next(r)) return false;
    DkTerm u = term(r);
    if (!u) return false;
    if (r->token != T_DOT) return refuse(r, "a dot is expected");
    if (typing) {
        if (!dk_is_sorted(k, k->nil, &u)) return false;
        holds = dk_has_type(k, k->nil, &t, u);
        if (k->status == DK_REFUSED) k->status = DK_ACCEPTED;  /* the answer is no */
    } else {
        DkTerm a = dk_infer(k, k->nil, &t), b = a ? dk_infer(k, k->nil, &u) : 0;
        if (!a || !b) return false;
        holds = dk_equal(k, a, b) && dk_equal(k, t, u);
    }
    if (k->status != DK_ACCEPTED) return false;
    if (command == T_ASSERT && !holds) return refuse(r, "an assertion does not hold");
    if (command == T_ASSERTNOT && holds) return refuse(r, "the contrary of an assertion holds");
    if (!r->options->quiet && (command == T_CHECK || command == T_CHECKNOT))
        puts(holds == (command == T_CHECK) ? "YES" : "NO");
    return next(r);
}

/* So many steps, at the head first and then in the arguments. */
static DkTerm in_steps(DkKernel *k, DkTerm t, bool weak, uint64_t *steps) {
    for (DkTerm next; *steps && t && (next = dk_step(k, t)) != t; t = next) --*steps;
    if (!t || weak || !*steps) return t;
    DkTag op = dk_tag(k, t);
    if (op == DK_APP) {
        DkTerm f = in_steps(k, dk_part(k, t, 1), false, steps);
        return dk_app(k, f, in_steps(k, dk_part(k, t, 2), false, steps));
    }
    if (op != DK_LAM && op != DK_PI) return t;
    DkTerm domain = dk_part(k, t, 1);
    if (domain != k->nil) domain = in_steps(k, domain, false, steps);
    DkTerm body = in_steps(k, dk_body(k, t), false, steps);
    return op == DK_LAM ? dk_lam(k, domain, body) : dk_pi(k, domain, body);
}

/* #EVAL shows what a term computes to, and #INFER what its type does. If
 * nobody wants to see it, only the type is asked for. */
static bool looked_at(Reader *r) {
    DkKernel *k = r->k;
    Display display = {0};
    bool value = r->token == T_EVAL;
    if (!next(r) || !configuration(r, &display)) return false;
    DkTerm t = term(r), type = t ? dk_infer(k, k->nil, &t) : 0;
    if (!type) return false;
    if (r->token != T_DOT) return refuse(r, "a dot is expected");
    if (r->options->quiet && !k->profile.checked_guards) return next(r);
    DkTerm shown = value ? t : type;
    shown = display.limited ? in_steps(k, shown, display.weak, &display.steps) : display.weak ? dk_weak(k, shown) : dk_normal(k, shown);
    if (!shown || k->status != DK_ACCEPTED) return false;
    if (!r->options->quiet) { print(r, shown, 0, 0); putchar('\n'); }
    return next(r);
}

static bool require(Reader *r) {
    if (!next(r) || r->token != T_NAME) return refuse(r, "the name of a module is expected");
    size_t n;
    const char *s = tc_bytes(r->k->terms, r->name, &n);
    DkTerm module = n > 4 && s[0] == '{' ? word(r, s + 2, n - 4) : r->name;
    if (!module || !need(r, module)) return false;
    if (r->options->explicit_import) {
        Module *m = *r->modules;
        while (m && m->name != module) m = m->next;
        size_t extra = 1 + (m ? m->visible_count : 0);
        DkTerm *grown = realloc(r->module->visible, (r->module->visible_count + extra) * sizeof *grown);
        if (!grown) return dk_fail(r->k, DK_LIMIT, "memory");
        r->module->visible = grown;
        grown[r->module->visible_count++] = module;
        for (size_t i = 0; m && i < m->visible_count; ++i) grown[r->module->visible_count++] = m->visible[i];
    }
    return next(r) && expect(r, T_DOT, "a dot is expected");
}

/* defac c [T].  and  defacu c [T, u]. */
static bool sum_entry(Reader *r, bool hidden) {
    bool with_unit = r->token == T_DEFACU;
    if (!next(r)) return false;
    DkSymbol s = {.module = r->module->name, .name = r->name, .hidden = hidden};
    if (!expect(r, T_NAME, "a name is expected") || !expect(r, T_SQUARE, "the type of the parts is expected") ||
        !(s.type = term(r))) return false;
    if (with_unit && (!expect(r, T_COMMA, "a unit is expected") || !(s.unit = term(r)))) return false;
    if (!expect(r, T_UNSQUARE, "a closing bracket is expected")) return false;
    if (r->token != T_DOT) return refuse(r, "a dot is expected");
    return dk_declare_sum(r->k, s) && next(r);
}

/* ---- Rewrite rules ---- */

static bool slot(Reader *r, Slots *s, DkTerm name, DkTerm type, DkTerm value) {
    if (s->count == s->room) {
        uint32_t room = s->room ? 2 * s->room : 16;
        DkTerm **lists[] = {&s->names, &s->types, &s->values};
        for (int i = 0; i < 3; ++i) {
            DkTerm *grown = realloc(*lists[i], room * sizeof *grown);
            if (!grown) return dk_fail(r->k, DK_LIMIT, "memory");
            *lists[i] = grown;
        }
        s->room = room;
    }
    s->names[s->count] = name;
    s->types[s->count] = type;
    s->values[s->count++] = value;
    return true;
}

static void drop(DkPattern *p) {
    if (!p) return;
    for (uint32_t i = 0; p->arguments && i < p->count; ++i) drop(p->arguments[i]);
    free(p->arguments);
    free(p->bound);
    free(p);
}

static DkPattern *new_pattern(Reader *r, DkPlace kind) {
    DkPattern *p = calloc(1, sizeof *p);
    if (p) p->kind = kind;
    else dk_fail(r->k, DK_LIMIT, "memory");
    return p;
}

/* p at x. It takes x, also when it fails. */
static bool applied(Reader *r, DkPattern *p, DkPattern *x) {
    bool good = false;
    if (p->kind == DK_P_CALL) {
        DkPattern **grown = realloc(p->arguments, (p->count + 1u) * sizeof *grown);
        if (grown) { p->arguments = grown; grown[p->count++] = x; return true; }
        dk_fail(r->k, DK_LIMIT, "memory");
    } else if (p->kind != DK_P_PLACE) refuse(r, "a pattern begins with something else than a name");
    else if (x->kind != DK_P_CALL || x->count || dk_tag(r->k, x->head) != DK_VAR)
        refuse(r, "a variable of a pattern is applied to something else than bound variables");
    else {
        uint32_t index = dk_index(r->k, x->head);
        for (uint32_t i = 0; i < p->count; ++i)
            if (p->bound[i] == index) { drop(x); return refuse(r, "a variable of a pattern is applied twice to one variable"); }
        uint32_t *grown = realloc(p->bound, (p->count + 1u) * sizeof *grown);
        if (grown) { p->bound = grown; grown[p->count++] = index; good = true; }
        else dk_fail(r->k, DK_LIMIT, "memory");
    }
    drop(x);
    return good;
}

static DkPattern *pattern(Reader *r, Slots *s);

static DkPattern *named_pattern(Reader *r, Slots *s, DkTerm module, DkTerm name) {
    size_t n;
    DkPattern *p = NULL;
    DkTerm head = 0;
    if (!module) {
        head = bound_variable(r, name);
        for (uint32_t i = head ? 0 : s->count; i; --i)
            if (s->names[i-1] == name) {
                if ((p = new_pattern(r, DK_P_PLACE))) p->slot = i-1;
                return p;
            }
        if (!head && tc_bytes(r->k->terms, name, &n)[0] == '_' && n == 1) {
            /* A place without a name is a variable of its own. The right
             * side can cite the first one as ?_1. */
            char own[16];
            int length = snprintf(own, sizeof own, "?_%u", ++s->unnamed);
            if (!slot(r, s, word(r, own, (size_t)length), 0, 0) || !(p = new_pattern(r, DK_P_PLACE))) return NULL;
            p->slot = s->count - 1;
            return p;
        }
    }
    if (!head) head = constant(r, module, name);
    if (head && (p = new_pattern(r, DK_P_CALL))) p->head = head;
    return p;
}

static bool begins_part(const Reader *r) {
    return r->token == T_NAME || r->token == T_QUALIFIED || r->token == T_OPEN || r->token == T_BRACE;
}

static DkPattern *part_of_pattern(Reader *r, Slots *s) {
    if (r->token == T_NAME || r->token == T_QUALIFIED) {
        DkPattern *p = named_pattern(r, s, r->token == T_QUALIFIED ? r->qualifier : 0, r->name);
        if (p && next(r)) return p;
        drop(p);
        return NULL;
    }
    if (r->token == T_OPEN) {
        DkPattern *p = next(r) ? pattern(r, s) : NULL;
        if (p && expect(r, T_CLOSE, "a closing parenthesis is expected")) return p;
        drop(p);
        return NULL;
    }
    if (r->token != T_BRACE) { refuse(r, "a pattern is expected"); return NULL; }
    /* What a place asks for cannot mention what is bound around it. */
    uint32_t outside = r->outside;
    if (!next(r)) return NULL;
    r->outside = r->depth;
    DkTerm t = term(r);
    r->outside = outside;
    if (!t || !expect(r, T_UNBRACE, "a closing brace is expected") || !slot(r, s, 0, 0, t)) return NULL;
    DkPattern *p = new_pattern(r, DK_P_GUARD);
    if (p) p->slot = s->count - 1;
    return p;
}

static DkPattern *with_arguments(Reader *r, Slots *s, DkPattern *p) {
    while (p && begins_part(r)) {
        DkPattern *x = part_of_pattern(r, s);
        if (!x || !applied(r, p, x)) { drop(p); return NULL; }
    }
    return p;
}

static DkPattern *pattern(Reader *r, Slots *s) {
    if (r->token == T_NAME) {
        DkTerm name = r->name;
        if (!next(r)) return NULL;
        if (r->token == T_FAT) {
            size_t n;
            if (tc_bytes(r->k->terms, name, &n)[0] == '_' && n == 1) name = 0;  /* it cannot be cited */
            if (!next(r) || !bind_name(r, name)) return NULL;
            DkPattern *body = pattern(r, s), *p = body ? new_pattern(r, DK_P_FUNCTION) : NULL;
            leave(r, r->depth - 1);
            if (p && (p->arguments = malloc(sizeof *p->arguments))) { p->arguments[p->count++] = body; return p; }
            if (p) dk_fail(r->k, DK_LIMIT, "memory");
            drop(body);
            free(p);
            return NULL;
        }
        return with_arguments(r, s, named_pattern(r, s, 0, name));
    }
    return with_arguments(r, s, part_of_pattern(r, s));
}

static bool enough(Reader *r, const DkPattern *p, const uint32_t *least, bool *seen) {
    if (p->kind == DK_P_PLACE) {
        if (r->options->left_linear && seen[p->slot]) return refuse(r, "a pattern has a variable twice");
        seen[p->slot] = true;
        if (r->options->strict_arity && least[p->slot] < p->count)
            return refuse(r, "a variable of the rule has fewer arguments on the right side");
    }
    for (uint32_t i = 0; p->arguments && i < p->count; ++i) if (!enough(r, p->arguments[i], least, seen)) return false;
    return true;
}
static bool profile(Reader *r, const DkPattern *left, const Slots *s, DkTerm right) {
    if (!r->options->strict_arity && !r->options->left_linear) return true;
    uint32_t *least = malloc((s->count + 1u) * sizeof *least);
    bool *seen = calloc(s->count + 1u, sizeof *seen);
    bool good = least && seen;
    if (!good) dk_fail(r->k, DK_LIMIT, "memory");
    else {
        for (uint32_t i = 0; i < s->count; ++i) least[i] = UINT32_MAX;
        good = dk_fewest(r->k, right, least) && enough(r, left, least, seen);
    }
    free(least);
    free(seen);
    return good;
}

/* [x, y : A] pattern --> term, perhaps with a name in braces before it. */
static DkRule *rule(Reader *r) {
    Slots s = {0};
    DkPattern *left = NULL;
    DkRule *made = NULL;
    DkTerm right;
    if (r->token == T_BRACE && (!next(r) || (r->token != T_NAME && r->token != T_QUALIFIED) || !next(r) ||
                                !expect(r, T_UNBRACE, "a closing brace is expected"))) {
        refuse(r, "the name of a rule is expected");
        return NULL;
    }
    if (!expect(r, T_SQUARE, "the variables of a rule are expected")) return NULL;
    r->slots = &s;
    while (r->token != T_UNSQUARE) {
        if (r->token != T_NAME) { refuse(r, "a variable of a rule is expected"); goto done; }
        DkTerm name = r->name, type = 0;
        if (!next(r) || (r->token == T_COLON && (!next(r) || !(type = term(r)))) || !slot(r, &s, name, type, 0)) goto done;
        if (r->token == T_COMMA) { if (!next(r)) goto done; }
        else if (r->token != T_UNSQUARE) { refuse(r, "a comma is expected"); goto done; }
    }
    if (!next(r)) goto done;
    /* A pattern in parentheses can get more arguments behind them. */
    if (!(left = pattern(r, &s))) goto done;
    if (left->kind != DK_P_CALL || dk_tag(r->k, left->head) != DK_CONST) {
        refuse(r, "a rule for something else than a constant");
        goto done;
    }
    if (expect(r, T_RULE, "--> is expected") && (right = term(r)) && profile(r, left, &s, right))
        made = dk_check_rule(r->k, left, s.count, s.types, s.values, right);
done:
    r->slots = NULL;
    leave(r, 0);
    drop(left);
    free(s.names);
    free(s.types);
    free(s.values);
    return made;
}

/* The rules up to a dot. The later ones do not use the earlier ones yet. */
static bool rules(Reader *r) {
    DkRule *first = NULL, **last = &first;
    unsigned line = r->token_line;
    while (r->token == T_SQUARE || r->token == T_BRACE) {
        line = r->token_line;
        DkRule *one = rule(r);
        if (!one) break;
        *last = one;
        while (*last) last = &(*last)->next;
    }
    if (r->k->status == DK_REFUSED && strncmp(r->k->why, "line ", 5) && !strstr(r->k->why, ".dk")) r->token_line = line;
    bool good = r->k->status == DK_ACCEPTED && (r->token == T_DOT || refuse(r, "a dot is expected"));
    while (first) {
        DkRule *one = first;
        first = one->next;
        one->next = NULL;
        if (!good || !dk_add_rule(r->k, one)) { good = false; dk_free_rules(one); }
    }
    return good && next(r);
}

static bool entry(Reader *r) {
    bool hidden = false;
    switch (r->token) {
    case T_PRIVATE:
        hidden = true;
        if (!next(r)) return false;
        if (r->token == T_NAME) return constant_entry(r, DK_DEFINABLE, true, T_NAME);
        if (r->token == T_INJECTIVE) return next(r) && constant_entry(r, DK_INJECTIVE, true, T_NAME);
        break;
    case T_NAME: return constant_entry(r, DK_STATIC, false, T_NAME);
    case T_INJECTIVE: return next(r) && constant_entry(r, DK_INJECTIVE, false, T_NAME);
    case T_DEF: return next(r) && constant_entry(r, DK_DEFINABLE, false, T_DEF);
    case T_THM: return next(r) && constant_entry(r, DK_STATIC, false, T_THM);
    case T_REQUIRE: return require(r);
    case T_EVAL: case T_INFER: return looked_at(r);
    case T_CHECK: case T_CHECKNOT: case T_ASSERT: case T_ASSERTNOT: {
        Token command = r->token;
        return next(r) && question(r, command);
    }
    case T_PRINT: return next(r) && expect(r, T_STRING, "a text is expected") && expect(r, T_DOT, "a dot is expected");
    case T_MODULE: return next(r) && expect(r, T_NAME, "a name is expected") && expect(r, T_DOT, "a dot is expected");
    case T_GDT: {
        if (!next(r)) return false;
        DkTerm module = r->token == T_QUALIFIED ? r->qualifier : r->module->name;
        if (r->token != T_NAME && r->token != T_QUALIFIED) return refuse(r, "a name is expected");
        if (!need(r, module)) return false;
        if (!dk_find(r->k, module, r->name)) return refuse(r, "an unknown name");
        return next(r) && expect(r, T_DOT, "a dot is expected");
    }
    case T_PRAGMA: return next(r);
    case T_SQUARE: case T_BRACE: return rules(r);
    default: break;
    }
    if (r->token == T_DEFAC || r->token == T_DEFACU) return sum_entry(r, hidden);
    return refuse(r, hidden ? "an entry is expected behind private" : "an entry is expected");
}

/* ---- Files ---- */

static bool read_module(DkKernel *k, const DkOptions *options, Module **modules, const char *path) {
    const char *base = strrchr(path, '/');
    base = base ? base + 1 : path;
    size_t n = strlen(base);
    if (n < 4 || strcmp(base + n - 3, ".dk")) return dk_fail(k, DK_UNREAD, "%s: the name of a file ends with .dk", path);
    int f = open(path, O_RDONLY | O_CLOEXEC);
    struct stat s;
    if (f < 0 || fstat(f, &s) || !S_ISREG(s.st_mode)) {
        int why = f < 0 ? errno : EINVAL;
        if (f >= 0) close(f);
        return dk_fail(k, DK_UNREAD, "%s: %s", path, strerror(why));
    }
    size_t size = (size_t)s.st_size;
    char *text = size ? mmap(NULL, size, PROT_READ, MAP_PRIVATE, f, 0) : NULL;
    close(f);
    if (text == MAP_FAILED) return dk_fail(k, DK_UNREAD, "%s: %s", path, strerror(errno));
    Module *m = calloc(1, sizeof *m);
    bool ok = m && (m->name = tc_symbol(k->terms, base, n - 3));
    if (!ok) { free(m); if (size) munmap(text, size); return dk_fail(k, DK_LIMIT, "memory"); }
    m->next = *modules;
    *modules = m;
    Reader r = {.k = k, .options = options, .modules = modules, .module = m, .folder = path,
                .folder_length = (size_t)(base - path), .p = text, .end = text + size, .line = 1};
    ok = next(&r);
    while (ok && r.token != T_END) if ((ok = entry(&r))) ++m->entries;
    /* A reason that was found below an entry gets the place of the entry. */
    if (!ok && strncmp(k->why, "line ", 5) && !strstr(k->why, ".dk")) {
        char why[sizeof k->why];
        snprintf(why, sizeof why, "%s", k->why);
        snprintf(k->why, sizeof k->why, "%.60s line %u: %.150s", base, r.token_line, why);
    } else if (!ok && !strncmp(k->why, "line ", 5)) {
        char why[sizeof k->why];
        snprintf(why, sizeof why, "%s", k->why);
        snprintf(k->why, sizeof k->why, "%.60s %.170s", base, why);
    }
    m->read = ok;
    free(r.scope);
    free(r.innermost.slots);
    if (size) munmap(text, size);
    return ok;
}

/* A module is read once. One that is still being read waits for this one. */
static bool need(Reader *r, DkTerm module) {
    if (module == r->module->name) return true;
    for (Module *m = *r->modules; m; m = m->next)
        if (m->name == module) return m->read || refuse(r, "modules need each other in a circle");
    size_t n;
    const char *s = tc_bytes(r->k->terms, module, &n);
    char path[4096];
    for (uint32_t i = 0; i <= r->options->folder_count; ++i) {
        const char *folder = i ? r->options->folders[i-1] : r->folder;
        size_t length = i ? strlen(folder) : r->folder_length;
        int written = snprintf(path, sizeof path, "%.*s%s%.*s.dk", (int)length, folder,
                               length && folder[length-1] != '/' ? "/" : "", (int)n, s);
        struct stat found;
        if (written < 0 || (size_t)written >= sizeof path || stat(path, &found)) continue;
        /* Reading may move the names of the store, so the path is a copy. */
        return read_module(r->k, r->options, r->modules, path);
    }
    return dk_fail(r->k, DK_MISSING, "line %u: the file of the module %.*s is not found", r->token_line, (int)n, s);
}

DkStatus dk_check_file(DkKernel *k, const DkOptions *options, const char *path, uint64_t *entries) {
    Module *modules = NULL;
    (void)read_module(k, options, &modules, path);
    *entries = 0;
    while (modules) {
        Module *m = modules;
        modules = m->next;
        *entries += m->entries;
        free(m->visible);
        free(m);
    }
    return k->status;
}
