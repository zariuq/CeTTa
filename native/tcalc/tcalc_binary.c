#include "tcalc_binary.h"
#include "tcalc_cursor.h"

#include <stdlib.h>
#include <string.h>

enum Role {
    B_ZERO, B_EVEN, B_ODD, B_RET, B_MUL, B_MK0, B_SUCC, B_ADD, B_CARRY,
    B_KEEP0, B_KEEP1, B_TRIM, B_MUL1, B_ADD_RIGHT, B_ROLES
};

/* Prefix templates. A constructor token gives its symbolic role and arity.
 * X, Y and K are local to one equation. Neither rule names nor the spelling
 * of a constructor participates in recognition. */
#define NODE(r, n) ((uint8_t)((r) * 4 + (n)))
#define X 128
#define Y 129
#define K 130
#define Z NODE(B_ZERO, 0)
#define E(x) NODE(B_EVEN, 1), x
#define O(x) NODE(B_ODD, 1), x
#define RET(k,x) NODE(B_RET, 2), k, x
#define MUL(x,y,k) NODE(B_MUL, 3), x, y, k
#define MK0(x,k) NODE(B_MK0, 2), x, k
#define SUCC(x,k) NODE(B_SUCC, 2), x, k
#define ADD(x,y,k) NODE(B_ADD, 3), x, y, k
#define CARRY(x,y,k) NODE(B_CARRY, 3), x, y, k
#define KEEP0(k) NODE(B_KEEP0, 1), k
#define KEEP1(k) NODE(B_KEEP1, 1), k
#define TRIM(k) NODE(B_TRIM, 1), k
#define MUL1(y,k) NODE(B_MUL1, 2), y, k
#define ADD_RIGHT(y,k) NODE(B_ADD_RIGHT, 2), y, k
#define EQUATION(a,b) { (const uint8_t[]){a}, (const uint8_t[]){b} }

typedef struct { const uint8_t *input, *output; } EquationShape;

static const EquationShape product_equations[] = {
    /* Discover each new symbol through an equation whose input head is known. */
    EQUATION(MUL(Z,Y,K), RET(K,Z)),
    EQUATION(MUL(E(X),Y,K), MUL(X,Y,TRIM(K))),
    EQUATION(MUL(O(X),Y,K), MUL(X,Y,MUL1(Y,K))),
    EQUATION(RET(TRIM(K),X), MK0(X,K)),
    EQUATION(RET(MUL1(Y,K),X), MK0(X,ADD_RIGHT(Y,K))),
    EQUATION(RET(ADD_RIGHT(Y,K),X), ADD(X,Y,K)),
    EQUATION(ADD(E(X),E(Y),K), ADD(X,Y,KEEP0(K))),
    EQUATION(ADD(E(X),O(Y),K), ADD(X,Y,KEEP1(K))),
    EQUATION(ADD(O(X),O(Y),K), CARRY(X,Y,KEEP0(K))),
    EQUATION(CARRY(Z,Y,K), SUCC(Y,K)),
    /* The other branches of doubling, successor, addition and its carries. */
    EQUATION(MK0(Z,K), RET(K,Z)),
    EQUATION(MK0(E(X),K), RET(K,E(E(X)))),
    EQUATION(MK0(O(X),K), RET(K,E(O(X)))),
    EQUATION(SUCC(Z,K), RET(K,O(Z))),
    EQUATION(SUCC(E(X),K), RET(K,O(X))),
    EQUATION(SUCC(O(X),K), SUCC(X,KEEP0(K))),
    EQUATION(RET(KEEP0(K),X), RET(K,E(X))),
    EQUATION(RET(KEEP1(K),X), RET(K,O(X))),
    EQUATION(ADD(Z,Y,K), RET(K,Y)),
    EQUATION(ADD(E(X),Z,K), RET(K,E(X))),
    EQUATION(ADD(O(X),Z,K), RET(K,O(X))),
    EQUATION(ADD(O(X),E(Y),K), ADD(X,Y,KEEP1(K))),
    EQUATION(CARRY(E(X),Z,K), SUCC(E(X),K)),
    EQUATION(CARRY(O(X),Z,K), SUCC(O(X),K)),
    EQUATION(CARRY(E(X),E(Y),K), ADD(X,Y,KEEP1(K))),
    EQUATION(CARRY(E(X),O(Y),K), CARRY(X,Y,KEEP0(K))),
    EQUATION(CARRY(O(X),E(Y),K), CARRY(X,Y,KEEP0(K))),
    EQUATION(CARRY(O(X),O(Y),K), CARRY(X,Y,KEEP1(K))),
};

enum { EQUATIONS = sizeof product_equations / sizeof product_equations[0] };
typedef struct { TcTerm symbol[B_ROLES]; } Roles;
typedef struct { TcTerm variable[3]; uint32_t used; } Variables;

static bool match_template(const TcTerms *t, const uint8_t **cursor, TcTerm term,
                           Roles *roles, Variables *vars) {
    unsigned token = *(*cursor)++;
    if (token >= X) {
        unsigned i = token - X;
        if (tc_kind(t, term) != TC_LOCAL) return false;
        if (vars->variable[i]) return vars->variable[i] == term;
        for (unsigned j = 0; j < 3; ++j) if (vars->variable[j] == term) return false;
        vars->variable[i] = term;
        ++vars->used;
        return true;
    }
    unsigned arity = token % 4, role = token / 4;
    TcTerm symbol = term;
    if (arity) {
        if (tc_kind(t, term) != TC_EXPRESSION || tc_length(t, term) != arity + 1) return false;
        symbol = tc_item(t, term, 0);
    }
    if (tc_kind(t, symbol) != TC_SYMBOL) return false;
    if (roles->symbol[role] != symbol) {
        if (roles->symbol[role]) return false;
        for (unsigned j = 0; j < B_ROLES; ++j) if (roles->symbol[j] == symbol) return false;
        roles->symbol[role] = symbol;
    }
    for (unsigned i = 1; i <= arity; ++i)
        if (!match_template(t, cursor, tc_item(t, term, i), roles, vars)) return false;
    return true;
}

static bool admits_shape(const TcTerms *t, const TcWorkEquation *rule, size_t pattern, Roles *roles) {
    if (!rule->output) return false;
    const uint8_t *in = product_equations[pattern].input, *out = product_equations[pattern].output;
    Variables vars = {0};
    return match_template(t, &in, rule->input, roles, &vars) &&
           match_template(t, &out, rule->output, roles, &vars) && vars.used == rule->locals;
}

static bool may_interfere(const TcTerms *t, TcTerm pattern, const Roles *r) {
    const TcNode node = *tc_node_fast(t, pattern);
    if (node.kind == TC_LOCAL || node.kind == TC_UNKNOWN) return true;
    if (node.kind != TC_EXPRESSION || !node.length) return false;
    TcTerm nhead = tc_node_head_sym(&node);
    if (!nhead) return true;
    if (nhead == r->symbol[B_MUL] || nhead == r->symbol[B_ADD] ||
        nhead == r->symbol[B_CARRY]) return node.length == 4;
    if (nhead == r->symbol[B_MK0] || nhead == r->symbol[B_SUCC]) return node.length == 3;
    if (nhead != r->symbol[B_RET] || node.length != 3) return false;
    TcNode inner = *tc_node_fast(t, tc_item_at(t, pattern, 1));
    if (inner.kind == TC_LOCAL || inner.kind == TC_UNKNOWN) return true;
    if (inner.kind != TC_EXPRESSION || !inner.length) return false;
    TcTerm ihead = tc_node_head_sym(&inner);
    if (!ihead) return true;
    if (ihead == r->symbol[B_KEEP0] || ihead == r->symbol[B_KEEP1] ||
        ihead == r->symbol[B_TRIM]) return inner.length == 2;
    return (ihead == r->symbol[B_MUL1] || ihead == r->symbol[B_ADD_RIGHT]) && inner.length == 3;
}

static bool closed_product(const TcTerms *t, const TcWorkEquation *rules, size_t count,
                           size_t seed, Roles *roles, unsigned char *used) {
    if (!admits_shape(t, &rules[seed], 0, roles)) return false;
    memset(used, 0, count);
    used[seed] = 1;
    for (size_t pattern = 1; pattern < EQUATIONS; ++pattern) {
        TcTerm head = roles->symbol[product_equations[pattern].input[0] / 4];
        size_t found = count;
        Roles next = *roles;
        for (size_t i = 0; i < count; ++i) {
            if (used[i] || tc_node_head_sym(tc_node_fast(t, rules[i].input)) != head) continue;
            Roles trial = *roles;
            if (!admits_shape(t, &rules[i], pattern, &trial)) continue;
            if (found != count) return false;
            found = i;
            next = trial;
        }
        if (found == count) return false;
        used[found] = 1;
        *roles = next;
    }
    for (size_t i = 0; i < count; ++i)
        if (!used[i] && may_interfere(t, rules[i].input, roles)) return false;
    return true;
}

size_t tc_binary_plans(const TcTerms *t, const TcWorkEquation *rules, size_t count,
                       TcBinaryProduct **products) {
    *products = NULL;
    if (count < EQUATIONS) return 0;
    unsigned char *used = malloc(count);
    if (!used) return 0;
    size_t total = 0;
    for (size_t i = 0; i < count; ++i) {
        Roles r = {0};
        if (!closed_product(t, rules, count, i, &r, used)) continue;
        if (total == SIZE_MAX / sizeof **products) break;
        TcBinaryProduct *next = realloc(*products, (total + 1) * sizeof *next);
        if (!next) break;
        *products = next;
        next[total++] = (TcBinaryProduct){r.symbol[B_MUL], r.symbol[B_ZERO], r.symbol[B_EVEN],
                                           r.symbol[B_ODD], r.symbol[B_RET]};
    }
    free(used);
    return total;
}

typedef struct { size_t bits, ones; } Magnitude;

static bool next_digit(const TcTerms *t, const TcBinaryProduct *p, TcTerm *term, unsigned *bit) {
    TcNode node = *tc_node_fast(t, *term);
    TcTerm nhead = tc_node_head_sym(&node);
    if (node.kind != TC_EXPRESSION || node.length != 2 ||
        (nhead != p->even && nhead != p->odd)) return false;
    *bit = nhead == p->odd;
    *term = tc_item_at(t, *term, 1);
    return true;
}

bool tc_binary_word_sized(const TcTerms *t, const TcBinaryProduct *p, TcTerm number) {
    for (unsigned i = 0; i < 64; ++i) {
        unsigned bit;
        if (!next_digit(t, p, &number, &bit)) return false;
    }
    return true;
}

static bool measure_number(const TcTerms *t, const TcBinaryProduct *p, TcTerm number, Magnitude *m) {
    unsigned bit = 0;
    *m = (Magnitude){0};
    while (number != p->zero) {
        if (!next_digit(t, p, &number, &bit) || m->bits == SIZE_MAX) return false;
        ++m->bits;
        m->ones += bit;
    }
    return !m->bits || bit == 1;
}

static void pack_number(const TcTerms *t, const TcBinaryProduct *p, TcTerm number, uint64_t *words) {
    for (size_t i = 0; number != p->zero; ++i) {
        TcNode node = *tc_node_fast(t, number);
        if (tc_node_head_sym(&node) == p->odd) words[i / 64] |= UINT64_C(1) << (i % 64);
        number = tc_item_at(t, number, 1);
    }
}

static unsigned bit_at(const uint64_t *words, size_t bit) {
    return (unsigned)((words[bit / 64] >> (bit % 64)) & 1u);
}

static bool charge(size_t *used, size_t limit, size_t repetitions, size_t each) {
    if (repetitions && each > (limit - *used) / repetitions) return false;
    *used += repetitions * each;
    return true;
}

static void shift_low(uint64_t *low, size_t words, uint64_t top_mask) {
    uint64_t carry = 0;
    for (size_t j = 0; j < words; ++j) {
        uint64_t current = low[j];
        low[j] = (current << 1) | carry;
        carry = current >> 63;
    }
    low[words - 1] &= top_mask;
}

static unsigned add_low(uint64_t *low, const uint64_t *right, size_t words, uint64_t top_mask) {
    uint64_t carry = 0;
    for (size_t j = 0; j < words; ++j) {
        uint64_t sum = low[j] + right[j];
        uint64_t next = sum + carry;
        carry = (sum < low[j]) | (next < sum);
        low[j] = next;
    }
    carry |= (low[words - 1] & ~top_mask) != 0;
    low[words - 1] &= top_mask;
    return (unsigned)carry;
}

/* A run of zero limbs only shifts the prefix. Append the outgoing high bits
 * in their final positions, then shift the bounded remainder by whole words.
 * Zero input digits cannot produce an addition carry or an extra charge. */
static void shift_zero_words(uint64_t *low, size_t words, uint64_t top_mask, size_t k,
                             uint64_t *high, size_t at, size_t skipped) {
    size_t span = skipped * 64;
    size_t copied = span < k ? span : k;
    for (size_t j = 0; j < copied; ++j) {
        if (bit_at(low, k - 1 - j)) high[(at - j) / 64] |= UINT64_C(1) << ((at - j) % 64);
    }
    if (skipped >= words) {
        memset(low, 0, words * sizeof *low);
    } else {
        memmove(low + skipped, low, (words - skipped) * sizeof *low);
        memset(low, 0, skipped * sizeof *low);
        low[words - 1] &= top_mask;
    }
}

/* After each source digit, prefix * right = high * 2^k + low.
 * A set digit following the leading digit descends and returns through k
 * addition columns. A carry out of those columns calls successor on high.
 * If the shift also carried, that high part is 2*oldHigh+1. Incrementing
 * oldHigh both computes the product and counts its trailing one digits. */
static TcProductStatus product_words(const uint64_t *left, Magnitude a, const uint64_t *right,
                                     size_t k, uint64_t *low, uint64_t *high, size_t budget,
                                     size_t *cost) {
    const size_t words = 1 + (k - 1) / 64;
    const uint64_t mask = UINT64_MAX >> ((64 - k % 64) % 64);
    for (size_t i = a.bits; i-- > 0;) {
        if (i % 64 == 63 && left[i / 64] == 0) {
            size_t top = i / 64, bottom = top;
            while (bottom && left[bottom - 1] == 0) --bottom;
            size_t skipped = top - bottom + 1;
            shift_zero_words(low, words, mask, k, high, i, skipped);
            i -= skipped * 64 - 1;
            continue;
        }
        unsigned shifted = bit_at(low, k - 1);
        shift_low(low, words, mask);
        unsigned added = bit_at(left, i) ? add_low(low, right, words, mask) : 0;
        if (added && !charge(cost, budget, 1, 1)) return TC_PRODUCT_BUDGET;
        if (shifted != added) {
            high[i / 64] |= UINT64_C(1) << (i % 64);
        } else if (added) {
            size_t j = i + 1;
            while (j < a.bits && bit_at(high, j)) {
                high[j / 64] &= ~(UINT64_C(1) << (j % 64));
                ++j;
            }
            if (j == a.bits) return TC_PRODUCT_ORDINARY;
            if (!charge(cost, budget, j - i, 2)) return TC_PRODUCT_BUDGET;
            high[j / 64] |= UINT64_C(1) << (j % 64);
        }
    }
    return TC_PRODUCT_COMPLETE;
}

TcProductStatus tc_binary_product(TcTerms *t, const TcBinaryProduct *p, TcTerm x, TcTerm y,
                                  size_t budget, TcTerm *result, size_t *firings) {
    Magnitude a, b;
    if (!measure_number(t, p, x, &a) || !measure_number(t, p, y, &b)) return TC_PRODUCT_ORDINARY;
    size_t cost = 0;
    /* Base rule, three actions per left digit, and the additional continuation
     * and terminating add rule for each set digit. */
    if (!charge(&cost, budget, 1, 1) || !charge(&cost, budget, a.bits, 3) ||
        !charge(&cost, budget, a.ones, 2)) return TC_PRODUCT_BUDGET;
    if (!a.bits || !b.bits) {
        *result = p->zero;
        *firings = cost;
        return TC_PRODUCT_COMPLETE;
    }
    if (b.bits > SIZE_MAX / 2 || !charge(&cost, budget, a.ones - 1, 2 * b.bits))
        return TC_PRODUCT_BUDGET;
    size_t nw = 1 + (a.bits - 1) / 64, mw = 1 + (b.bits - 1) / 64;
    if (a.bits > SIZE_MAX - b.bits || nw + mw > SIZE_MAX / (2 * sizeof(uint64_t)))
        return TC_PRODUCT_ORDINARY;
    uint64_t *memory = calloc(2 * (nw + mw), sizeof *memory);
    if (!memory) return TC_PRODUCT_ORDINARY;
    uint64_t *left = memory, *right = left + nw, *low = right + mw, *high = low + mw;
    pack_number(t, p, x, left);
    pack_number(t, p, y, right);
    TcProductStatus status = product_words(left, a, right, b.bits, low, high, budget, &cost);
    if (status == TC_PRODUCT_COMPLETE) {
        TcTerm value = p->zero;
        for (size_t i = a.bits + b.bits; i-- > 0;) {
            unsigned bit = i < b.bits ? bit_at(low, i) : bit_at(high, i - b.bits);
            if (!bit && value == p->zero) continue;
            TcTerm node[] = {bit ? p->odd : p->even, value};
            value = tc_expression(t, node, 2);
            if (!value) { status = TC_PRODUCT_MEMORY; break; }
        }
        if (value) { *result = value; *firings = cost; }
    }
    free(memory);
    return status;
}
