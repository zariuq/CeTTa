; Convert a normalized tree to a disjoint list of prefix intervals. The
; test never reads the generator's accessors to calculate expected results.
(= (model:flatten (Node $zero $one) $prefix $depth)
   (let* (($left (* 2 $prefix))
          ($next (+ 1 $depth))
          ($lo (model:flatten $zero $left $next))
          ($hi (model:flatten $one (+ $left 1) $next)))
     (append $lo $hi)))
(= (model:flatten (cons Leaf (cons $mode $places)) $prefix $depth)
   (let $_checked (ct:require (or (== $mode "admits") (== $mode "reserved")) (UnknownCase $mode))
     ((Case $mode $prefix $depth $places))))

(= (model:section $row $key)
   (let $parts (filter-atom $row $item (if (is-expr $item) (== (car-atom $item) $key) false))
     (case $parts ((() ()) (($part) (cdr-atom $part)) ($_ (ct:fail (RepeatedSection $key)))))))

(= (model:pow2 $width)
   (foldl-atom (list:range $width) 1 $acc $_power (* 2 $acc)))

(= (model:hex $text)
   (foldl-atom (str:byte-values $text) 0 $acc $byte
     (let* (($digit (if (and (>= $byte 48) (<= $byte 57)) (- $byte 48)
                     (if (and (>= $byte 65) (<= $byte 70)) (- $byte 55)
                     (if (and (>= $byte 97) (<= $byte 102)) (- $byte 87) (ct:fail (BadHex $text)))))))
       (+ (* 16 $acc) $digit))))

(= (model:value $env $expr)
   (case $expr
     (((Pow2 $n) (model:pow2 (model:value $env $n)))
      ((Hex $text) (model:hex $text))
      ((cons Sum $parts) (foldl-atom $parts 0 $sum $part (+ $sum (model:value $env $part))))
      ((cons Times $parts) (foldl-atom $parts 1 $prod $part (* $prod (model:value $env $part))))
      ((Minus $a $b) (- (model:value $env $a) (model:value $env $b)))
      ($key (if (== (get-type $key) Number) $key
             (case (filter-atom $env $entry (== (car-atom $entry) $key))
               (((($_name $n)) $n) ($_ (ct:fail (UnknownLayoutConstant $key))))))))))

(= (model:constant $env (Const $name $expected $expression))
   (let* (($actual (model:value $env $expression))
          ($_same (ct:require (== $actual $expected) (WrongConstant $name $expected $actual))))
     (cons-atom ($name $actual) $env)))

(= (model:constants $row)
   (foldl-atom (model:section $row Constants) () $known $constant (model:constant $known $constant)))

(= (model:slots $fields) (list:range (size-atom $fields)))
(= (model:field $fields $i) (str:concat (car-atom (index-atom $fields $i)) ""))

(= (model:mask $fields $places $kinds)
   (foldl-atom (model:slots $fields) 0 $mask $i
     (let* (($kind (index-atom (index-atom $fields $i) 1))
            ($selected (filter-atom $kinds $known (== $kind $known)))
            ((Place $shift $bits $_offset $_lo $_hi) (index-atom $places $i)))
       (if (== $selected ()) $mask
           (+ $mask (* (model:pow2 $shift) (- (model:pow2 $bits) 1)))))))

(= (model:describe $row)
   (let* (($name (str:concat (index-atom $row 1) ""))
          ($width (index-atom $row 2))
          ($fields (model:section $row Fields))
          ($leaves (model:flatten (index-atom $row 4) 0 0))
          ($key (model:section $row Key))
          ($origin (model:section $row From))
          ($index (if (== $key ()) -1
                   (let ($slot) (filter-atom (model:slots $fields) $i
                                  (== (car-atom (index-atom $fields $i)) (car-atom $key)))
                     $slot)))
          ($constants (model:constants $row)))
     (Word $name $width $fields $leaves $index $origin $constants)))

(= (model:place (Place $shift $bits $offset $lo $hi))
   (str:join "" ("{" (format-args "{}, {}, UINT64_C({}), UINT64_C({}), UINT64_C({})"
                          ($shift $bits $offset $lo $hi)) "}")))

(= (model:leaf $arity (Case $mode $prefix $depth $places))
   (let* (($_arity (ct:require (== (size-atom $places) $arity) (WrongPlaceCount $places)))
          ($live (if (== $mode "admits") 1 0))
          ($members (str:join ", " (map-atom $places $place (model:place $place)))))
     (str:join "" ("    {" (format-args "{}, {}, UINT64_C({}), " ($live $depth $prefix))
                    "(const Slot[]){" $members "}}"))))

(= (model:descriptor (Word $name $width $fields $leaves $key $_origin $_constants))
   (let* (($arity (size-atom $fields))
          ($rows (map-atom $leaves $leaf (model:leaf $arity $leaf))))
     (str:join ""
       ("static const Layout desc_" $name " = {"
        (format-args "{}, {}, {}, {}, " ($width $arity (size-atom $leaves) $key))
        "(const Interval[]){\n" (str:join ",\n" $rows) "\n}};\n"))))

(= (model:oracle)
   "#include <stdio.h>
#include <stdlib.h>

typedef struct {
    unsigned shift, bits;
    uint64_t offset, lo, hi;
} Slot;

typedef struct {
    unsigned live, depth;
    uint64_t prefix;
    const Slot *slots;
} Interval;

typedef struct {
    unsigned width, arity, count;
    int key;
    const Interval *cases;
} Layout;

static uint64_t seed = UINT64_C(20261019);
static uint64_t random_word(void) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return seed;
}

static uint64_t mask(unsigned bits) {
    return bits == 64 ? UINT64_MAX : (UINT64_C(1) << bits) - 1;
}

static uint64_t at_bit(uint64_t value, unsigned shift) {
    return shift == 64 ? 0 : value << shift;
}

static uint64_t low(const Layout *w, const Interval *r) {
    return at_bit(r->prefix, w->width - r->depth);
}

static uint64_t high(const Layout *w, const Interval *r) {
    return low(w, r) | mask(w->width - r->depth);
}

static const Interval *select_word(const Layout *w, uint64_t x) {
    for (unsigned j = 0; j < w->count; ++j) {
        const Interval *r = &w->cases[j];
        if (x >= low(w, r) && x <= high(w, r)) return r;
    }
    fprintf(stderr, \"no declared interval for %llu\\n\", (unsigned long long)x);
    exit(2);
}

static uint64_t component(const Slot *slot, uint64_t x) {
    uint64_t bits = slot->bits ? ((x >> slot->shift) & mask(slot->bits)) : 0;
    return slot->offset + bits;
}

static int fits(const Slot *s, uint64_t x) {
    return x >= s->lo && x <= s->hi;
}

static int read_word(const Layout *w, uint64_t x, uint64_t *a) {
    const Interval *r = select_word(w, x);
    int ok = r->live;
    for (unsigned j = 0; j < w->arity; ++j) {
        a[j] = component(&r->slots[j], x);
        if (!fits(&r->slots[j], a[j])) ok = 0;
    }
    return ok;
}

static int encode_word(const Layout *w, const uint64_t *a, uint64_t *result) {
    *result = 0;
    for (unsigned i = 0; i < w->count; ++i) {
        const Interval *r = &w->cases[i];
        if (!r->live) continue;
        uint64_t x = low(w, r);
        unsigned j = 0;
        for (; j < w->arity; ++j) {
            const Slot *s = &r->slots[j];
            if (!fits(s, a[j])) break;
            x |= at_bit((a[j] - s->offset) & mask(s->bits), s->shift);
        }
        if (j == w->arity) {
            *result = x;
            return 1;
        }
    }
    return 0;
}

static uint64_t admitted_value(const Slot *s) {
    uint64_t width = s->hi - s->lo + 1;
    return s->lo + (width ? random_word() % width : random_word());
}

static uint64_t trial_value(const Slot *s, unsigned index, int only_valid) {
    unsigned n = only_valid ? 3 : 9;
    unsigned pick = index < n ? index : (unsigned)(random_word() % n);
    switch (pick) {
    case 0: return s->lo;
    case 1: return s->hi;
    case 2: return admitted_value(s);
    case 3: return s->lo + 1;
    case 4: return s->hi > s->lo ? s->hi - 1 : s->lo;
    case 5: return s->hi + 1;
    case 6: return s->lo ? s->lo - 1 : 0;
    case 7: return s->offset + at_bit(1, s->bits);
    default: return 0;
    }
}

static uint64_t trial_word(const Layout *w, unsigned i) {
    if (i < 2 * w->count) {
        const Interval *r = &w->cases[i / 2];
        return i % 2 ? high(w, r) : low(w, r);
    }
    i -= 2 * w->count;
    if (w->width == 8 && i < 256) return i;
    return random_word() & mask(w->width);
}

const Interval *select_key(const Layout *w, uint64_t x) {
    for (unsigned j = 0; j < w->count; ++j) {
        const Interval *r = &w->cases[j];
        if (r->live && fits(&r->slots[w->key], x)) return r;
    }
    return NULL;
}

uint64_t trial_key(const Layout *w, unsigned i) {
    if (i == 0) return 0;
    if (i == 1) return UINT64_MAX;
    i -= 2;
    if (i >= 5 * w->count) return random_word() & mask(40);
    const Slot *s = &w->cases[i / 5].slots[w->key];
    switch (i % 5) {
    case 0: return s->lo;
    case 1: return s->hi;
    case 2: return s->lo ? s->lo - 1 : 0;
    case 3: return s->hi < UINT64_MAX ? s->hi + 1 : UINT64_MAX;
    default: return s->lo + (s->hi - s->lo) / 2;
    }
}

static void check(const char *api, uint64_t got, uint64_t expected) {
    if (got != expected) {
        fprintf(stderr, \"%s got %llu, expected %llu\\n\", api,
                (unsigned long long)got, (unsigned long long)expected);
        exit(1);
    }
}
")

(= (model:expand $template $bindings)
   (foldl-atom $bindings $template $text $pair
     (let ($key $value) $pair (ct:replace $text $key $value))))

(= (model:call $api $args $expected)
   (format-args "        check(\"{}\", {}({}), {});\n" ($api $api $args $expected)))

(= (model:parts $name $fields $multi $i)
   (let* (($field (model:field $fields $i))
          ($api (format-args "{}_{}" ($name $field)))
          ($accessor (model:call $api "x" (format-args "parts[{}]" ($i))))
          ($bounds (if $multi
             (str:join "" (map-atom ("lo" "hi") $which
               (model:call (format-args "{}_{}" ($api $which)) "x"
                           (format-args "selected->slots[{}].{}" ($i $which))))) "")))
     (str:concat $accessor $bounds)))

(= (model:setter $name $fields $i)
   (let $api (format-args "{}_set_{}" ($name (model:field $fields $i)))
     (model:expand
       "    for (unsigned i = 0; i < 500; ++i) {
        uint64_t x = trial_word(w, i);
        const Slot *s = &w->cases[0].slots[@slot];
        uint64_t v = trial_value(s, i, 1);
        uint64_t remaining = x & ~at_bit(mask(s->bits), s->shift);
        uint64_t put = at_bit((v - s->offset) & mask(s->bits), s->shift);
        check(\"@api\", @api(x, v), (remaining | put) & mask(w->width));
    }\n"
       (("@slot" (str:number->string $i)) ("@api" $api)))))

(= (model:key-checks $name $fields $key)
   (let* (($field (model:field $fields $key))
          ($body (str:join "" (map-atom (model:slots $fields) $j
                   (str:join "" (map-atom ("lo" "hi") $side
                      (model:call (format-args "{}_{}_{}_for_{}" ($name (model:field $fields $j) $side $field))
                        "x" (format-args "r ? r->slots[{}].{} : 0" ($j $side))))))))
          ($admitted (model:call (format-args "{}_admits_{}" ($name $field)) "x" "r != NULL")))
     (str:join ""
       ("    for (unsigned i = 0; i < 502 + 5*w->count; ++i) {
        uint64_t x = trial_key(w, i);
        const Interval *r = select_key(w, x);\n"
        $body $admitted "    }\n"))))

(= (model:derived $name $fields $places)
   (let* (($any (model:mask $fields $places ("any-child")))
          ($all (model:mask $fields $places ("all-children")))
          ($own (model:mask $fields $places ("value" "fact" "reference")))
          ($cache (model:mask $fields $places ("cache")))
          ($once (model:mask $fields $places ("occurrence")))
          ($kept (+ (+ $any $all) (+ $own $cache)))
          ($every (+ $kept $once)))
     (if (== (+ (+ $any $all) (+ $cache $once)) 0) ""
       (model:expand
         "    for (unsigned i = 0; i < 300; ++i) {
        uint64_t any = 0, all = UINT64_C(@all);
        uint64_t acc = @name_derive_init();
        unsigned length = i < 6 ? i : (unsigned)(random_word() % 6);
        for (unsigned j = 0; j < length; ++j) {
            uint64_t child = random_word() & mask(w->width);
            any |= child;
            all &= child;
            acc = @name_derive_child(acc, child);
        }
        uint64_t own = random_word() & mask(w->width);
        check(\"@name_derive\", @name_derive_finish(acc, own),
              (any & UINT64_C(@any)) | all | (own & UINT64_C(@own)));
    }
    for (unsigned i = 0; i < 500; ++i) {
        uint64_t x = trial_word(w, i);
        check(\"@name_store\", @name_store(x), x & UINT64_C(@kept));
        check(\"@name_value_copy\", @name_value_copy(x), x & UINT64_C(@every));
        check(\"@name_relocate\", @name_relocate(x), x & UINT64_C(@every));
    }\n"
         (("@name" $name) ("@all" (str:number->string $all)) ("@any" (str:number->string $any))
          ("@own" (str:number->string $own)) ("@kept" (str:number->string $kept))
          ("@every" (str:number->string $every)))))))

(= (model:migrate $name $fields ($origin))
   (let* (($old (str:concat $origin ""))
          ($reads (str:join "" (map-atom (model:slots $fields) $i
                    (model:call (format-args "{}_{}" ($name (model:field $fields $i)))
                                "migrated" (format-args "parts[{}]" ($i)))))))
     (model:expand
        "    const Layout *old = &desc_@old;
    for (unsigned i = 0; i < 5000 + 2*old->count; ++i) {
        uint64_t x = trial_word(old, i), expected = 0;
        int valid = read_word(old, x, parts);
        if (valid && !encode_word(w, parts, &expected)) exit(3);
        uint64_t migrated = @name_from_@old(x);
        check(\"@name_from_@old\", migrated, expected);
        if (valid) {
@reads        }
    }\n"
       (("@name" $name) ("@old" $old) ("@reads" $reads)))))

(= (model:test (Word $name $width $fields $leaves $key $origin $constants))
   (let* (($arity (size-atom $fields))
          ($multi (> (size-atom $leaves) 1))
          ($slots (model:slots $fields))
          ($live (filter-atom $leaves $row (== (index-atom $row 1) "admits")))
          ($packable (or (>= $key 0) (== (size-atom $live) 1)))
          ($args (str:join ", " (map-atom $slots $i (format-args "parts[{}]" ($i)))))
          ($checks (str:join "" (map-atom $slots $i (model:parts $name $fields $multi $i))))
          ($bounds (if $multi "        const Interval *selected = select_word(w, x);\n" ""))
          ($pack (if $packable
                   (str:concat "                if (ok) " (model:call (str:concat $name "_pack") $args "encoded"))
                   ""))
          ($named (str:join "" (map-atom $constants $item
                    (let ($symbol $value) $item
                      (format-args "    check(\"{}_{}\", {}_{}, UINT64_C({}));\n"
                                   ($name $symbol $name $symbol $value))))))
          ($key-tests (if (< $key 0) "" (model:key-checks $name $fields $key)))
          ($set (if $multi "" (str:join "" (map-atom $slots $i (model:setter $name $fields $i)))))
          ($derive (if $multi "" (model:derived $name $fields (index-atom (car-atom $leaves) 4))))
          ($migrate (if (== $origin ()) "" (model:migrate $name $fields $origin))))
     (model:expand
       "static void test_@name(void) {
    const Layout *w = &desc_@name;
    uint64_t parts[@arity];
@constants    for (unsigned i = 0; i < 3000 + 2*w->count + (w->width == 8 ? 256u : 0u); ++i) {
        uint64_t x = trial_word(w, i);
        int valid = read_word(w, x, parts);
        check(\"@name_valid\", @name_valid(x), valid);
@bounds@parts    }
    for (unsigned l = 0; l < w->count; ++l) {
        const Interval *r = &w->cases[l];
        for (int positive = 0; positive <= (int)r->live; ++positive) {
            for (unsigned i = 0; i < 200; ++i) {
                for (unsigned j = 0; j < w->arity; ++j)
                    parts[j] = trial_value(&r->slots[j], i, positive);
                uint64_t encoded;
                int ok = encode_word(w, parts, &encoded);
                if (positive && !ok) exit(4);
                check(\"@name_admits\", @name_admits(@args), ok);
                check(\"@name_encode\", @name_encode(@args), encoded);
@pack            }
        }
    }
@key@set@derive@migrate}\n"
       (("@name" $name) ("@arity" (str:number->string $arity)) ("@constants" $named)
        ("@bounds" $bounds) ("@parts" $checks) ("@args" $args) ("@pack" $pack)
        ("@key" $key-tests) ("@set" $set) ("@derive" $derive) ("@migrate" $migrate)))))
