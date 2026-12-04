# The _sre module, as CPython 3.15's Modules/_sre/ defines it, over CeTTa's regex
# layer.  re._compiler compiles a pattern to sre's code; compile() reads that
# code into the layer's patterns (lib/re.metta's structured patterns: a
# sequence, an alternative, a repeat, a capture, a class of code points, an
# assertion, a backreference, a look-around, an atomic group, a group
# condition) and the layer matches them.  What sre decides per character at
# match time (a category, a case-insensitive comparison) is decided here once,
# as the class of the code points that pass it.  Positions are code points; a
# bytes-like subject is matched as the code points of its bytes.
"""Internal support module for sre"""

MAGIC = 20230612
CODESIZE = 4
MAXREPEAT = 4294967295
MAXGROUPS = 1073741823
copyright = " SRE 2.2.2 Copyright (c) 1997-2002 by Secret Labs AB "

_MAXCP = 0x10FFFF
_MAXSIZE = 9223372036854775807


def getcodesize():
    return CODESIZE


# ---------------------------------------------------------------- case

_lower = None   # code point -> the first code point of its lowercase, where another
_upper = None
_lower_of = None   # a lowercase first code point -> the others whose lowercase it is


def _case_tables():
    global _lower, _upper, _lower_of
    if _lower is None:
        lower = {}
        flat = _cetta_case_firsts("lower")
        for i in range(0, len(flat), 2):
            lower[flat[i]] = flat[i + 1]
        upper = {}
        flat = _cetta_case_firsts("upper")
        for i in range(0, len(flat), 2):
            upper[flat[i]] = flat[i + 1]
        lower_of = {}
        for cp, lo in lower.items():
            if lo in lower_of:
                lower_of[lo].append(cp)
            else:
                lower_of[lo] = [cp]
        _lower, _upper, _lower_of = lower, upper, lower_of


def ascii_iscased(character):
    return character < 128 and (65 <= character <= 90 or 97 <= character <= 122)


def unicode_iscased(character):
    _case_tables()
    return character != _lower.get(character, character) or character != _upper.get(character, character)


def ascii_tolower(character):
    if 65 <= character <= 90:
        return character + 32
    return character


def unicode_tolower(character):
    _case_tables()
    return _lower.get(character, character)


# ---------------------------------------------------------------- classes of code points
# A class is a sorted list of disjoint, non-adjacent (LOW, HIGH) ranges.

def _norm(ranges):
    out = []
    for lo, hi in sorted(ranges):
        if out and lo <= out[-1][1] + 1:
            if hi > out[-1][1]:
                out[-1] = (out[-1][0], hi)
        else:
            out.append((lo, hi))
    return out


def _complement(ranges):
    out = []
    prev = 0
    for lo, hi in ranges:
        if lo > prev:
            out.append((prev, lo - 1))
        prev = hi + 1
    if prev <= _MAXCP:
        out.append((prev, _MAXCP))
    return out


def _union(a, b):
    return _norm(a + b)


def _minus(a, b):
    return _intersect(a, _complement(b))


def _intersect(a, b):
    out = []
    i = j = 0
    while i < len(a) and j < len(b):
        lo = max(a[i][0], b[j][0])
        hi = min(a[i][1], b[j][1])
        if lo <= hi:
            out.append((lo, hi))
        if a[i][1] < b[j][1]:
            i += 1
        else:
            j += 1
    return out


def _contains(ranges, cp):
    lo, hi = 0, len(ranges)
    while lo < hi:
        mid = (lo + hi) // 2
        if ranges[mid][1] < cp:
            lo = mid + 1
        else:
            hi = mid
    return lo < len(ranges) and ranges[lo][0] <= cp


def _points(cps):
    return _norm([(c, c) for c in cps])


_moved = {}


def _preimage(ranges, mapping):
    # the code points whose image under MAPPING (identity where it has no
    # entry) lies in RANGES
    moved = _moved.get(id(mapping))
    if moved is None:
        moved = _moved[id(mapping)] = _points(mapping.keys())
    keep = _minus(ranges, moved)
    return _union(keep, _points([c for c, m in mapping.items() if _contains(ranges, m)]))


_ASCII_LOWER = {c: c + 32 for c in range(65, 91)}
_ASCII_UPPER = {c: c - 32 for c in range(97, 123)}


def _literal_ignore(c, uni):
    # the code points whose lowercase is C (C already lowercase)
    if not uni:
        return _points([c] + ([c - 32] if 97 <= c <= 122 else []))
    _case_tables()
    cps = list(_lower_of.get(c, ()))
    if _lower.get(c, c) == c:
        cps.append(c)
    return _points(cps)


def _loc_ignore_literal(c):
    # char_loc_ignore: CH, or a code point whose lowercase or uppercase is CH
    # (the locale's, which in a UTF-8 locale is ASCII's)
    cps = [c]
    if 97 <= c <= 122:
        cps.append(c - 32)
    if 65 <= c <= 90:
        cps.append(c + 32)
    return _points(cps)


_props_cache = {}


def _props(mask, extra=()):
    key = (mask, extra)
    r = _props_cache.get(key)
    if r is None:
        flat = _cetta_props_ranges(mask)
        r = _norm([(flat[i], flat[i + 1]) for i in range(0, len(flat), 2)] + [(c, c) for c in extra])
        _props_cache[key] = r
    return r


_ALPHA = 31                                 # Lu Ll Lt Lm Lo
_NUMERIC = 7 << 36                          # Numeric_Type Decimal, Digit, Numeric
_DECIMAL = 1 << 36
_SPACE = (1 << 22) | (7 << 39)              # Zs, bidirectional WS, B, S
_LINEBREAK = (1 << 23) | (1 << 40)          # Zl, bidirectional B

_ASCII_DIGIT = [(48, 57)]
_ASCII_SPACE = [(9, 13), (32, 32)]
_ASCII_WORD = [(48, 57), (65, 90), (95, 95), (97, 122)]


def _category(name):
    # sre_category: the class of a CATEGORY code
    negate = "_NOT_" in name
    base = name.replace("_NOT_", "_")
    if base == "CATEGORY_DIGIT":
        r = _ASCII_DIGIT
    elif base == "CATEGORY_SPACE":
        r = _ASCII_SPACE
    elif base in ("CATEGORY_WORD", "CATEGORY_LOC_WORD"):
        r = _ASCII_WORD
    elif base == "CATEGORY_LINEBREAK":
        r = [(10, 10)]
    elif base == "CATEGORY_UNI_DIGIT":
        r = _props(_DECIMAL)
    elif base == "CATEGORY_UNI_SPACE":
        r = _props(_SPACE)
    elif base == "CATEGORY_UNI_WORD":
        r = _props(_ALPHA | _NUMERIC, (95,))
    elif base == "CATEGORY_UNI_LINEBREAK":
        r = _props(_LINEBREAK)
    else:
        raise RuntimeError("internal error in regular expression engine")
    return _complement(r) if negate else r


def _python_words():
    return _props(_ALPHA | _NUMERIC, (95,))


# ---------------------------------------------------------------- sre's code read

_names = None


def _opnames():
    global _names
    if _names is None:
        from re import _constants
        _names = ({int(op): op.name for op in _constants.OPCODES},
                  {int(op): op.name for op in _constants.ATCODES},
                  {int(op): op.name for op in _constants.CHCODES})
    return _names


def _class(ranges):
    if not ranges:
        return ("re:zero",)
    flat = []
    for lo, hi in ranges:
        flat.append(lo)
        flat.append(hi)
    return ("re:class", ("py:ranges",) + tuple(flat))


_GREEDY = ("Greedy",)
_LAZY = ("Lazy",)


def _repeat(body, lo, hi, greed):
    if hi == MAXREPEAT:
        if lo == 0:
            return ("re:star", body, greed)
        if lo == 1:
            return ("re:plus", body, greed)
        return ("re:repeat-at-least", body, ("py:count", lo), greed)
    if lo == 0 and hi == 1:
        return ("re:optional", body, greed)
    if lo == hi:
        return ("re:repeat-exact", body, ("py:count", lo))
    return ("re:repeat-bounded", body, ("py:count", lo), ("py:count", hi - lo), greed)


class _Reader:
    # sre's code (re._compiler._code) read as the layer's pattern

    def __init__(self, code):
        self.code = code
        self.ops, self.ats, self.chs = _opnames()
        self.uses_words = False
        self.parent = {}   # a group -> the group it is inside (0 for none)
        self.group = 0     # the group being read

    def op(self, i):
        name = self.ops.get(self.code[i])
        if name is None:
            raise RuntimeError("invalid SRE code")
        return name

    def pattern(self):
        code = self.code
        i = 0
        if code and self.op(0) == "INFO":
            i = code[1] + 1
        items, i = self.items(i, len(code), None)
        if i >= len(code) or self.op(i) != "SUCCESS":
            raise RuntimeError("invalid SRE code")
        return ("py:seq",) + tuple(items)

    def items(self, i, end, stop):
        # the items from I up to END, or up to the end of the group STOP
        # (its closing MARK) or a JUMP (a branch's alternative, a group
        # condition's yes branch) when STOP is "jump"
        code = self.code
        out = []
        while i < end:
            name = self.op(i)
            if name == "SUCCESS":
                break
            if name == "JUMP" and stop == "jump":
                break
            if name == "MARK":
                mark = code[i + 1]
                if mark & 1:
                    if stop is not None and stop != "jump" and mark == stop:
                        return out, i + 2
                    raise RuntimeError("invalid SRE code")
                g = mark // 2 + 1
                self.parent[g] = self.group
                outer, self.group = self.group, g
                body, i = self.items(i + 2, end, mark + 1)
                self.group = outer
                out.append(("re:capture", g, ("py:seq",) + tuple(body)))
                continue
            item, i = self.item(i, name)
            out.append(item)
        if stop is not None and stop != "jump":
            raise RuntimeError("invalid SRE code")
        return out, i

    def item(self, i, name):
        code = self.code
        if name == "LITERAL":
            return ("re:literal", code[i + 1]), i + 2
        if name == "NOT_LITERAL":
            return _class(_complement([(code[i + 1], code[i + 1])])), i + 2
        if name in ("LITERAL_IGNORE", "LITERAL_UNI_IGNORE"):
            return _class(_literal_ignore(code[i + 1], name == "LITERAL_UNI_IGNORE")), i + 2
        if name in ("NOT_LITERAL_IGNORE", "NOT_LITERAL_UNI_IGNORE"):
            return _class(_complement(_literal_ignore(code[i + 1], name == "NOT_LITERAL_UNI_IGNORE"))), i + 2
        if name == "LITERAL_LOC_IGNORE":
            return _class(_loc_ignore_literal(code[i + 1])), i + 2
        if name == "NOT_LITERAL_LOC_IGNORE":
            return _class(_complement(_loc_ignore_literal(code[i + 1]))), i + 2
        if name == "ANY":
            return _class([(0, 9), (11, _MAXCP)]), i + 1
        if name == "ANY_ALL":
            return ("re:any",), i + 1
        if name == "FAILURE":
            return ("re:zero",), i + 1
        if name in ("IN", "IN_IGNORE", "IN_UNI_IGNORE", "IN_LOC_IGNORE"):
            end = i + 1 + code[i + 1]
            ranges = self.charset(i + 2, end - 1, name)
            return _class(ranges), end
        if name == "CATEGORY":
            return _class(_category(self.chs[code[i + 1]])), i + 2
        if name == "AT":
            return self.at(self.ats[code[i + 1]]), i + 2
        if name == "BRANCH":
            alts = []
            j = i + 1
            while code[j]:
                skip = code[j]
                body, k = self.items(j + 1, j + skip, "jump")
                if self.op(k) != "JUMP":
                    raise RuntimeError("invalid SRE code")
                alts.append(("py:seq",) + tuple(body))
                j += skip
            return ("py:alt",) + tuple(alts), j + 1
        if name in ("REPEAT", "MAX_REPEAT", "MIN_REPEAT"):
            skip, lo, hi = code[i + 1], code[i + 2], code[i + 3]
            end = i + 1 + skip
            body, k = self.items(i + 4, end, None)
            until = self.op(end)
            if until not in ("MAX_UNTIL", "MIN_UNTIL"):
                raise RuntimeError("invalid SRE code")
            return _repeat(("py:seq",) + tuple(body), lo, hi, _GREEDY if until == "MAX_UNTIL" else _LAZY), end + 1
        if name in ("REPEAT_ONE", "MIN_REPEAT_ONE", "POSSESSIVE_REPEAT_ONE", "POSSESSIVE_REPEAT"):
            skip, lo, hi = code[i + 1], code[i + 2], code[i + 3]
            end = i + 1 + skip
            body, k = self.items(i + 4, end - 1, None)
            r = _repeat(("py:seq",) + tuple(body), lo, hi, _LAZY if name == "MIN_REPEAT_ONE" else _GREEDY)
            if name.startswith("POSSESSIVE"):
                r = ("re:atomic", r)
            return r, end
        if name == "ATOMIC_GROUP":
            end = i + 1 + code[i + 1]
            body, k = self.items(i + 2, end - 1, None)
            return ("re:atomic", ("py:seq",) + tuple(body)), end
        if name in ("ASSERT", "ASSERT_NOT"):
            end = i + 1 + code[i + 1]
            back = code[i + 2]
            body, k = self.items(i + 3, end - 1, None)
            body = ("py:seq",) + tuple(body)
            if back:
                head = "re:lookbehind" if name == "ASSERT" else "re:not-lookbehind"
                return (head, ("Forward",), body), end
            return ("re:lookahead" if name == "ASSERT" else "re:not-lookahead", body), end
        if name in ("GROUPREF", "GROUPREF_IGNORE", "GROUPREF_UNI_IGNORE", "GROUPREF_LOC_IGNORE"):
            how = ("Exact",) if name == "GROUPREF" else ("LowercaseFold",) if name == "GROUPREF_UNI_IGNORE" \
                else ("AsciiFold",)
            return ("re:backref", code[i + 1] + 1, how), i + 2
        if name == "GROUPREF_EXISTS":
            g = code[i + 1] + 1
            target = i + 1 + code[i + 2]
            yes, k = self.items(i + 3, target, "jump")
            no = ()
            after = target
            if k < target and self.op(k) == "JUMP":
                after = k + 1 + code[k + 1]
                no, k = self.items(k + 2, after, None)
            return ("re:if-group", g, ("py:seq",) + tuple(yes), ("py:seq",) + tuple(no)), after
        raise RuntimeError("invalid SRE code")

    def at(self, name):
        if name in ("AT_BEGINNING", "AT_BEGINNING_STRING"):
            return ("re:assert", "text-start")
        if name == "AT_BEGINNING_LINE":
            return ("re:assert", "line-start")
        if name == "AT_END":
            # the end, or a newline that ends the text
            return ("re:lookahead", ("py:seq", ("re:optional", ("re:literal", 10), _GREEDY), ("re:assert", "text-end")))
        if name == "AT_END_LINE":
            return ("re:assert", "line-end")
        if name == "AT_END_STRING":
            return ("re:assert", "text-end")
        # a boundary between a word's code point and another (an empty text
        # has none: \B holds there, as since 3.14)
        if name in ("AT_BOUNDARY", "AT_LOC_BOUNDARY"):
            return ("re:assert", "ascii-word-boundary")
        if name in ("AT_NON_BOUNDARY", "AT_LOC_NON_BOUNDARY"):
            return ("re:assert", "not-ascii-word-boundary")
        if name == "AT_UNI_BOUNDARY":
            self.uses_words = True
            return ("re:assert", "word-boundary")
        if name == "AT_UNI_NON_BOUNDARY":
            self.uses_words = True
            return ("re:assert", "not-word-boundary")
        raise RuntimeError("invalid SRE code")

    def charset(self, i, end, kind):
        # SRE(charset): the items in order, each a class; the first that
        # holds the code point answers, a NEGATE before it flips the answer,
        # and none answers the opposite of the last
        code = self.code
        uni = kind == "IN_UNI_IGNORE"
        answer = True
        members = []
        covered = []
        while i < end:
            name = self.op(i)
            if name == "NEGATE":
                answer = not answer
                i += 1
                continue
            if name == "LITERAL":
                s = [(code[i + 1], code[i + 1])]
                i += 2
            elif name == "RANGE":
                s = [(code[i + 1], code[i + 2])]
                i += 3
            elif name == "RANGE_UNI_IGNORE":
                # the range, or a code point whose uppercase is in it
                lo, hi = code[i + 1], code[i + 2]
                _case_tables()
                s = _norm([(lo, hi)] + [(c, c) for c, u in _upper.items() if lo <= u <= hi])
                i += 3
            elif name == "CHARSET":
                s = self.bits(i + 1, 0)
                i += 9
            elif name == "BIGCHARSET":
                s, i = self.bigcharset(i)
            elif name == "CATEGORY":
                s = _category(self.chs[code[i + 1]])
                i += 2
            else:
                raise RuntimeError("invalid SRE code")
            if answer:
                members = _union(members, _minus(s, covered))
            covered = _union(covered, s)
        if not answer:
            members = _union(members, _complement(covered))
        # what sre compares: the lowercase of the code point (IN_IGNORE,
        # IN_UNI_IGNORE), or it and its uppercase (IN_LOC_IGNORE)
        if kind == "IN_IGNORE":
            return _preimage(members, _ASCII_LOWER)
        if kind == "IN_UNI_IGNORE":
            _case_tables()
            return _preimage(members, _lower)
        if kind == "IN_LOC_IGNORE":
            lowered = _preimage(members, _ASCII_LOWER)
            raised = _intersect(_preimage(members, _ASCII_UPPER), _points(_ASCII_UPPER.keys()))
            return _union(lowered, raised)
        return members

    def bits(self, i, base):
        # a 256-bit set of eight 32-bit words, its code points from BASE
        out = []
        for w in range(8):
            word = self.code[i + w]
            for b in range(32):
                if word >> b & 1:
                    out.append((base + w * 32 + b, base + w * 32 + b))
        return _norm(out)

    def bigcharset(self, i):
        code = self.code
        count = code[i + 1]
        blocks = []
        for w in range(64):
            word = code[i + 2 + w]
            for k in range(4):
                blocks.append(word >> (8 * k) & 255)
        first = i + 66
        out = []
        for high in range(256):
            out.extend(self.bits(first + blocks[high] * 8, high * 256))
        return _norm(out), first + count * 8


# ---------------------------------------------------------------- the objects

def compile(pattern, flags, code, groups, groupindex, indexgroup):
    return Pattern(pattern, flags, code, groups, groupindex, indexgroup)


def template(pattern, template):
    return SRE_Template(pattern, template)


class Pattern:
    """Compiled regular expression object."""
    __module__ = "re"

    def __init__(self, pattern, flags, code, groups, groupindex, indexgroup):
        self._pattern = pattern
        self._flags = flags
        self._code = list(code)
        self._groups = groups
        self._groupindex = dict(groupindex)
        self._indexgroup = tuple(indexgroup)
        if pattern is None:
            self._isbytes = -1
        else:
            self._isbytes = 0 if isinstance(pattern, str) else 1
        reader = _Reader(self._code)
        term = reader.pattern()
        self._parent = reader.parent
        words = _python_words() if reader.uses_words else []
        flat = []
        for lo, hi in words:
            flat.append(lo)
            flat.append(hi)
        names = tuple(indexgroup[i] if i < len(indexgroup) else None for i in range(1, groups + 1))
        self._prog = _cetta_re_compile(term, names, tuple(flat))

    pattern = property(lambda self: self._pattern, doc="The pattern string from which the RE object was compiled.")
    flags = property(lambda self: self._flags, doc="The regex matching flags.")
    groups = property(lambda self: self._groups, doc="The number of capturing groups in the pattern.")

    @property
    def groupindex(self):
        """A dictionary mapping group names to group numbers."""
        return type(type.__dict__)(self._groupindex)

    def _subject(self, string):
        # getstring and the pattern's kind of text: (TEXT, DATA, IS-BYTES), TEXT
        # the code points matched, DATA what a slice of the subject is taken from
        if isinstance(string, str):
            if self._isbytes > 0:
                raise TypeError("cannot use a bytes pattern on a string-like object")
            return string, string, False
        if not isinstance(string, (bytes, bytearray, memoryview)):
            raise TypeError("expected string or bytes-like object, got '" + type(string).__name__ + "'")
        data = bytes(string)
        if self._isbytes == 0:
            raise TypeError("cannot use a string pattern on a bytes-like object")
        return data.decode("latin-1"), data, True

    def _bounds(self, text, pos, endpos):
        n = len(text)
        pos = 0 if pos < 0 else n if pos > n else pos
        endpos = 0 if endpos < 0 else n if endpos > n else endpos
        return pos, endpos

    def _find(self, text, pos, endpos, mode, advance):
        if pos > endpos:
            return None
        return _cetta_re_find(self._prog, text, mode, pos, endpos, 1 if advance else 0)

    def _match(self, string, pos, endpos, mode):
        text, data, isbytes = self._subject(string)
        pos, endpos = self._bounds(text, pos, endpos)
        spans = self._find(text, pos, endpos, mode, False)
        if spans is None:
            return None
        return Match(self, string, data, isbytes, pos, endpos, spans)

    def match(self, string, pos=0, endpos=_MAXSIZE):
        """Matches zero or more characters at the beginning of the string."""
        return self._match(string, pos, endpos, 1)

    def prefixmatch(self, string, pos=0, endpos=_MAXSIZE):
        """Matches zero or more characters at the beginning of the string."""
        return self._match(string, pos, endpos, 1)

    def fullmatch(self, string, pos=0, endpos=_MAXSIZE):
        """Matches against all of the string."""
        return self._match(string, pos, endpos, 2)

    def search(self, string, pos=0, endpos=_MAXSIZE):
        """Scan through string looking for a match, and return a corresponding match object instance.

Return None if no position in the string matches."""
        return self._match(string, pos, endpos, 0)

    def _slice(self, data, isbytes, a, b):
        return data[a:b]

    def findall(self, string, pos=0, endpos=_MAXSIZE):
        """Return a list of all non-overlapping matches of pattern in string."""
        text, data, isbytes = self._subject(string)
        pos, endpos = self._bounds(text, pos, endpos)
        out = []
        empty = b"" if isbytes else ""
        advance = False
        while pos <= endpos:
            spans = self._find(text, pos, endpos, 0, advance)
            if spans is None:
                break
            if self._groups == 0:
                item = data[spans[0]:spans[1]]
            elif self._groups == 1:
                item = data[spans[2]:spans[3]] if spans[2] >= 0 else empty
            else:
                item = tuple(data[spans[2 * g]:spans[2 * g + 1]] if spans[2 * g] >= 0 else empty
                             for g in range(1, self._groups + 1))
            out.append(item)
            advance = spans[1] == spans[0]
            pos = spans[1]
        return out

    def finditer(self, string, pos=0, endpos=_MAXSIZE):
        """Return an iterator over all non-overlapping matches for the RE pattern in string.

For each match, the iterator returns a match object."""
        return iter(self.scanner(string, pos, endpos).search, None)

    def scanner(self, string, pos=0, endpos=_MAXSIZE):
        return SRE_Scanner(self, string, pos, endpos)

    def split(self, string, maxsplit=0):
        """Split string by the occurrences of pattern."""
        text, data, isbytes = self._subject(string)
        out = []
        n = 0
        last = pos = 0
        end = len(text)
        advance = False
        while not maxsplit or n < maxsplit:
            spans = self._find(text, pos, end, 0, advance)
            if spans is None:
                break
            out.append(data[last:spans[0]])
            for g in range(1, self._groups + 1):
                out.append(data[spans[2 * g]:spans[2 * g + 1]] if spans[2 * g] >= 0 else None)
            n += 1
            advance = spans[1] == spans[0]
            last = pos = spans[1]
        out.append(data[last:end])
        return out

    def _subx(self, repl, string, count):
        # pattern_subx
        text, data, isbytes = self._subject(string)
        if callable(repl):
            kind, filter = 0, repl
        else:
            if isinstance(repl, memoryview):
                repl = bytes(repl)
            literal = isinstance(repl, (str, bytes, bytearray)) and (
                "\\" not in repl if isinstance(repl, str) else b"\\" not in repl)
            if literal:
                kind, filter = 1, repl
            else:
                import re
                filter = re._compile_template(self, repl)
                if not filter._items:
                    kind, filter = 1, filter._literal
                else:
                    kind = 2
        pieces = []
        i = 0
        n = 0
        pos = 0
        end = len(text)
        advance = False
        while not count or n < count:
            spans = self._find(text, pos, end, 0, advance)
            if spans is None:
                break
            b, e = spans[0], spans[1]
            if i < b:
                pieces.append(data[i:b])
            if kind == 0:
                item = filter(Match(self, string, data, isbytes, 0, end, spans))
            elif kind == 1:
                item = filter
            else:
                item = filter._expand(Match(self, string, data, isbytes, 0, end, spans))
            if item is not None:
                pieces.append(item)
            i = e
            n += 1
            advance = e == b
            pos = e
        if i < end:
            pieces.append(data[i:end])
        if n == 0 and type(string) in (str, bytes):
            return string, 0
        return (b"" if isbytes else "").join(pieces), n

    def sub(self, repl, string, count=0):
        """Return the string obtained by replacing the leftmost non-overlapping occurrences of pattern in string by the replacement repl."""
        return self._subx(repl, string, count)[0]

    def subn(self, repl, string, count=0):
        """Return the tuple (new_string, number_of_subs_made) found by replacing the leftmost non-overlapping occurrences of pattern with the replacement repl."""
        return self._subx(repl, string, count)

    def __repr__(self):
        flags = self._flags
        # re.UNICODE is left out for a str pattern
        if self._isbytes == 0 and flags & (4 | 32 | 256) == 32:
            flags &= ~32
        if flags == 0:
            return "re.compile(" + repr(self._pattern)[:200] + ")"
        items = []
        for name, value in (("re.IGNORECASE", 2), ("re.LOCALE", 4), ("re.MULTILINE", 8), ("re.DOTALL", 16),
                            ("re.UNICODE", 32), ("re.VERBOSE", 64), ("re.DEBUG", 128), ("re.ASCII", 256)):
            if flags & value:
                items.append(name)
                flags &= ~value
        if flags:
            items.append(hex(flags))
        return "re.compile(" + repr(self._pattern)[:200] + ", " + "|".join(items) + ")"

    def __eq__(self, other):
        if not isinstance(other, Pattern):
            return NotImplemented
        return (self is other or self._flags == other._flags and self._isbytes == other._isbytes
                and self._code == other._code and self._pattern == other._pattern)

    def __ne__(self, other):
        r = self.__eq__(other)
        return r if r is NotImplemented else not r

    def __hash__(self):
        return hash(self._pattern) ^ hash(tuple(self._code)) ^ self._flags ^ self._isbytes

    def __copy__(self):
        return self

    def __deepcopy__(self, memo):
        return self

    __class_getitem__ = classmethod(type(list[int]))


class Match:
    """The result of re.match() and re.search().
Match objects always have a boolean value of True."""
    __module__ = "re"

    def __init__(self, pattern, string, data, isbytes, pos, endpos, spans):
        self._re = pattern
        self._string = string
        self._data = data
        self._isbytes = isbytes
        self._pos = pos
        self._endpos = endpos
        self._spans = spans

    re = property(lambda self: self._re, doc="The regular expression object.")
    string = property(lambda self: self._string, doc="The string passed to match() or search().")
    pos = property(lambda self: self._pos, doc="The index into the string at which the RE engine started looking for a match.")
    endpos = property(lambda self: self._endpos, doc="The index into the string beyond which the RE engine will not go.")

    def _index(self, group):
        # match_getindex
        if isinstance(group, int):
            i = group
        else:
            i = -1
            n = self._re._groupindex.get(group)
            if isinstance(n, int):
                i = n
        if i < 0 or i > self._re._groups:
            raise IndexError("no such group")
        return i

    def _slice(self, i, default):
        a = self._spans[2 * i]
        if a < 0:
            return default
        return self._data[a:self._spans[2 * i + 1]]

    def group(self, *args):
        """group([group1, ...]) -> str or tuple.
    Return subgroup(s) of the match by indices or names.
    For 0 returns the entire match."""
        if not args:
            return self._slice(0, None)
        if len(args) == 1:
            return self._slice(self._index(args[0]), None)
        return tuple(self._slice(self._index(g), None) for g in args)

    def __getitem__(self, group):
        """Return self[key]."""
        return self._slice(self._index(group), None)

    def groups(self, default=None):
        """Return a tuple containing all the subgroups of the match, from 1."""
        return tuple(self._slice(i, default) for i in range(1, self._re._groups + 1))

    def groupdict(self, default=None):
        """Return a dictionary containing all the named subgroups of the match, keyed by the subgroup name."""
        return {name: self._slice(self._index(name), default) for name in self._re._groupindex}

    def start(self, group=0):
        """Return index of the start of the substring matched by group."""
        return self._spans[2 * self._index(group)]

    def end(self, group=0):
        """Return index of the end of the substring matched by group."""
        return self._spans[2 * self._index(group) + 1]

    def span(self, group=0):
        """For match object m, return the 2-tuple (m.start(group), m.end(group))."""
        i = self._index(group)
        return (self._spans[2 * i], self._spans[2 * i + 1])

    @property
    def regs(self):
        return tuple((self._spans[2 * i], self._spans[2 * i + 1]) for i in range(self._re._groups + 1))

    @property
    def lastindex(self):
        """The integer index of the last matched capturing group."""
        # the group closed last: the one that ends last, and of groups that
        # end together, the outer one, or of siblings the later one
        best = None
        parent = self._re._parent
        for g in range(1, self._re._groups + 1):
            if self._spans[2 * g] < 0:
                continue
            if best is None:
                best = g
                continue
            e, be = self._spans[2 * g + 1], self._spans[2 * best + 1]
            if e > be:
                best = g
            elif e == be and _encloses(parent, g, best):
                best = g
            elif e == be and not _encloses(parent, best, g) and g > best:
                best = g
        return best

    @property
    def lastgroup(self):
        """The name of the last matched capturing group."""
        i = self.lastindex
        if i is None or i >= len(self._re._indexgroup):
            return None
        return self._re._indexgroup[i]

    def expand(self, template):
        """Return the string obtained by doing backslash substitution on the string template, as done by the sub() method."""
        import re
        return re._compile_template(self._re, template)._expand(self)

    def __repr__(self):
        return ("<" + type(self).__module__ + "." + type(self).__qualname__ + " object; span=("
                + str(self._spans[0]) + ", " + str(self._spans[1]) + "), match=" + repr(self._slice(0, None))[:50] + ">")

    def __copy__(self):
        return self

    def __deepcopy__(self, memo):
        return self

    __class_getitem__ = classmethod(type(list[int]))


def _encloses(parent, outer, inner):
    g = parent.get(inner)
    while g:
        if g == outer:
            return True
        g = parent.get(g)
    return False


class SRE_Scanner:
    def __init__(self, pattern, string, pos, endpos):
        self._pattern = pattern
        self._string = string
        self._text, self._data, self._isbytes = pattern._subject(string)
        self._pos, self._endpos = pattern._bounds(self._text, pos, endpos)
        self._start = self._pos
        self._advance = False

    pattern = property(lambda self: self._pattern)

    def _next(self, mode):
        if self._start is None:
            return None
        spans = self._pattern._find(self._text, self._start, self._endpos, mode, self._advance)
        if spans is None:
            self._start = None
            return None
        self._advance = spans[1] == spans[0]
        self._start = spans[1]
        return Match(self._pattern, self._string, self._data, self._isbytes, self._pos, self._endpos, spans)

    def match(self):
        return self._next(1)

    def prefixmatch(self):
        return self._next(1)

    def search(self):
        return self._next(0)


class SRE_Template:
    # _sre.template: a parsed replacement's literals and group indices,
    # [LITERAL, GROUP, LITERAL, ..., GROUP, LITERAL]
    def __init__(self, pattern, template):
        if type(template) is not list:
            raise TypeError("template() argument 2 must be list, not " + type(template).__name__)
        self._literal = template[0]
        self._items = []
        for k in range(1, len(template), 2):
            index = template[k]
            if not isinstance(index, int) or index < 0:
                raise TypeError("invalid template")
            self._items.append((index, template[k + 1]))

    def _expand(self, match):
        out = [self._literal]
        for index, literal in self._items:
            if index > match._re._groups:
                raise IndexError("no such group")
            item = match._slice(index, None)
            if item is not None:
                out.append(item)
            out.append(literal)
        return (b"" if isinstance(self._literal, bytes) else "").join(out)
