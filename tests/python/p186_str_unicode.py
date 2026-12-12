samples = ["ǅungla straße", "ΣΑΣ ΟΔΟΣ", "İstanbul ıi", "ﬁne ﬂow", "hello WORLD 1x", "ǈǉǇ", "ŉ", "ὒ ᾳ", "١٢٣", "²³", "Ⅻ", "　 \x1c", "aͅΣ", "x y", "_ident", "1abc", "αβγ", "ΆΈ", "Σ", "aΣ'", "ʼn"]
for s in samples:
    print(repr(s), repr(s.upper()), repr(s.lower()), repr(s.title()), repr(s.swapcase()), repr(s.capitalize()), repr(s.casefold()))
    print(" ", s.isalpha(), s.isdigit(), s.isdecimal(), s.isnumeric(), s.isalnum(), s.isspace(), s.isprintable(), s.islower(), s.isupper(), s.istitle(), s.isidentifier(), s.isascii())
    print(" ", s.split(), s.strip(), s.center(20, "·"), s.zfill(6))
