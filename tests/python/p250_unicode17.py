# Unicode 17.0 character properties and case mappings (differences from 15.1).

# Letters and case pairs added in Unicode 16.0 / 17.0:
# U+1C89 / U+1C8A: Cyrillic Capital / Small Letter Tje (16.0)
# U+A7CB: Latin Capital Letter Rams Horn -> lower U+0264 (16.0)
# U+A7CC / U+A7CD: Latin Capital / Small Letter S with Diagonal Stroke (16.0)
# U+10D40..U+10D41: Garay digits 0, 1 (16.0)
# U+16D40: Kirat Rai letter (16.0)
# U+1E5D0: Ol Onal letter (16.0)
# U+1E6C0: Tai Yo letter (17.0)
# U+10940: Sidetic letter (17.0)
# U+1FABE: Leafless Tree (16.0), U+1FAEA: Distorted Face (17.0)

samples = [
    0x1C89, 0x1C8A,
    0xA7CB, 0xA7CC, 0xA7CD,
    0x10D40, 0x10D41, 0x10D6E,
    0x16D40, 0x1E5D0, 0x1E6C0, 0x10940,
    0x1FABE, 0x1FAEA,
]

for cp in samples:
    c = chr(cp)
    print(
        hex(cp),
        c.isalpha(),
        c.isdecimal(),
        c.isdigit(),
        c.isnumeric(),
        c.isalnum(),
        c.islower(),
        c.isupper(),
        c.isprintable(),
        c.isidentifier(),
        [ord(x) for x in c.lower()],
        [ord(x) for x in c.upper()],
        [ord(x) for x in c.title()],
        [ord(x) for x in c.casefold()],
    )

# Case-mapped strings and identifiers using post-15.1 code points
print("1c89", chr(0x1C89).lower() == chr(0x1C8A), chr(0x1C8A).upper() == chr(0x1C89))
print("a7cb", chr(0xA7CB).lower() == chr(0x0264), chr(0x0264).upper() == chr(0xA7CB))
print("a7cc", chr(0xA7CC).lower() == chr(0xA7CD), chr(0xA7CD).upper() == chr(0xA7CC))
print("swap", (chr(0x1C89) + chr(0xA7CD)).swapcase() == (chr(0x1C8A) + chr(0xA7CC)))
print("id", ("a" + chr(0x1E6C0)).isidentifier(), chr(0x10940).isidentifier(), chr(0x10D40).isidentifier())
print("digits", (chr(0x10D40) + chr(0x10D41)).isdecimal(), (chr(0x10D40) + chr(0x10D41)).isdigit())
