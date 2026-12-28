"""Embed the grammar, law schemas and Relay proof source in the standalone tool."""
from pathlib import Path
import sys

grammar = Path(sys.argv[1]).read_bytes()
# Accept the block-comment spelling used by the Lean module loader too.
grammar += b'\ncomment "/-" "-/" ;\n'
# BNFC uses Unicode scalars, Cesta uses bytes. In valid UTF-8 only C2 BB
# denotes the closing delimiter. Keep every other multi-byte spelling.
source = """'«' (char - ["»"])* '»'""".encode()
target = b'{"\xc2\xab"} ((char - ["\xc2"]) | \'\xc2\' (char - ["\xbb"]))* {"\xc2\xbb"}'
if grammar.count(source) != 1:
    raise ValueError("review the QuotedName lexical rule for the byte lexer")
for name, data in [("module_grammar", grammar.replace(source, target)),
                   ("logic_module", Path(sys.argv[2]).read_bytes()),
                   ("structural_module", Path(sys.argv[3]).read_bytes()),
                   ("quorum_logic", Path(sys.argv[4]).read_bytes())]:
    print(f"static const unsigned char {name}[] = {{")
    for start in range(0, len(data), 24):
        print("    " + ", ".join(map(str, data[start:start+24])) + ",")
    print("    0\n};")
