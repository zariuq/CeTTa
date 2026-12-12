# sys.argv with script arguments, flags, spaces, empty string, and Unicode.
import sys

print("ARGC:", len(sys.argv))
print("SCRIPT:", sys.argv[0].endswith("p253_sys_argv.py"))
print("ARGS:", sys.argv[1:])
for i, a in enumerate(sys.argv[1:], 1):
    print(i, repr(a), len(a))
