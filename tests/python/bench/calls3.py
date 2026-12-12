import sys
sys.path.insert(0, "lowmod")
from zf import zfill
s = "pkg.sub.module_name"
n = 0
for i in range(20000):
    n += len(zfill(s, 3))
print(n)
