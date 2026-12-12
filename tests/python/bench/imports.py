# an import-heavy program: a package of 42 modules with relative imports, and stdlib modules
import re, enum, functools, collections, types, operator, keyword, reprlib, copyreg, string
total = 0
import ipkg.m0
total += ipkg.m0.f(0)
import ipkg.m1
total += ipkg.m1.f(1)
import ipkg.m2
total += ipkg.m2.f(2)
import ipkg.m3
total += ipkg.m3.f(3)
import ipkg.m4
total += ipkg.m4.f(4)
import ipkg.m5
total += ipkg.m5.f(5)
import ipkg.m6
total += ipkg.m6.f(6)
import ipkg.m7
total += ipkg.m7.f(7)
import ipkg.m8
total += ipkg.m8.f(8)
import ipkg.m9
total += ipkg.m9.f(9)
import ipkg.m10
total += ipkg.m10.f(10)
import ipkg.m11
total += ipkg.m11.f(11)
import ipkg.m12
total += ipkg.m12.f(12)
import ipkg.m13
total += ipkg.m13.f(13)
import ipkg.m14
total += ipkg.m14.f(14)
import ipkg.m15
total += ipkg.m15.f(15)
import ipkg.m16
total += ipkg.m16.f(16)
import ipkg.m17
total += ipkg.m17.f(17)
import ipkg.m18
total += ipkg.m18.f(18)
import ipkg.m19
total += ipkg.m19.f(19)
import ipkg.m20
total += ipkg.m20.f(20)
import ipkg.m21
total += ipkg.m21.f(21)
import ipkg.m22
total += ipkg.m22.f(22)
import ipkg.m23
total += ipkg.m23.f(23)
import ipkg.m24
total += ipkg.m24.f(24)
import ipkg.m25
total += ipkg.m25.f(25)
import ipkg.m26
total += ipkg.m26.f(26)
import ipkg.m27
total += ipkg.m27.f(27)
import ipkg.m28
total += ipkg.m28.f(28)
import ipkg.m29
total += ipkg.m29.f(29)
import ipkg.sub.leaf3 as leaf
total += leaf.X
total += len(re.findall(r'\d+', 'a1b22c333')) + len(enum.Enum('C', 'A B').__members__)
print(total)
