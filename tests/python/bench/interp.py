import sys
kind = sys.argv[1]
src = {
 "loop": "for i in range(2000):\n    pass\n",
 "call0": "def f():\n    return 1\nfor i in range(2000):\n    f()\n",
 "call1": "def f(a):\n    return a\nfor i in range(2000):\n    f(1)\n",
 "call3": "def f(a, b, c):\n    return a\nfor i in range(2000):\n    f(1, 2, 3)\n",
 "global": "g = 1\nfor i in range(2000):\n    x = g\n",
 "cell": "def mk():\n    c = 1\n    def f():\n        for i in range(2000):\n            x = c\n    return f\nmk()()\n",
 "local": "def f():\n    c = 1\n    for i in range(2000):\n        x = c\nf()\n",
 "tuple3": "def f():\n    for i in range(2000):\n        a, b, c = 1, 2, 3\nf()\n",
 "isnone": "def f():\n    w = None\n    for i in range(2000):\n        x = w is None\nf()\n",
 "dictget": "def f():\n    d = {'text': 1}\n    for i in range(2000):\n        x = d['text']\nf()\n",
 "slice": "def f():\n    s = 'pkg.sub.module'\n    for i in range(2000):\n        x = s[:3]\nf()\n",
}[kind]
exec(src, {})
