class D(dict):
    pass
d = D(a=1)
d.update({'b': 2}, c=3)
print(sorted(d.items()), d.popitem(), d | {'z': 0})
d |= [('e', 5)]
print(d)
print(d['missing'])
