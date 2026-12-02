class Ret:
    def __init__(self):
        self.n = 0
    def __iter__(self):
        return self
    def __next__(self):
        self.n += 1
        if self.n > 2:
            raise StopIteration("done %d" % self.n)
        return self.n
def g():
    r = yield from Ret()
    print("yield from gave", r)
print(list(g()))
