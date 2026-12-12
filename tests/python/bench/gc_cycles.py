class Node:
    def __init__(self, v):
        self.v = v
        self.peer = None
s = 0
for i in range(10000):
    a = Node(i)
    b = Node(i + 1)
    a.peer = b
    b.peer = a
    s += a.v
print(s)
