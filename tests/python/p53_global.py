x = 0
def bump():
    global x
    x += 1
    return x
bump(); bump()
print(x, bump())
def shadow():
    x = 100
    def get():
        global x
        return x
    return get(), x
print(shadow())
