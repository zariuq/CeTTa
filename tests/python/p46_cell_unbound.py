def outer():
    def inner():
        return x
    print(x)
    x = 1
outer()
