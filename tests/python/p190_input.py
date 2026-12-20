name = input("Name? ")
print("hi", name)
print(repr(input()))
try:
    input("more? ")
except EOFError as e:
    print("EOF", e)
