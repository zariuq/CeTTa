try:
    print(input("prompt: "))
except EOFError as e:
    print("EOF", e)
import sys
print(sys.stdin.read() == "")
