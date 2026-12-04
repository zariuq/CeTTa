"""Helper module."""
print("loading helper", __name__)
VALUE = 42
_hidden = 1
def twice(x):
    return 2 * x
__all__ = ["VALUE", "twice"]
