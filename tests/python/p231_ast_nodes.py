import _ast
t = compile("x = f(1, *a, k=2)\nif x:\n    pass\n", "<s>", "exec", _ast.PyCF_ONLY_AST)
print(type(t).__name__, type(t).__module__, len(t.body))
a = t.body[0]
print(repr(a))
print(a.targets[0].id, a.value.func.id, a.value.keywords[0].arg, a.lineno, a.col_offset, a.end_col_offset)
print(a.targets[0].ctx is t.body[1].test.ctx, type(a.targets[0].ctx).__name__, t.body[1].test.ctx is a.value.func.ctx)
print(sorted(a.value.args[0].__dict__), a.value.args[0].kind)
e = compile("1 + 2 * 3", "<e>", "eval", _ast.PyCF_ONLY_AST)
print(repr(e), e.body.op.__class__.__name__)
n = _ast.Name("y")
print(repr(n), n.__dict__, n.end_lineno, hasattr(n, "lineno"))
for f in (lambda: _ast.Name(), lambda: _ast.Name("a", _ast.Load(), 3), lambda: _ast.Name(foo=1),
          lambda: _ast.Name("a", id="b"), lambda: _ast.FunctionDef("f")):
    try:
        f()
    except TypeError as ex:
        print("TypeError", ex)
print(sorted(_ast.arguments().__dict__.items()))
print(_ast.Constant(5).__reduce__()[:2], repr(_ast.Name("q").__replace__(id="r")))
code = compile(_ast.Module([_ast.Expr(_ast.Call(_ast.Name("print", _ast.Load(), lineno=1, col_offset=0),
                                                [_ast.Constant("built", lineno=1, col_offset=6)], [],
                                                lineno=1, col_offset=0), lineno=1, col_offset=0)], []),
               "<built>", "exec")
exec(code)
try:
    compile(_ast.Expression(_ast.Name("z", _ast.Load())), "<x>", "exec")
except TypeError as ex:
    print("TypeError", ex)
try:
    compile(_ast.Module([_ast.Pass()], []), "<x>", "exec")
except TypeError as ex:
    print("TypeError", ex)
print(_ast.PyCF_ONLY_AST, _ast.Name.__doc__, _ast.Name._fields, _ast.Name.__match_args__, _ast.expr._attributes)
