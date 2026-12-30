#include "program.h"

Program *prepare(Arena *saved, const Expr *source, const Space *space) {
    Expr *key = save_expr(saved,source->value);
    return compile(key,space);
}

Program *forward(Arena *saved, const Expr *source, const Space *space) {
    return prepare(saved,source,space);
}

Program *duplicate(const Program *original) {
    return clone_program(original);
}

Program *transfer(Program *program) {
    return program;
}

Saved package(const Expr *body, const Space *space) {
    Saved result = {{compile(body,space)}};
    return result;
}

int evaluate(void) {
    Arena *temporary = open_arena();
    Arena *saved = open_arena();
    Space space = {4};
    Expr *body = save_expr(temporary,7);
    const Mark *base = checkpoint(saved);
    Program *first = forward(saved,body,&space);
    reset(temporary);

    Program *copy = duplicate(first);
    finish(first);
    Program *active = transfer(copy);
    const Mark *mark = checkpoint(saved);
    const Mark *alias = mark;
    Expr *scratch = save_expr(saved,2);
    int value = scratch->value;
    rewind_to(saved,alias);

    Expr input = {2};
    Program *call = bind_call(active,&input);
    value += run(call);
    finish(call);
    change(&input);
    call = bind_call(active,&input);
    value += run(call);
    finish(call);
    finish(active);
    rewind_to(saved,base);
    advance(&space);
    close_arena(temporary);
    close_arena(saved);
    return value;
}

int copied_fields(void) {
    Expr original = {6};
    Program *program = 0;
    {
        Input input = {{&original}};
        Input copy = input;
        program = compile_input(copy);
    }
    int value = run(program);
    finish(program);
    change(&original);
    Space space = {3};
    Saved before = package(&original,&space);
    Saved moved = before;
    value += run(moved.prepared.program);
    finish(moved.prepared.program);
    advance(&space);
    change(&original);
    return value;
}

int conditional(Expr *input) {
    Program *maybe = attempt(input);
    if (!maybe) {
        change(input);
        return 0;
    }
    int result = run(maybe);
    finish(maybe);
    change(input);
    return result;
}
