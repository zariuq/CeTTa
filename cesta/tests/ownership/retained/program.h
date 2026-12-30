#ifndef RETAINED_PROGRAM_H
#define RETAINED_PROGRAM_H
typedef struct { int value; } Expr;
typedef struct { unsigned revision; } Space;
typedef struct { unsigned position; } Mark;
typedef struct { struct Pool *pool; } Arena;
typedef struct Program {
    const Expr *literal;
    const Space *space;
    const struct Program *parent;
    unsigned revision;
} Program;
typedef struct { Program *program; } Slot;
typedef struct { Slot prepared; } Saved;
typedef struct { const Expr *body; } Form;
typedef struct { Form form; } Input;

Arena *open_arena(void);
void close_arena(Arena *arena);
Expr *save_expr(Arena *arena, int value);
const Mark *checkpoint(Arena *arena);
void rewind_to(Arena *arena, const Mark *mark);
void reset(Arena *arena);
void advance(Space *space);
void change(Expr *expr);
Program *compile(const Expr *literal, const Space *space);
Program *attempt(const Expr *literal);
Program *clone_program(const Program *program);
Program *bind_call(const Program *program, const Expr *input);
Program *compile_input(Input source);
void finish(Program *program);
int run(const Program *program);
Program *prepare(Arena *saved, const Expr *source, const Space *space);
#endif
