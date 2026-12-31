#include "program.h"
#include <assert.h>
#include <stdlib.h>

struct Pool {
    Expr *entries[16];
    Mark marks[16];
    unsigned used, depth;
};

static unsigned programs, allocations;

Arena *open_arena(void) {
    Arena *arena = malloc(sizeof(*arena));
    assert(arena);
    arena->pool = calloc(1,sizeof(*arena->pool));
    assert(arena->pool);
    return arena;
}

Expr *save_expr(Arena *arena, int value) {
    struct Pool *pool = arena->pool;
    assert(pool->used < 16);
    Expr *item = malloc(sizeof(*item));
    assert(item);
    *item = (Expr){value};
    pool->entries[pool->used++] = item;
    ++allocations;
    return item;
}

const Mark *checkpoint(Arena *arena) {
    struct Pool *pool = arena->pool;
    assert(pool->depth < 16);
    Mark *mark = &pool->marks[pool->depth++];
    *mark = (Mark){pool->used};
    return mark;
}

static void truncate_pool(struct Pool *pool, unsigned position) {
    assert(position <= pool->used);
    while (pool->used > position) {
        free(pool->entries[--pool->used]);
        --allocations;
    }
}

void rewind_to(Arena *arena, const Mark *mark) {
    struct Pool *pool = arena->pool;
    unsigned i = 0;
    while (i < pool->depth && &pool->marks[i] != mark) ++i;
    assert(i < pool->depth);
    truncate_pool(pool,mark->position);
    pool->depth = i+1;
}

void reset(Arena *arena) {
    truncate_pool(arena->pool,0);
    arena->pool->depth = 0;
}

void close_arena(Arena *arena) {
    reset(arena);
    free(arena->pool);
    free(arena);
}

void advance(Space *space) { ++space->revision; }
void change(Expr *expr) { ++expr->value; }

static Program *create(Program contents) {
    Program *p = malloc(sizeof(*p));
    assert(p);
    *p = contents;
    ++programs;
    return p;
}

Program *compile(const Expr *literal, const Space *space) {
    return create((Program){literal,space,NULL,space->revision});
}

Program *attempt(const Expr *literal) {
    return literal->value ? create((Program){.literal=literal}) : NULL;
}

Program *clone_program(const Program *program) { return create(*program); }

Program *bind_call(const Program *program, const Expr *input) {
    return create((Program){.parent=program,.literal=input});
}

Program *compile_input(Input source) {
    return create((Program){.literal=source.form.body});
}

void finish(Program *program) {
    assert(program && programs);
    --programs;
    free(program);
}

int run(const Program *program) {
    if (program->space) assert(program->space->revision == program->revision);
    return program->literal->value + (program->parent ? run(program->parent) : 0);
}

int evaluate(void);
int copied_fields(void);
int conditional(Expr *input);
int main(void) {
    Expr fail = {0}, ok = {8};
    assert(evaluate() == 21);
    assert(copied_fields() == 13);
    assert(conditional(&fail) == 0 && fail.value == 1);
    assert(conditional(&ok) == 8 && ok.value == 9);
    assert(!allocations && !programs);
    return 0;
}
