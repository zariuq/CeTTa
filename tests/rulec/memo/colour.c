#include "colour.h"

#include <assert.h>
#include <inttypes.h>

typedef struct {
    TbMap *backing;
    uint64_t theory;
    TbMap *pinned_backing;
    uint64_t pinned_revision, pinned_theory, edition;
} View;

static bool read_version(void *data, uint64_t *version) {
    View *view = data;
    uint64_t revision = view->backing->revision;
    if (view->pinned_backing != view->backing || view->pinned_revision != revision ||
        view->pinned_theory != view->theory) {
        view->pinned_backing = view->backing;
        view->pinned_revision = revision;
        view->pinned_theory = view->theory;
        tb_revision_advance(&view->edition);
    }
    if (revision == UINT64_MAX || view->edition == UINT64_MAX) return false;
    *version = view->edition;
    return true;
}

static TbTerm backing_colour(void *data, TbTerm name) {
    const View *view = data;
    TbTerm colour = tb_map_get(view->backing, name);
    return colour == TB_NONE ? TB_NONE : TB_INT(TB_INT_VAL(colour) + view->theory);
}

static TbTerm replacement_colour(void *data, TbTerm name) {
    TbTerm colour = backing_colour(data, name);
    return colour == TB_NONE ? TB_NONE : TB_INT(TB_INT_VAL(colour) + 32);
}

static void answer(TbTerm value) {
    if (value == TB_NONE) puts("result");
    else {
        assert(TB_IS_INT(value));
        printf("result %" PRIu32 "\n", TB_INT_VAL(value));
    }
}

static void check_rollover(void) {
    TbMemo1 table;
    tb_memo1_init(&table, 16);
    tb_memo1_put(&table, 1, TB_INT(0), TB_INT(1));
    uint32_t epoch = UINT32_MAX;
    uint64_t saved = 99, current = 100;
    uint32_t resumed = tb_memo_observe(&epoch, &saved, &current, 1, table.s,
                                      ((size_t)table.mask + 1) * sizeof(*table.s));
    assert(resumed == 1 && tb_memo1_get(&table, resumed, TB_INT(0)) == TB_NONE);
    current = UINT64_MAX;
    assert(tb_memo_observe(&epoch, &saved, &current, 1, table.s,
                           ((size_t)table.mask + 1) * sizeof(*table.s)) == 0);
    tb_memo1_free(&table);
}

static bool publish(memo_colour_Ctx *ctx, char request, TbTerm key, TbTerm value) {
#ifdef memo_colour_CHECKED_ADMISSIONS
    TbReadCut receipt = {.retain_firing = true};
    TbAdmissionStatus status;
#define ISSUE(name, ...) memo_colour_act_checked_##name(ctx, &receipt, __VA_ARGS__)
#else
    bool status;
#define ISSUE(name, ...) memo_colour_act_##name(ctx, __VA_ARGS__)
#endif
    switch (request) {
    case 'p': status = ISSUE(paint, key, value); break;
    case 'd': status = ISSUE(erase, key); break;
    case 'a': status = ISSUE(rename, key, value); break;
    case 'c': status = ISSUE(copy_colour, key, value); break;
    case 'm': status = ISSUE(marker, key, value); break;
    default: abort();
    }
#undef ISSUE
#ifdef memo_colour_CHECKED_ADMISSIONS
    assert(status == TB_ADMISSION_ADMITTED || status == TB_ADMISSION_REFUSED);
    bool committed = status == TB_ADMISSION_ADMITTED;
    assert(receipt.committed == committed);
    tb_read_cut_free(&receipt);
    return committed;
#else
    return status;
#endif
}

int main(int argc, char **argv) {
    assert(argc == 2);
    bool memo = strcmp(argv[1], "on") == 0;
    assert(memo || strcmp(argv[1], "off") == 0);
    memo_colour_Ctx ctx;
    memo_colour_init(&ctx, 64);
    if (!memo) ctx.S.memo_mask = 0;
    TbMap backings[2] = {0};
    View views[2] = {{.backing = &backings[0]}, {.backing = &backings[0]}};
    ctx.host_ud = &views[0];
    ctx.rel_backing = backing_colour;
    memo_colour_bind_read_backing(&ctx, read_version);

    char kind;
    uint32_t a, b;
    uint64_t table_hits = 0;
    while (scanf(" %c %" SCNu32 " %" SCNu32, &kind, &a, &b) == 3) {
        TbTerm key = TB_INT(a), value = TB_INT(b);
        View *view = ctx.host_ud;
        switch (kind) {
        case 'p': case 'd': case 'a': case 'c': case 'm':
            printf("commit %d\n", publish(&ctx, kind, key, value));
            break;
        case 'r': answer(memo_colour_fn_ask_colour_at(&ctx, key)); break;
        case 'l': answer(memo_colour_fn_ask_route_colour(&ctx, key)); break;
        case 'v': answer(memo_colour_fn_ask_from_view(&ctx, key)); break;
        case 'n': answer(memo_colour_fn_ask_unpainted(&ctx, key) ? TB_INT(1) : TB_NONE); break;
        case 'i': answer(memo_colour_fn_ask_same_name(&ctx, key)); break;
        case 'b': tb_map_put(view->backing, key, value); break;
        case 'x': view->backing = &backings[a % 2]; break;
        case 't': view->theory = a; break;
        case 'o': ctx.host_ud = &views[a % 2]; break;
        case 'j': ctx.rel_backing = a ? replacement_colour : backing_colour; break;
        case 'u': memo_colour_bind_read_backing(&ctx, a ? read_version : NULL); break;
        case 'e': (void)tb_map_del(view->backing, key); break;
        case 'z': tb_map_free(&ctx.map_colour); break;
        case 's': {
            uint64_t warm = ctx.memo_ask_colour_at.hits;
            TbList result = memo_colour_fn_ask_report_colours(&ctx, key);
            table_hits += ctx.memo_ask_colour_at.hits - warm;
            fputs("result", stdout);
            for (size_t i = 0; i < result.len; ++i) {
                assert(TB_IS_INT(result.items[i]));
                printf(" %" PRIu32, TB_INT_VAL(result.items[i]));
            }
            putchar('\n');
            tb_list_free(&result);
            break;
        }
        default: abort();
        }
    }
    fprintf(stderr, "hits inside a private table: %" PRIu64 "\n", table_hits);
    memo_colour_print_memo_stats(&ctx, stderr);
    tb_map_free(&backings[0]);
    tb_map_free(&backings[1]);
    memo_colour_free(&ctx);
    check_rollover();
}
