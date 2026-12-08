#include "src/prepared_pure_rulec.h"

#include <string.h>

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    bool renamed = !strcmp(argv[1], "renamed");
    bool truncated = !strcmp(argv[1], "truncated");
    if (!renamed && !truncated && strcmp(argv[1], "original")) return 2;

    uint32_t sum = renamed ? 3u : 2u;
    uint32_t difference = renamed ? 2u : 3u;
    PpnCode code[] = {
        {.kind = PPN_BINARY, .op = PPN_ADD, .a = {.reg = 0}, .b = {.reg = 1}, .dst = sum},
        {.kind = PPN_BINARY, .op = PPN_SUB, .a = {.reg = 0}, .b = {.reg = 1}, .dst = difference},
        {.kind = PPN_BRANCH_BINARY, .op = PPN_LT, .a = {.reg = 0}, .b = {.reg = 1}, .target = 4},
        {.kind = PPN_RETURN, .a = {.reg = sum}},
        {.kind = PPN_RETURN, .a = {.reg = difference}},
        {.kind = PPN_JUMP, .target = 0},
    };
    PpnView view = {
        .code = code,
        .code_len = renamed ? 6u : 5u,
        .root_end = truncated ? 4u : 5u,
        .root_arguments = 2,
        .root_registers = 4,
        .root_argument_types = {PPN_TYPE_INT, PPN_TYPE_INT},
    };
    (void)cetta_prepared_rulec_prepare(&view);
    return 0;
}
