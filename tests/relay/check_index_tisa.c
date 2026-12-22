/* Test-only runner for the trusted index example emitted by Relay.
 * Compare the existing t-ISA development evaluator with the x86 backend. */
#include "tisa_load.h"
#include "tisa_ref.h"
#include "tisa_x86.h"

#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
    if (argc < 3) return 2;
    TisaProgram p = {0};
    TisaTextError parse = {0};
    if (!tisa_parse(argv[1], strlen(argv[1]), TISA_TEXT_SEXPR, &p, &parse)) {
        tisa_print_text_error(stderr, NULL, &parse);
        return 2;
    }
    TcIsaX86 code = {0};
    char why[256] = {0};
    int result = 1;
    if (!tisa_admit(&p.prog, NULL, why, sizeof why) ||
        !tisa_x86_emit(&p.prog, &code, why, sizeof why) ||
        !tisa_x86_load(&code, why, sizeof why)) {
        fprintf(stderr, "%s\n", why);
        goto done;
    }
    for (int j = 2; j < argc; ++j) {
        char *end;
        errno = 0;
        intmax_t raw = strtoimax(argv[j], &end, 10);
        if (errno || !argv[j][0] || *end || raw < INT64_MIN || raw > INT64_MAX) goto done;
        int64_t i = (int64_t)raw;
        TcIsaRuntimeFrame ref = {0}, native = {0};
        uint64_t x[TISA_NUM_VREGS] = {(uintptr_t)&ref, (uint64_t)i};
        uint64_t y[TISA_NUM_VREGS] = {(uintptr_t)&native, (uint64_t)i};
        if (tisa_run(&p.prog, &ref, x) != TISA_OUTCOME_FIRED ||
            tisa_x86_run(&p.prog, &code, &native, y) != TISA_OUTCOME_FIRED ||
            ref.ret_val != native.ret_val) {
            fprintf(stderr, "disagreement at %" PRId64 "\n", i);
            goto done;
        }
        printf("%" PRIu64 "\n", ref.ret_val);
    }
    result = 0;
done:
    tisa_x86_free(&code);
    tisa_program_free(&p);
    return result;
}
