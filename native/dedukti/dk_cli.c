#include "native/dedukti/dk_cli.h"
#include "native/dedukti/dk_kernel.h"
#include "deep_call.h"

#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { USAGE = 64 };

static int usage(void) {
    fputs("usage: --lang dedukti [--folder DIR]... [--explicit-import BOOL] [--arity functional|strict]\n"
          "                      [--left-linear BOOL] [--type-lhs BOOL] [--guards conditional|checked]\n"
          "                      [--roots all|first] [--eta BOOL] [--steps N] [--quiet] FILE.dk...\n", stderr);
    return USAGE;
}

typedef struct {
    DkOptions options;
    char **files;
    int count, status;
    uint64_t limit;
} Run;

/* One of two words, the second one switches it on. */
static bool choice(const char *word, const char *off, const char *on, bool *option) {
    *option = !strcmp(word, on);
    return *option || !strcmp(word, off);
}

static int verdict(const DkKernel *k, const char *file, uint64_t entries) {
    static const char *const words[] = {"accepted", "refused", "undecided", "limit", "missing", "unread"};
    static const int statuses[] = {0, 1, 2, 2, 2, 3};
    if (k->status == DK_ACCEPTED) printf("(dk:accepted \"%s\" %" PRIu64 ")\n", file, entries);
    else fprintf(stderr, "(dk:%s \"%s\" \"%s\")\n", words[k->status], file, k->why);
    return statuses[k->status];
}

static void check(CettaDeepCall *call) {
    Run *run = call->context;
    size_t stack = cetta_deep_call_stack();
    for (int i = 0; i < run->count; ++i) {
        DkKernel k;
        uint64_t entries = 0;
        if (dk_open(&k, run->limit)) {
            k.anchor = (uintptr_t)__builtin_frame_address(0);
            k.depth = stack ? stack - stack / 8 : 0;
            k.profile = run->options.profile;
            (void)dk_check_file(&k, &run->options, run->files[i], &entries);
        }
        int status = verdict(&k, run->files[i], entries);
        if (status > run->status) run->status = status;
        dk_close(&k);
    }
}

int cetta_dk_run_files(int argc, char **argv) {
    const char **folders = calloc((size_t)argc + 1, sizeof *folders);
    char **files = calloc((size_t)argc + 1, sizeof *files);
    Run run = {.files = files, .limit = UINT64_MAX};
    run.options.folders = folders;
    bool good = folders && files;
    DkProfile *profile = &run.options.profile;
    const struct { const char *name, *off, *on; bool *option; } choices[] = {
        {"--explicit-import", "false", "true", &run.options.explicit_import},
        {"--arity", "functional", "strict", &run.options.strict_arity},
        {"--left-linear", "false", "true", &run.options.left_linear},
        {"--type-lhs", "false", "true", &profile->typed_left},
        {"--guards", "conditional", "checked", &profile->checked_guards},
        {"--roots", "all", "first", &profile->first_root},
        {"--eta", "false", "true", &profile->eta}};
    for (int i = 0; good && i < argc; ++i) {
        size_t c = 0;
        while (c < sizeof choices / sizeof *choices && strcmp(argv[i], choices[c].name)) ++c;
        if (c < sizeof choices / sizeof *choices) {
            good = i + 1 < argc && choice(argv[i+1], choices[c].off, choices[c].on, choices[c].option);
            ++i;
        } else if (!strcmp(argv[i], "--quiet") || !strcmp(argv[i], "--no-results")) run.options.quiet = true;
        else if (!strcmp(argv[i], "--folder") && i + 1 < argc) folders[run.options.folder_count++] = argv[++i];
        else if (!strcmp(argv[i], "--steps") && i + 1 < argc) {
            char *end;
            errno = 0;
            run.limit = strtoull(argv[++i], &end, 10);
            good = argv[i][0] >= '0' && argv[i][0] <= '9' && !*end && !errno;
        } else if (argv[i][0] == '-') good = false;
        else files[run.count++] = argv[i];
    }
    int status = USAGE;
    if (good && run.count) {
        CettaDeepCall call = {.run = check, .context = &run};
        if (cetta_deep_call(&call, NULL)) status = run.status;
        else { fputs("error: no thread for the check\n", stderr); status = 3; }
    } else (void)usage();
    free(folders);
    free(files);
    return status;
}
