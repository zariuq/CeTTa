/* Inspect or export a typed program. Only the development build runs cases. */
#define _POSIX_C_SOURCE 200809L
#include "tisa_load.h"
#include "tisa_x86.h"
#if TISA_DEV_REFERENCE
#include "tisa_cases.h"
#endif

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static bool valid_name(const char *s) {
    const char *letters = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_";
    if (!*s || !strchr(letters, *s)) return false;
    for (++s; *s; ++s)
        if (!strchr(letters, *s) && (*s < '0' || *s > '9')) return false;
    return true;
}

static bool same_file(const char *a, const char *b) {
    struct stat x, y;
    return !strcmp(a, b) ||
        (!stat(a, &x) && !stat(b, &y) && x.st_dev == y.st_dev && x.st_ino == y.st_ino);
}

/* Publish only after every path and byte was recorded. */
static bool write_image(const char *path, const char *name, const TcIsaProgram *p,
                        const TcIsaX86 *image) {
    size_t n = strlen(path) + sizeof ".XXXXXX";
    char *tmp = malloc(n);
    if (!tmp) return false;
    snprintf(tmp, n, "%s.XXXXXX", path);
    int fd = mkstemp(tmp);
    if (fd < 0) {
        free(tmp);
        return false;
    }
    FILE *f = fdopen(fd, "w");
    bool ok = f && tisa_print_image_record(f, name, p, image) && !ferror(f);
    if (f) ok = fclose(f) == 0 && ok;
    else close(fd);
    if (ok) ok = rename(tmp, path) == 0;
    if (!ok) unlink(tmp);
    free(tmp);
    return ok;
}

int main(int argc, char **argv) {
#if TISA_DEV_REFERENCE
    bool quiet = argc > 1 && !strcmp(argv[1], "--quiet");
    if (quiet) { ++argv; --argc; }
#endif
    bool check = argc > 1 && !strcmp(argv[1], "--check");
    bool exporting = argc > 1 && !strcmp(argv[1], "--image");
    int program = exporting ? 4 : check ? 2 : 1;
    const char *cases = TISA_DEV_REFERENCE && !check && argc == program + 2
        ? argv[program + 1] : NULL;
    if ((!cases && argc != program + 1) || (!check && !exporting && !cases)) {
        fputs("usage: tisa --check PROGRAM | tisa --image FILE NAME PROGRAM\n", stderr);
#if TISA_DEV_REFERENCE
        fputs("       tisarun [--quiet] [--image FILE NAME] PROGRAM CASES\n", stderr);
#endif
        return 2;
    }
    const char *path = argv[program];
    if (exporting && (!valid_name(argv[3]) || same_file(argv[2], path) ||
                      (cases && same_file(argv[2], cases)))) {
        fputs("tisa: expected an identifier and a separate output file\n", stderr);
        return 2;
    }
    TisaProgram source;
    TcIsaTextStyle style;
    TisaTextError error;
    if (!tisa_load_file(path, &source, &style, &error)) {
        tisa_print_text_error(stderr, path, &error);
        return TISA_DEV_REFERENCE ? 2 : 1;
    }
    char why[256] = {0};
    bool ok;
    int status = 0;
    if (check) {
        TcIsaAdmission admission;
        ok = tisa_admit(&source.prog, &admission, why, sizeof why);
        if (ok) printf("%zu statements, %u regions, %u funding points\n",
                       source.nstmts, source.prog.nregions, admission.fund_points);
    } else {
        TcIsaX86 image = {0};
        ok = tisa_x86_emit(&source.prog, &image, why, sizeof why);
#if TISA_DEV_REFERENCE
        if (ok && cases) {
            ok = tisa_x86_load(&image, why, sizeof why);
            if (ok) status = tisa_compare_cases(cases, &source.prog, &image, quiet);
        }
#endif
        if (ok && status == 0 && exporting && !write_image(argv[2], argv[3], &source.prog, &image)) {
            snprintf(why, sizeof why, "could not record image in %s", argv[2]);
            ok = false;
        }
        tisa_x86_free(&image);
    }
    tisa_program_free(&source);
    if (!ok) fprintf(stderr, "tisa: %s\n", why);
    return ok ? status : (TISA_DEV_REFERENCE ? 2 : 1);
}
