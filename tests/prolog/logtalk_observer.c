/* Internal observations for external ISO tests. The ISO language has
 * neither a choice-point query nor predicate_property/2. Keep these
 * checks out of the application namespace and the public API. */
#include "native/prolog/activation.h"

static bool declaration(Pl *p, Goal *g, bool *found) {
    Term *call = deref(g->term);
    *found = has(call, "predicate_property", 2);
    if (!*found)
        return false;
    Term *head = arg(call, 0), *property = arg(call, 1);
    if (!pl_callable(head))
        return false;
    const Pred *pred = pl_pred(p, pl_name(head), pl_arity(head), false);
    return pred && ((has(property, "dynamic", 0) && pred->dynamic) ||
                    (has(property, "multifile", 0) && pred->multifile));
}

static int observe(Pl *p, bool properties, const char *path, const char *query) {
    if (cetta_prolog_load(p, path, NULL))
        return 2;
    if (properties)
        p->extension = declaration;
    if (cetta_prolog_query(p, query)) {
        pl_diagnostic(p, NULL);
        return 2;
    }
    PlStatus status = cetta_prolog_next(p, -1);
    if (status == PL_EXCEPTION) {
        pl_diagnostic(p, NULL);
        return 2;
    }
    if (status == PL_HALT && (properties || p->exit_code))
        return p->exit_code;
    if (!properties && status == PL_ANSWER) {
        if (!p->run.depth)
            return 0;
        fprintf(stderr, "first answer left %zu pending choices\n", p->run.depth);
        return 4;
    }
    fputs("missing answer or test outcome\n", stderr);
    return 4;
}

int main(int argc, char **argv) {
    if (argc != 5 || (strcmp(argv[1], "iso") && strcmp(argv[1], "iso-strict")) ||
        (strcmp(argv[2], "declaration") && strcmp(argv[2], "deterministic")))
        return 2;
    CettaProfileId profile = !strcmp(argv[1], "iso") ? CETTA_PROFILE_PROLOG_ISO
                                                      : CETTA_PROFILE_PROLOG_ISO_STRICT;
    Pl *p = cetta_prolog_new(stdin, stdout, stderr, profile);
    if (!p)
        return 2;
    int result = observe(p, !strcmp(argv[2], "declaration"), argv[3], argv[4]);
    cetta_prolog_free(p);
    return result;
}
