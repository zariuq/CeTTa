/* --lang dedukti. */
#ifndef CETTA_DK_CLI_H
#define CETTA_DK_CLI_H

/* [--folder DIR]... [--explicit-import BOOL] [--arity functional|strict] [--left-linear BOOL]
 * [--type-lhs BOOL] [--guards conditional|checked] [--roots all|first] [--eta BOOL]
 * [--steps N] [--quiet] FILE.dk...
 * The status is that of the worst file: 0 accepted, 1 refused, 2 nothing is known,
 * 3 no verdict, 64 wrong use. */
int cetta_dk_run_files(int argc, char **argv);

#endif
