/* Exercise the same ledger and verdict policy as the document frontend. */
#include "mg_cli.h"

int main(int argc, char **argv) {
    return cetta_mg_run_files(argc - 1, argv + 1, NULL, NULL);
}
