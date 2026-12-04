#ifndef CETTA_PROOF_WORKER_H
#define CETTA_PROOF_WORKER_H

#include <stdbool.h>
#include <stdio.h>
#include <sys/types.h>

/* One owner serializes requests on a private proof kernel. The line buffer
   belongs to the channel and is valid until the next request or close. */
typedef struct {
    pid_t pid;
    FILE *input;
    char *line;
    size_t capacity;
} ProofWorker;

bool proof_worker_open(ProofWorker *worker, const char *program, char *const argv[]);
bool proof_worker_exchange(ProofWorker *worker, const char *text, size_t length);
void proof_worker_close(ProofWorker *worker, bool terminate);

#endif
