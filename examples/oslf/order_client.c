/* Inspect a program in memory, then ask Transform for its final outcomes
 * under the checked order. All buffers and streams belong to this caller. */
#define _POSIX_C_SOURCE 200809L
#include "evidence.h"
#include <stdlib.h>

int main(void) {
    static const char source[] =
        "(step one) (observe outcomes)\n"
        "(transform serve (take (job $key (x. (@apply $k x)) $arg))"
        "            (make (reply $key (@apply $k $arg))))\n"
        "(job east (payload. (store payload)) plum)\n"
        "(job west (payload. (next. (pair payload next))) pear)\n";
    char *proof = NULL;
    size_t size = 0;
    FILE *image = open_memstream(&proof, &size);
    if (!image) return 1;
    int status = cetta_oslf_transform_image(source, sizeof(source)-1, image, stderr);
    if (fclose(image)) status = 1;
    if (!status)
        status = cetta_oslf_transform_run(source, sizeof(source)-1, proof, size, stdout, stderr);
    free(proof);
    return status;
}
