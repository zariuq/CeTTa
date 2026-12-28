#ifndef CETTA_OSLF_EVIDENCE_IO_H
#define CETTA_OSLF_EVIDENCE_IO_H

/* Replay compares the descriptive part of an image with the actual input.
 * The untrusted choices are arrays of natural numbers. The witness language
 * has no names to resolve, declarations to install or expressions to run. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

/* Buffered destinations can first report a short write on flush. */
static inline int evidence_status(FILE *out, int status) {
    if (ferror(out) || (!status && fflush(out))) return 1;
    return status;
}

typedef struct { const char *at, *end; } OslfEvidence;

static inline void evidence_space(OslfEvidence *source) {
    while (source->at < source->end && *source->at && strchr(" \n\t\r", *source->at))
        ++source->at;
}

static inline bool evidence_char(OslfEvidence *source, char ch) {
    evidence_space(source);
    if (source->at == source->end || *source->at != ch) return false;
    ++source->at;
    return true;
}

static inline bool evidence_end(OslfEvidence *source) {
    evidence_space(source);
    return source->at == source->end;
}

/* The metadata has one field order and spelling. Indentation is immaterial. */
static inline bool evidence_prefix(OslfEvidence *source, const char *text, size_t length) {
    for (size_t i = 0; i < length;) {
        if (strchr(" \n\t\r", text[i])) { ++i; continue; }
        evidence_space(source);
        size_t start = i++;
        if (text[start] == '"') {
            while (i < length && text[i] != '"') {
                if (text[i] == '\\') ++i;
                ++i;
            }
            if (i >= length) return false;
            ++i;
        } else if (!strchr("{[:,]}", text[start])) {
            while (i < length && !strchr("{[:,]} \n\t\r", text[i])) ++i;
        }
        if ((size_t)(source->end - source->at) < i - start ||
            memcmp(source->at, text + start, i - start)) return false;
        source->at += i - start;
    }
    return true;
}

static inline bool evidence_nat(OslfEvidence *source, size_t *value) {
    evidence_space(source);
    const char *begin = source->at;
    size_t result = 0;
    while (source->at < source->end && *source->at >= '0' && *source->at <= '9') {
        unsigned digit = (unsigned)(*source->at++ - '0');
        if (result > (SIZE_MAX - digit) / 10) return false;
        result = result * 10 + digit;
    }
    if (source->at == begin || (source->at > begin + 1 && *begin == '0')) return false;
    *value = result;
    return true;
}
#endif
