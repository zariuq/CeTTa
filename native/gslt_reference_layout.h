#ifndef CETTA_GSLT_REFERENCE_LAYOUT_H
#define CETTA_GSLT_REFERENCE_LAYOUT_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* The layout and its reference rules are emitted from one authored program.
 * Ordinals address this image's arrays. Names identify source declarations. */
typedef struct {
    const char *code, *name;
} CettaGsltReferenceName;

typedef struct {
    const char *code, *name;
    const CettaGsltReferenceName *ports;
    size_t arity;
} CettaGsltReferenceConstructor;

typedef struct {
    const char *rule, *name;
} CettaGsltReferenceRewrite;

typedef struct {
    const char *stage;
    size_t constructor, port;
} CettaGsltReferenceVisit;

typedef struct {
    const char *rule, *name, *domain;
    bool right;
    size_t constructor, application;
} CettaGsltReferenceView;

typedef struct {
    const char *rule, *sort;
    size_t constructor;
} CettaGsltReferenceWaiting;

typedef enum {
    CETTA_GSLT_UNFOLD_ORDER_UNKNOWN,
    CETTA_GSLT_UNFOLD_LATER_FIRST,
    CETTA_GSLT_UNFOLD_EARLIER_FIRST,
} CettaGsltUnfoldOrder;

typedef struct {
    const CettaGsltReferenceName *sorts;
    size_t sort_count;
    const CettaGsltReferenceConstructor *constructors;
    size_t constructor_count;
    const CettaGsltReferenceRewrite *rewrites;
    size_t rewrite_count;
    const CettaGsltReferenceVisit *visits;
    size_t visit_count;
    const CettaGsltReferenceView *views;
    size_t view_count;
    const CettaGsltReferenceWaiting *waiting;
    size_t waiting_count;
    CettaGsltUnfoldOrder unfold_order;
    const char *(*rule_label)(size_t);
} CettaGsltReferenceLayout;

static inline bool cetta_gslt_ordinal(const char *text, size_t length, size_t *ordinal) {
    if (!length || (length > 1 && text[0] == '0')) return false;
    size_t number = 0;
    for (size_t i = 0; i < length; ++i) {
        unsigned digit = (unsigned char)text[i] - (unsigned)'0';
        if (digit > 9 || number > (SIZE_MAX - digit) / 10) return false;
        number = number * 10 + digit;
    }
    *ordinal = number;
    return true;
}

static inline bool cetta_gslt_port_ordinal(const char *text, size_t length, size_t *constructor, size_t *port) {
    static const char prefix[] = "PcPort";
    const size_t start = sizeof prefix - 1;
    if (length <= start || memcmp(text, prefix, start)) return false;
    const char *separator = memchr(text + start, '_', length - start);
    return separator && cetta_gslt_ordinal(text + start, (size_t)(separator - text) - start, constructor) &&
        cetta_gslt_ordinal(separator + 1, length - (size_t)(separator + 1 - text), port);
}

#endif
