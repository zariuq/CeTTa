#ifndef CESTA_DIAGNOSE_H
#define CESTA_DIAGNOSE_H

#include "native.h"

/* Diagnostics in authored terms. A compiled unit names its authored source in
   #line directives; its source map relates generated positions to authored
   offsets. Routing rewrites the compiler's positions in that unit to authored
   lines and columns and shows the authored line under each diagnostic. */
typedef struct {
    const char *identity;            /* authored path, as named in #line */
    const char *generated;           /* path of the C the compiler read */
    CeText source;                   /* authored text */
    const CeNativeOutput *map;
} CeRouteUnit;

typedef struct { bool color; } CeRouteStyle;

/* Whether diagnostics written to `stream` should be coloured, given the
   compiler arguments (an explicit -fdiagnostics-color= wins). */
bool ce_route_color(int stream, size_t n, char *const *args);

/* Structured diagnostic emitted when JSON diagnostics are requested. */
typedef struct CeDiagnostic {
    bool present;
    const char *kind;
    const char *severity;
    char file[512];
    size_t line, column;
    char function[128];
    char symbol[128];
    const char *permission;
    const char *held_permission;
    bool has_loan;
    size_t loan;
    bool has_range;
    size_t range_root;
    unsigned long long range_first, range_count;
    bool has_conflict;
    size_t conflict_loan;
    const char *conflict_permission;
    char conflict_file[512];
    size_t conflict_line;
    size_t conflict_range_root;
    unsigned long long conflict_range_first, conflict_range_count;
    bool has_region;
    size_t region;
    char message[640];
} CeDiagnostic;

void ce_json_string(FILE *out, CeText text);
void ce_json_cstr(FILE *out, const char *text);
void ce_diagnostic_write_json(FILE *out, const CeDiagnostic *d);

/* Lines naming one of the units are rewritten; others pass unchanged. */
void ce_route_diagnostics(CeText text, const CeRouteUnit *units, size_t nunits,
                          const CeRouteStyle *style, FILE *out);

/* Structured JSON-lines counterpart to ce_route_diagnostics. */
void ce_route_diagnostics_json(CeText text, const CeRouteUnit *units, size_t nunits,
                               FILE *out);

/* Cesta's own error at a source offset: path:line:column: error: message,
   then the authored line with a caret. */
void ce_report_error(FILE *out, const char *path, CeText source, size_t offset,
                     const char *message, const CeRouteStyle *style);

/* Structured JSON-line counterpart to ce_report_error. */
void ce_report_error_json(FILE *out, const char *path, CeText source, size_t offset,
                          const char *kind, const char *message,
                          const CeDiagnostic *detail);

#endif
