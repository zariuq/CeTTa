#ifndef CETTA_MODULE_PACKAGE_V1_H
#define CETTA_MODULE_PACKAGE_V1_H
#include "module_value_v1.h"
/* File dependencies instantiate the module snapshot with SHA-256 commitments
 * to exact captured file bytes. Export references remain explicit data. */
Atom *cetta_module_package_close_v1(Arena *, Atom *);
/* The explicit linking environment consists of a single immutable enumeration
 * and its revision identity. This operation never consults the filesystem. */
Atom *module_package_close_in_v1(Arena *, Atom *root, Atom *environment, Atom *revision);
Atom *cetta_module_package_export_v1(Arena *, Atom *, Atom *);
#endif
