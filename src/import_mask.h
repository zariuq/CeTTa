#ifndef CETTA_IMPORT_MASK_H
#define CETTA_IMPORT_MASK_H

#include <stdint.h>

/* Authored and native modules share a single catalog. Allocation is
 * checked across both sets by cetta_native_module_catalog_valid. */
typedef uint64_t CettaLibraryMask;

#endif
