/* Generated from unicode_codepoint_classes16_v1.metta.
 * Unicode-derived data are covered by ../LICENSE.txt (Unicode-3.0). */
#ifndef CETTA_UNICODE_UCD16_DATA_V1_H
#define CETTA_UNICODE_UCD16_DATA_V1_H
#include "../../../native/unicode_class_v1.h"
/* the tables' names are offsets into one blob (each distinct name once): a name costs no load-time
 * relocation, as a pointer in a position-independent binary does */
typedef struct { uint16_t name, canonical; } UnicodeV1PropertyAlias;
typedef struct { uint16_t property, name, canonical; } UnicodeV1ValueAlias;
typedef struct { uint16_t property, value; uint32_t begin; uint32_t len; } UnicodeV1PropertyRow;
typedef struct { uint32_t scalar; uint32_t begin; uint32_t len; } UnicodeV1FoldRow;
typedef struct { uint16_t name; UnicodeV1Ranges ranges; } UnicodeV1LexicalRow;
typedef struct { uint16_t name; UnicodeV1DigitClass digits; } UnicodeV1DigitRow;
typedef struct { char p0[3987]; char p1[3999]; char p2[3992]; char p3[3985]; char p4[3997]; char p5[4000]; char p6[226]; } UnicodeV1Names;
extern const UnicodeV1Names unicode_v1_ucd_names;
#define UNICODE_V1_NAME(off) ((const char *)&unicode_v1_ucd_names + (off))
extern const CettaLpNativeUnicodeRange unicode_v1_ucd_ranges[];
extern const UnicodeV1PropertyRow unicode_v1_ucd_properties[];
extern const size_t unicode_v1_ucd_property_len;
extern const UnicodeV1PropertyAlias unicode_v1_ucd_property_aliases[];
extern const size_t unicode_v1_ucd_property_alias_len;
extern const UnicodeV1ValueAlias unicode_v1_ucd_value_aliases[];
extern const size_t unicode_v1_ucd_value_alias_len;
extern const uint32_t unicode_v1_ucd_decimal_zeroes[];
extern const size_t unicode_v1_ucd_decimal_len;
extern const UnicodeV1FoldRow unicode_v1_ucd_fold_index[];
extern const size_t unicode_v1_ucd_fold_index_len;
extern const uint32_t unicode_v1_ucd_fold_members[];
extern const UnicodeV1Ranges unicode_v1_ucd_domains[5];
extern const char unicode_v1_ucd_version[];
extern const UnicodeV1LexicalRow unicode_v1_ucd_lexical_classes[];
extern const size_t unicode_v1_ucd_lexical_class_len;
extern const UnicodeV1DigitRow unicode_v1_ucd_digit_classes[];
extern const size_t unicode_v1_ucd_digit_class_len;
#endif
