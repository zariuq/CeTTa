#define cesta_key broken_macro_that_must_not_leak
#include "dialects.h"
#include "dialects.h"
#include <string.h>

_Static_assert(BOOL_REPR_HE == 0 && BOOL_REPR_PETTA == 1 && BOOL_REPR_COUNT == 2, "upper field enum");
_Static_assert(eq_dialect_he == 0 && eq_dialect_petta == 1 && eq_dialect_prime == 2 && eq_dialect_strict == 3, "exact field enum");
_Static_assert(TEST_MODE_FAST == 0 && TEST_MODE_SAFE == 1, "mode field enum");

int main(void) {
    int broken_macro_that_must_not_leak = 42;
    if (cesta_key != 42) return 1;

    if (lang_bool_repr(LANG_HE) != BOOL_REPR_HE) return 2;
    if (lang_bool_repr(LANG_PETTA) != BOOL_REPR_PETTA) return 3;
    if (lang_bool_repr((TestLangId)999) != BOOL_REPR_HE) return 4;

    if (lang_eq_dialect(LANG_PRIME) != eq_dialect_prime) return 5;
    if (lang_eq_dialect(LANG_RHOCALC) != eq_dialect_strict) return 6;
    if (lang_eq_dialect((TestLangId)-1) != eq_dialect_he) return 7;

    if (!lang_is_relational(LANG_HE)) return 8;
    if (lang_is_relational(LANG_PETTA)) return 9;
    if (lang_is_relational((TestLangId)77)) return 10;

    if (lang_max_depth(LANG_HE) != UINT64_MAX) return 11;
    if (lang_max_depth(LANG_PETTA) != UINT64_C(64)) return 12;
    if (lang_max_depth((TestLangId)77) != UINT64_C(0)) return 13;

    if (strcmp(lang_note(LANG_HE), "HE?\?=mode") != 0) return 14;
    if (lang_note(LANG_PETTA)[5] != 1 || strcmp(lang_note(LANG_PETTA) + 6, "mode") != 0) return 15;
    if (strcmp(lang_note((TestLangId)77), "unknown") != 0) return 16;

    if (lang_syntax(LANG_HE) != SYN_METTA) return 17;
    if (lang_syntax(LANG_RHOCALC) != SYN_MRHO) return 18;
    if (lang_syntax((TestLangId)77) != SYN_METTA) return 19;

    if (!lang_id_relational(UINT64_C(0))) return 20;
    if (lang_id_relational(UINT64_C(1))) return 21;
    if (lang_id_relational(UINT64_C(999))) return 22;

    if (strcmp(mode_label(TEST_MODE_FAST), "fast-path") != 0) return 23;
    if (strcmp(mode_label(TEST_MODE_SAFE), "safe-path") != 0) return 24;
    if (strcmp(mode_label((TestMode)9), "none") != 0) return 25;
    if (!mode_enabled(TEST_MODE_FAST) || mode_enabled(TEST_MODE_SAFE)) return 26;

    if (!before_lang_enabled(LANG_HE)) return 27;
    if (before_lang_enabled(LANG_PETTA)) return 28;
    if (before_lang_enabled(LANG_PRIME)) return 29;

    if (!empty_filtered_enabled(LANG_HE)) return 30;
    return 0;
}
