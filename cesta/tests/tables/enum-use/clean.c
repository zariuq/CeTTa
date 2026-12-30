#include "helper.h"

static TestLangId pass_value(TestLangId x) {
    return x;
}

/* Comments mentioning LANG_PETTA == x or switch (lang) are ignored. */
int clean_caller(TestLangId lang, enum OtherEnum other) {
    const char *s = "LANG_PETTA == LANG_HE";
    (void)s;
#if 0
    if (lang == LANG_PETTA) return 99;
#endif
    int LANG_PETTA = 1;
    if (LANG_PETTA == 1) {
        (void)LANG_PETTA;
    }
    if (other == OTHER_ZERO) return 1;
    if (lang_bool_repr(lang) == BOOL_REPR_PETTA) return 2;
    if (lang_is_relational(lang)) return 3;
    TestLangId def = pass_value(LANG_HE);
    (void)def;
    return 0;
}
