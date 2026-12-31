#include "helper.h"

int direct_eq(TestLangId lang) {
    if (lang == LANG_PETTA) return 1;
    if (lang != LANG_HE) return 2;
    if (lang < LANG_PRIME) return 3;
    return 0;
}

int macro_hidden(TestLangId lang) {
    if (IS_PETTA(lang)) return 1;
    if (IS_HE_NEG(lang)) return 2;
    return 0;
}

int cast_and_alias(LangAlias a, TestLangId b, int raw) {
    if (a == 2) return 1;
    if ((int)b == 1) return 2;
    if (a == b) return 3;
    if (raw == LANG_PETTA) return 4;
    return 0;
}

int truthiness(TestLangId lang) {
    if (lang) return 1;
    return lang ? 2 : 3;
}

int switches(TestLangId lang, int opcode) {
    int acc = 0;
    switch (lang) {
    case LANG_HE:
        switch (opcode) {
        case 0: acc += 1; break;
        case 1: acc += 2; break;
        default: break;
        }
        break;
    case 2:
        acc += 3;
        break;
    default:
        break;
    }
    switch (lang) {
    default:
        acc += 4;
        break;
    }
    switch (opcode) {
    case LANG_PRIME:
        acc += 5;
        break;
    default:
        break;
    }
    return acc;
}
