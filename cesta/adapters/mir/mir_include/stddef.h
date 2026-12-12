#ifndef _CESTA_MIR_STDDEF_H
#define _CESTA_MIR_STDDEF_H
typedef __PTRDIFF_TYPE__ ptrdiff_t;
typedef __SIZE_TYPE__ size_t;
typedef __WCHAR_TYPE__ wchar_t;
typedef struct { long long __max_align_ll; long double __max_align_ld; } max_align_t;
#define NULL ((void *)0)
#define offsetof(type, member) ((size_t)&(((type *)0)->member))
#endif
