#define _POSIX_C_SOURCE 200809L
#include "jit_params.h"

#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>

static bool head(const CeAtom *a, const char *word) {
    return a && a->kind == CE_ATOM_LIST && a->len &&
        a->items[0]->kind == CE_ATOM_SYMBOL && ce_is(a->items[0]->text,word);
}

static bool valid_c_ident(CeText t) {
    if (!t.len) return false;
    for (size_t i = 0; i < t.len; ++i) {
        unsigned char c = t.data[i];
        bool ok = (c == '_') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                  (i && c >= '0' && c <= '9');
        if (!ok) return false;
    }
    return true;
}

static bool parse_u64_atom(const CeAtom *a, unsigned long long *out) {
    if (!a || a->kind != CE_ATOM_SYMBOL || !a->text.len) return false;
    unsigned long long v = 0;
    for (size_t i = 0; i < a->text.len; ++i) {
        unsigned c = a->text.data[i];
        if (c < '0' || c > '9') return false;
        if (v > (ULLONG_MAX - (c - '0')) / 10ULL) return false;
        v = v * 10ULL + (c - '0');
    }
    *out = v;
    return true;
}

static int parse_type(CeText t) {
    if (ce_is(t,"bool")) return CE_JP_BOOL;
    if (ce_is(t,"int32_t")) return CE_JP_I32;
    if (ce_is(t,"uint32_t")) return CE_JP_U32;
    if (ce_is(t,"int64_t")) return CE_JP_I64;
    if (ce_is(t,"uint64_t")) return CE_JP_U64;
    if (ce_is(t,"size_t")) return CE_JP_SIZE;
    return -1;
}

const char *ce_jit_param_type_name(int type) {
    static const char *const names[] = {"bool","int32_t","uint32_t","int64_t","uint64_t","size_t"};
    return (type >= 0 && type <= CE_JP_SIZE) ? names[type] : "unknown";
}

/* Macro-free C11 type spelling (uses keyword _Bool instead of <stdbool.h> macro bool). */
static const char *c11_type_spelling(int type) {
    static const char *const names[] = {"_Bool","int32_t","uint32_t","int64_t","uint64_t","size_t"};
    return (type >= 0 && type <= CE_JP_SIZE) ? names[type] : "int";
}

bool ce_jit_param_is_signed(int type) {
    return type == CE_JP_I32 || type == CE_JP_I64;
}

static bool parse_scalar_str(const char *s, size_t len, int type, CeJitScalar *out) {
    if (!s || !len) return false;
    char buf[64];
    if (len >= sizeof(buf)) return false;
    memcpy(buf,s,len);
    buf[len] = '\0';
    if (type == CE_JP_BOOL) {
        if (!strcmp(buf,"true") || !strcmp(buf,"1")) { *out = (CeJitScalar){.u=1}; return true; }
        if (!strcmp(buf,"false") || !strcmp(buf,"0")) { *out = (CeJitScalar){.u=0}; return true; }
        return false;
    }
    if (ce_jit_param_is_signed(type)) {
        size_t i = 0;
        if (buf[0] == '-') i = 1;
        if (!buf[i]) return false;
        for (; buf[i]; ++i) if (buf[i] < '0' || buf[i] > '9') return false;
        errno = 0; char *end = NULL;
        long long v = strtoll(buf,&end,10);
        if (errno || !end || *end) return false;
        if (type == CE_JP_I32 && (v < INT32_MIN || v > INT32_MAX)) return false;
        *out = (CeJitScalar){.is_signed=true,.s=(int64_t)v};
        return true;
    }
    if (buf[0] == '-' || buf[0] == '+') return false;
    for (size_t i = 0; buf[i]; ++i) if (buf[i] < '0' || buf[i] > '9') return false;
    errno = 0; char *end = NULL;
    unsigned long long v = strtoull(buf,&end,10);
    if (errno || !end || *end) return false;
    if (type == CE_JP_U32 && v > UINT32_MAX) return false;
    if (type == CE_JP_SIZE && v > SIZE_MAX) return false;
    *out = (CeJitScalar){.is_signed=false,.u=(uint64_t)v};
    return true;
}

static bool in_range(const CeJitParam *p, CeJitScalar v) {
    if (!p->has_range) return true;
    if (ce_jit_param_is_signed(p->base_type)) return v.s >= p->min_v.s && v.s <= p->max_v.s;
    return v.u >= p->min_v.u && v.u <= p->max_v.u;
}

static bool name_has_suffix(CeText name, CeText base, const char *suf) {
    size_t slen = strlen(suf);
    return name.len == base.len + slen &&
        !memcmp(name.data,base.data,base.len) &&
        !memcmp(name.data + base.len,suf,slen);
}

bool ce_jit_params_name_matches(const CeJitParam *params, size_t nparams, CeText ident) {
    for (size_t i = 0; i < nparams; ++i) {
        if (ce_equal(params[i].name,ident)) return true;
        if (params[i].is_array &&
            (name_has_suffix(ident,params[i].name,"_LEN") ||
             name_has_suffix(ident,params[i].name,"_CAP")))
            return true;
    }
    return false;
}

static bool name_conflicts(CeArena *arena, const CeJitParam *params, size_t n, CeText name) {
    if (ce_jit_params_name_matches(params,n,name)) return true;
    for (size_t i = 0; i < n; ++i) {
        if (name_has_suffix(params[i].name,name,"_LEN") ||
            name_has_suffix(params[i].name,name,"_CAP"))
            return true;
    }
    (void)arena;
    return false;
}

bool ce_jit_params_parse_block(CeArena *arena, const CeAtom *block,
                               CeJitParam **out_params, size_t *out_len,
                               CeError *error) {
    if (!block || block->kind != CE_ATOM_LIST)
        return ce_error(error,0,"expected static-params block");
    size_t count = block->len > 1 ? block->len - 1 : 0;
    CeJitParam *params = ce_alloc(arena,(count + 1) * sizeof(*params));
    size_t n = 0;
    for (size_t i = 1; i < block->len; ++i) {
        const CeAtom *item = block->items[i];
        if (!head(item,"param") || item->len < 3 || item->items[1]->kind != CE_ATOM_SYMBOL)
            return ce_error(error,item->offset,"static-params entry must be (param NAME TYPE [(range MIN MAX)] [(default VAL)])");
        CeJitParam p = {0};
        p.name = item->items[1]->text;
        if (!valid_c_ident(p.name))
            return ce_error(error,item->items[1]->offset,"static-param name '%.*s' must be a C declaration identifier",
                            (int)p.name.len,p.name.data);
        if (p.name.len >= strlen(CE_JIT_SLOT_PREFIX) &&
            !memcmp(p.name.data,CE_JIT_SLOT_PREFIX,strlen(CE_JIT_SLOT_PREFIX)))
            return ce_error(error,item->items[1]->offset,"static-param name '%.*s' uses reserved Cesta slot prefix",
                            (int)p.name.len,p.name.data);
        if (name_conflicts(arena,params,n,p.name))
            return ce_error(error,item->items[1]->offset,"duplicate or colliding static-param name '%.*s'",
                            (int)p.name.len,p.name.data);

        const CeAtom *ty = item->items[2];
        if (ty->kind == CE_ATOM_SYMBOL) {
            p.base_type = parse_type(ty->text);
            if (p.base_type < 0)
                return ce_error(error,ty->offset,"unsupported static-param type '%.*s'",
                                (int)ty->text.len,ty->text.data);
        } else if (head(ty,"array") && ty->len == 3 && ty->items[1]->kind == CE_ATOM_SYMBOL) {
            p.is_array = true;
            p.base_type = parse_type(ty->items[1]->text);
            unsigned long long cap = 0;
            if (p.base_type < 0 || !parse_u64_atom(ty->items[2],&cap) || cap == 0 || cap > 64)
                return ce_error(error,ty->offset,"static-param array type must be (array SCALAR_TYPE 1..64)");
            p.capacity = (size_t)cap;
            p.elems = ce_alloc(arena,p.capacity * sizeof(*p.elems));
            p.def_elems = ce_alloc(arena,p.capacity * sizeof(*p.def_elems));
            size_t plen = p.name.len;
            unsigned char *b1 = ce_alloc(arena,plen + 5), *b2 = ce_alloc(arena,plen + 5);
            memcpy(b1,p.name.data,plen); memcpy(b1 + plen,"_LEN",5);
            memcpy(b2,p.name.data,plen); memcpy(b2 + plen,"_CAP",5);
            if (name_conflicts(arena,params,n,(CeText){b1,plen + 4}) ||
                name_conflicts(arena,params,n,(CeText){b2,plen + 4}))
                return ce_error(error,item->items[1]->offset,"array static-param helper _LEN/_CAP collides with another param");
        } else {
            return ce_error(error,ty->offset,"invalid static-param type");
        }

        bool seen_range = false, seen_default = false;
        const CeAtom *def_atom = NULL;
        for (size_t j = 3; j < item->len; ++j) {
            const CeAtom *opt = item->items[j];
            if (head(opt,"range")) {
                if (seen_range || p.is_array || p.base_type == CE_JP_BOOL || opt->len != 3 ||
                    opt->items[1]->kind != CE_ATOM_SYMBOL || opt->items[2]->kind != CE_ATOM_SYMBOL)
                    return ce_error(error,opt->offset,"(range MIN MAX) applies once to numeric scalar static-params");
                if (!parse_scalar_str((const char *)opt->items[1]->text.data,opt->items[1]->text.len,p.base_type,&p.min_v) ||
                    !parse_scalar_str((const char *)opt->items[2]->text.data,opt->items[2]->text.len,p.base_type,&p.max_v))
                    return ce_error(error,opt->offset,"invalid static-param range bound");
                bool ordered = ce_jit_param_is_signed(p.base_type) ? (p.min_v.s <= p.max_v.s) : (p.min_v.u <= p.max_v.u);
                if (!ordered) return ce_error(error,opt->offset,"static-param range requires MIN <= MAX");
                p.has_range = seen_range = true;
            } else if (head(opt,"default")) {
                if (seen_default || opt->len != 2)
                    return ce_error(error,opt->offset,"(default VAL) takes one value");
                seen_default = true;
                def_atom = opt->items[1];
            } else {
                return ce_error(error,opt->offset,"unknown static-param option");
            }
        }
        if (def_atom) {
            if (!p.is_array) {
                if (def_atom->kind != CE_ATOM_SYMBOL ||
                    !parse_scalar_str((const char *)def_atom->text.data,def_atom->text.len,p.base_type,&p.def_scalar) ||
                    !in_range(&p,p.def_scalar))
                    return ce_error(error,def_atom->offset,"static-param default value is invalid or out of range");
                p.scalar = p.def_scalar;
            } else {
                if (def_atom->kind != CE_ATOM_LIST || def_atom->len > p.capacity)
                    return ce_error(error,def_atom->offset,"array static-param default must be a list of at most %zu elements",p.capacity);
                p.def_nelems = def_atom->len;
                for (size_t k = 0; k < def_atom->len; ++k) {
                    if (def_atom->items[k]->kind != CE_ATOM_SYMBOL ||
                        !parse_scalar_str((const char *)def_atom->items[k]->text.data,
                                          def_atom->items[k]->text.len,p.base_type,&p.def_elems[k]))
                        return ce_error(error,def_atom->items[k]->offset,"invalid array static-param default element");
                    p.elems[k] = p.def_elems[k];
                }
                p.nelems = p.def_nelems;
            }
            p.has_default = true;
            p.has_value = true;
        }
        params[n++] = p;
    }
    *out_params = params;
    *out_len = n;
    return true;
}

bool ce_jit_params_apply_kv(CeJitParam *params, size_t nparams,
                            const CeJitParamKV *kvs, size_t nkvs,
                            CeError *error) {
    for (size_t i = 0; i < nkvs; ++i) {
        if (!kvs[i].name || !kvs[i].value)
            return ce_error(error,0,"static-param entry has NULL name or value");
        CeJitParam *p = NULL;
        for (size_t j = 0; j < nparams; ++j)
            if (ce_is(params[j].name,kvs[i].name)) { p = &params[j]; break; }
        if (!p)
            return ce_error(error,0,"jit-check --param '%s' is not declared in (static-params ...)",kvs[i].name);
        if (p->from_input)
            return ce_error(error,0,"jit-check duplicate --param '%s'",kvs[i].name);
        p->from_input = true;
        if (!p->is_array) {
            if (!parse_scalar_str(kvs[i].value,strlen(kvs[i].value),p->base_type,&p->scalar))
                return ce_error(error,0,"jit-check --param '%s=%s' is not a valid %s",
                                kvs[i].name,kvs[i].value,ce_jit_param_type_name(p->base_type));
            if (!in_range(p,p->scalar))
                return ce_error(error,0,"jit-check --param '%s=%s' is outside its declared range",
                                kvs[i].name,kvs[i].value);
        } else {
            const char *s = kvs[i].value;
            p->nelems = 0;
            if (*s) {
                for (;;) {
                    const char *comma = strchr(s,',');
                    size_t tok_len = comma ? (size_t)(comma - s) : strlen(s);
                    if (!tok_len)
                        return ce_error(error,0,"jit-check --param '%s' contains an empty array element",kvs[i].name);
                    if (p->nelems >= p->capacity)
                        return ce_error(error,0,"jit-check --param '%s' exceeds array capacity %zu",kvs[i].name,p->capacity);
                    if (!parse_scalar_str(s,tok_len,p->base_type,&p->elems[p->nelems++]))
                        return ce_error(error,0,"jit-check --param '%s' element '%.*s' is not a valid %s",
                                        kvs[i].name,(int)tok_len,s,ce_jit_param_type_name(p->base_type));
                    if (!comma) break;
                    s = comma + 1;
                }
            }
        }
        p->has_value = true;
    }
    for (size_t j = 0; j < nparams; ++j) {
        if (!params[j].has_value)
            return ce_error(error,0,"jit-check missing required --param '%.*s'",
                            (int)params[j].name.len,params[j].name.data);
    }
    return true;
}

static void write_manifest_scalar(FILE *f, int type, CeJitScalar v) {
    if (type == CE_JP_BOOL) fputs(v.u ? "true" : "false",f);
    else if (ce_jit_param_is_signed(type)) fprintf(f,"%" PRId64,v.s);
    else fprintf(f,"%" PRIu64,v.u);
}

void ce_jit_params_write_schema(FILE *f, const CeJitParam *params, size_t nparams) {
    fputs("  (static-params-schema\n",f);
    for (size_t i = 0; i < nparams; ++i) {
        const CeJitParam *p = &params[i];
        fprintf(f,"    (param %.*s ",(int)p->name.len,p->name.data);
        if (!p->is_array) {
            fputs(ce_jit_param_type_name(p->base_type),f);
        } else {
            fprintf(f,"(array %s %zu)",ce_jit_param_type_name(p->base_type),p->capacity);
        }
        if (p->has_range) {
            fputs(" (range ",f);
            write_manifest_scalar(f,p->base_type,p->min_v);
            fputc(' ',f);
            write_manifest_scalar(f,p->base_type,p->max_v);
            fputc(')',f);
        }
        if (p->has_default) {
            fputs(" (default ",f);
            if (!p->is_array) {
                write_manifest_scalar(f,p->base_type,p->def_scalar);
            } else {
                fputc('(',f);
                for (size_t k = 0; k < p->def_nelems; ++k) {
                    if (k) fputc(' ',f);
                    write_manifest_scalar(f,p->base_type,p->def_elems[k]);
                }
                fputc(')',f);
            }
            fputc(')',f);
        }
        fputs(")\n",f);
    }
    fputs("  )\n",f);
}

void ce_jit_params_write_values(FILE *f, const CeJitParam *params, size_t nparams) {
    fputs("  (static-params\n",f);
    for (size_t i = 0; i < nparams; ++i) {
        const CeJitParam *p = &params[i];
        if (!p->is_array) {
            fprintf(f,"    (param %.*s %s ",(int)p->name.len,p->name.data,ce_jit_param_type_name(p->base_type));
            write_manifest_scalar(f,p->base_type,p->scalar);
            fputs(")\n",f);
        } else {
            fprintf(f,"    (param %.*s (array %s %zu) (",
                    (int)p->name.len,p->name.data,ce_jit_param_type_name(p->base_type),p->capacity);
            for (size_t k = 0; k < p->nelems; ++k) {
                if (k) fputc(' ',f);
                write_manifest_scalar(f,p->base_type,p->elems[k]);
            }
            fputs("))\n",f);
        }
    }
    fputs("  )\n",f);
}

/* Macro-free ISO C11 scalar literal (parses cleanly under c2mir no_prepro_p=1
   and passes through ce_pp_run_source verbatim byte-for-byte). */
static void emit_c11_literal(FILE *f, int type, CeJitScalar v) {
    switch (type) {
    case CE_JP_BOOL: fputs(v.u ? "((_Bool)1)" : "((_Bool)0)",f); break;
    case CE_JP_I32:
        if (v.s == INT32_MIN) fputs("((int32_t)(-2147483647 - 1))",f);
        else fprintf(f,"((int32_t)%" PRId64 ")",v.s);
        break;
    case CE_JP_U32: fprintf(f,"((uint32_t)%" PRIu64 "U)",v.u); break;
    case CE_JP_I64:
        if (v.s == INT64_MIN) fputs("((int64_t)(-9223372036854775807LL - 1LL))",f);
        else fprintf(f,"((int64_t)%" PRId64 "LL)",v.s);
        break;
    case CE_JP_U64: fprintf(f,"((uint64_t)%" PRIu64 "ULL)",v.u); break;
    case CE_JP_SIZE: fprintf(f,"((size_t)%" PRIu64 "ULL)",v.u); break;
    default: fputs("0",f); break;
    }
}

static bool fits_in_c_enum(int type, CeJitScalar v) {
    if (type == CE_JP_BOOL) return true;
    if (ce_jit_param_is_signed(type)) return v.s >= (int64_t)INT_MIN && v.s <= (int64_t)INT_MAX;
    return v.u <= (uint64_t)INT_MAX;
}

static void emit_enum_value(FILE *f, int type, CeJitScalar v) {
    if (type == CE_JP_BOOL) fputs(v.u ? "1" : "0",f);
    else if (ce_jit_param_is_signed(type)) {
        if (v.s == (int64_t)INT_MIN) fprintf(f,"(%d - 1)",INT_MIN + 1);
        else fprintf(f,"%" PRId64,v.s);
    } else {
        fprintf(f,"%" PRIu64,v.u);
    }
}

bool ce_jit_params_render_abstract(CeArena *arena, const CeJitParam *params,
                                   size_t nparams, CeText *out, CeError *error) {
    char *buf = NULL; size_t len = 0;
    FILE *f = open_memstream(&buf,&len);
    if (!f) return ce_error(error,0,"cannot allocate abstract static-params prologue");
    fputs(CE_JIT_SLOT_BEGIN "\n",f);
    for (size_t i = 0; i < nparams; ++i) {
        const CeJitParam *p = &params[i];
        if (!p->is_array) {
            CeJitScalar sample = p->has_default ? p->def_scalar :
                                 p->has_range ? p->min_v : (CeJitScalar){0};
            fprintf(f,"static const %s %.*s = ",c11_type_spelling(p->base_type),
                    (int)p->name.len,p->name.data);
            emit_c11_literal(f,p->base_type,sample);
            fputs(";\n",f);
        } else {
            fprintf(f,"static const size_t %.*s_CAP = ((size_t)%zuULL);\n",
                    (int)p->name.len,p->name.data,p->capacity);
            fprintf(f,"static const size_t %.*s_LEN = ((size_t)0ULL);\n",
                    (int)p->name.len,p->name.data);
            fprintf(f,"static const %s %.*s[%zu] = { 0 };\n",
                    c11_type_spelling(p->base_type),(int)p->name.len,p->name.data,p->capacity);
        }
    }
    fputs(CE_JIT_SLOT_END "\n",f);
    bool ok = !ferror(f);
    if (fclose(f)) ok = false;
    if (ok) *out = ce_text(arena,buf,len);
    else ce_error(error,0,"cannot finish abstract static-params prologue");
    free(buf);
    return ok;
}

bool ce_jit_params_render_concrete(CeArena *arena, const CeJitParam *params,
                                   size_t nparams, CeText *out, CeError *error) {
    char *buf = NULL; size_t len = 0;
    FILE *f = open_memstream(&buf,&len);
    if (!f) return ce_error(error,0,"cannot allocate concrete static-params prologue");
    /* Emit all int-fitting scalar params and array _CAP/_LEN bounds inside ONE
       enum declaration so comparisons between static params never trigger
       -Wenum-compare under GCC/Clang -Wall -Wextra -Werror. */
    size_t enum_count = 0;
    for (size_t i = 0; i < nparams; ++i) {
        const CeJitParam *p = &params[i];
        if (!p->is_array) {
            if (!fits_in_c_enum(p->base_type,p->scalar)) continue;
            fputs(enum_count ? ",\n" : "enum {\n",f);
            fprintf(f,"%.*s = ",(int)p->name.len,p->name.data);
            emit_enum_value(f,p->base_type,p->scalar);
            ++enum_count;
        } else {
            fputs(enum_count ? ",\n" : "enum {\n",f);
            fprintf(f,"%.*s_CAP = %zu,\n%.*s_LEN = %zu",
                    (int)p->name.len,p->name.data,p->capacity,
                    (int)p->name.len,p->name.data,p->nelems);
            enum_count += 2;
        }
    }
    if (enum_count) fputs("\n};\n",f);
    for (size_t i = 0; i < nparams; ++i) {
        const CeJitParam *p = &params[i];
        if (!p->is_array) {
            if (fits_in_c_enum(p->base_type,p->scalar)) continue;
            fprintf(f,"static const %s %.*s = ",c11_type_spelling(p->base_type),
                    (int)p->name.len,p->name.data);
            emit_c11_literal(f,p->base_type,p->scalar);
            fputs(";\n",f);
        } else {
            fprintf(f,"static const %s %.*s[%zu] = { ",c11_type_spelling(p->base_type),
                    (int)p->name.len,p->name.data,p->capacity);
            if (!p->nelems) fputs("0",f);
            else for (size_t k = 0; k < p->nelems; ++k) {
                if (k) fputs(", ",f);
                emit_c11_literal(f,p->base_type,p->elems[k]);
            }
            fputs(" };\n",f);
        }
    }
    bool ok = !ferror(f);
    if (fclose(f)) ok = false;
    if (ok) *out = ce_text(arena,buf,len);
    else ce_error(error,0,"cannot finish concrete static-params prologue");
    free(buf);
    return ok;
}

static const char *find_exact_substr(const char *hay, size_t hay_len, const char *needle) {
    size_t nlen = strlen(needle);
    if (!nlen || nlen > hay_len) return NULL;
    for (size_t i = 0; i + nlen <= hay_len; ++i) {
        if (!memcmp(hay + i,needle,nlen)) return hay + i;
    }
    return NULL;
}

bool ce_jit_params_strip_abstract_slot(CeArena *arena, CeText closed_c,
                                       CeText *out, CeError *error) {
    const char *base = (const char *)closed_c.data;
    size_t blen = strlen(CE_JIT_SLOT_BEGIN);
    size_t elen = strlen(CE_JIT_SLOT_END);
    const char *b1 = find_exact_substr(base,closed_c.len,CE_JIT_SLOT_BEGIN);
    if (!b1) return ce_error(error,0,"instantiable closed TU is missing static-params BEGIN sentinel");
    size_t b_off = (size_t)(b1 - base);
    if (find_exact_substr(base + b_off + blen,closed_c.len - b_off - blen,CE_JIT_SLOT_BEGIN))
        return ce_error(error,0,"instantiable closed TU contains duplicate static-params BEGIN sentinel");
    const char *e1 = find_exact_substr(base + b_off + blen,closed_c.len - b_off - blen,CE_JIT_SLOT_END);
    if (!e1) return ce_error(error,0,"instantiable closed TU is missing static-params END sentinel");
    size_t e_end = (size_t)(e1 - base) + elen;
    if (find_exact_substr(base + e_end,closed_c.len - e_end,CE_JIT_SLOT_END))
        return ce_error(error,0,"instantiable closed TU contains duplicate static-params END sentinel");
    if (e_end < closed_c.len && base[e_end] == '\n') ++e_end;
    const char *marker = CE_JIT_SLOT_MARKER "\n";
    size_t mlen = strlen(marker);
    size_t total = b_off + mlen + (closed_c.len - e_end);
    unsigned char *buf = ce_alloc(arena,total + 1);
    memcpy(buf,base,b_off);
    memcpy(buf + b_off,marker,mlen);
    memcpy(buf + b_off + mlen,base + e_end,closed_c.len - e_end);
    buf[total] = '\0';
    *out = (CeText){buf,total};
    return true;
}

bool ce_jit_params_splice_slot(CeArena *arena, CeText body, CeText replacement,
                               CeText *out, CeError *error) {
    const char *base = (const char *)body.data;
    const char *marker = CE_JIT_SLOT_MARKER;
    size_t mlen = strlen(marker);
    const char *p = find_exact_substr(base,body.len,marker);
    if (!p) return ce_error(error,0,"instantiable body is missing static-params slot marker");
    size_t off = (size_t)(p - base);
    size_t after = off + mlen;
    if (find_exact_substr(base + after,body.len - after,marker))
        return ce_error(error,0,"instantiable body contains multiple static-params slot markers");
    if (after < body.len && base[after] == '\n') ++after;
    size_t total = off + replacement.len + (body.len - after);
    unsigned char *buf = ce_alloc(arena,total + 1);
    memcpy(buf,base,off);
    if (replacement.len) memcpy(buf + off,replacement.data,replacement.len);
    memcpy(buf + off + replacement.len,base + after,body.len - after);
    buf[total] = '\0';
    *out = (CeText){buf,total};
    return true;
}
