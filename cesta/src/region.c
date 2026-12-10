/* Regional admission protocols instantiated from cesta-tables/1 tables,
   checked through cesta-protocol/2 and mechanically bridged into Cesta's
   ownership/effect checker to prove guard C bodies are pure (zero writes,
   zero globals, zero allocations, zero callbacks, only approved read-only
   pure callees). */

#define _POSIX_C_SOURCE 200809L
#include "region.h"
#include "native.h"
#include "protocol.h"
#include "table.h"

#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    CeText id;
    CeText context;
    CeText guard;
    CeText fast;
    CeText fallback;
    CeText theorem;
    CeText counter_enter;
    CeText counter_admitted;
    CeText counter_declined;
    CeText counter_fallback;
    CeText admit_name;
    CeText dispatch_name;
    size_t offset;
} RegionRow;

static bool head(const CeAtom *a, const char *word) {
    return a && a->kind == CE_ATOM_LIST && a->len &&
        a->items[0]->kind == CE_ATOM_SYMBOL && ce_is(a->items[0]->text,word);
}

static const CeAtom *field(const CeAtom *list, const char *name) {
    for (size_t i = 1; list && list->kind == CE_ATOM_LIST && i < list->len; ++i)
        if (head(list->items[i],name)) return list->items[i];
    return NULL;
}

static bool parse_u64(const CeAtom *a, unsigned long long *out) {
    if (!a || a->kind != CE_ATOM_SYMBOL || !a->text.len) return false;
    unsigned long long v = 0;
    for (size_t i = 0; i < a->text.len; ++i) {
        unsigned c = a->text.data[i];
        if (c < '0' || c > '9') return false;
        v = v * 10 + (c - '0');
    }
    *out = v;
    return true;
}

static CeText suffixed(CeArena *arena, CeText base, const char *suffix) {
    size_t n = strlen(suffix);
    unsigned char *buf = ce_alloc(arena,base.len + n + 1);
    memcpy(buf,base.data,base.len);
    memcpy(buf + base.len,suffix,n);
    buf[base.len + n] = '\0';
    return (CeText){buf,base.len + n};
}

static CeText cstr_view(const char *s) { return (CeText){(unsigned char *)s,strlen(s)}; }

static bool require_col_v(const CeTable *table, const char *name, unsigned kind,
                          size_t *out, CeError *error) {
    size_t idx = ce_table_column(table,cstr_view(name));
    if (idx == SIZE_MAX)
        return ce_error(error,table->offset,"regions table is missing required column %s",name);
    if (table->columns[idx].kind != kind)
        return ce_error(error,table->offset,"regions table column %s has wrong type (expected %s)",
                        name,kind == CE_COLUMN_TEXT ? "Text" : "Identifier");
    *out = idx;
    return true;
}

static bool valid_region_ident(CeText t, const char *role, size_t offset, CeError *error) {
    if (!ce_table_c_name(t))
        return ce_error(error,offset,"region %s '%.*s' must be a C declaration identifier",
                        role,(int)t.len,t.data);
    return true;
}

static bool load_regions(CeArena *arena, const char *bundle_path, const char *table_name,
                         RegionRow **out_rows, size_t *out_len, CeError *error) {
    CeTables bundle;
    if (!ce_tables_load(arena,bundle_path,&bundle,error)) return false;
    const CeTable *table = ce_tables_find(&bundle,cstr_view(table_name));
    if (!table) return ce_error(error,0,"regions bundle has no table named %s",table_name);
    if (!table->nrows) return ce_error(error,table->offset,"regions table %s has no rows",table_name);

    size_t c_id, c_ctx, c_guard, c_fast, c_fb, c_thm, c_enter, c_adm, c_dec, c_cfb;
    if (!require_col_v(table,"id",CE_COLUMN_IDENTIFIER,&c_id,error) ||
        !require_col_v(table,"context",CE_COLUMN_IDENTIFIER,&c_ctx,error) ||
        !require_col_v(table,"guard",CE_COLUMN_IDENTIFIER,&c_guard,error) ||
        !require_col_v(table,"fast",CE_COLUMN_IDENTIFIER,&c_fast,error) ||
        !require_col_v(table,"fallback",CE_COLUMN_IDENTIFIER,&c_fb,error) ||
        !require_col_v(table,"theorem",CE_COLUMN_TEXT,&c_thm,error) ||
        !require_col_v(table,"counter_enter",CE_COLUMN_IDENTIFIER,&c_enter,error) ||
        !require_col_v(table,"counter_admitted",CE_COLUMN_IDENTIFIER,&c_adm,error) ||
        !require_col_v(table,"counter_declined",CE_COLUMN_IDENTIFIER,&c_dec,error) ||
        !require_col_v(table,"counter_fallback",CE_COLUMN_IDENTIFIER,&c_cfb,error))
        return false;

    RegionRow *rows = ce_alloc(arena,table->nrows * sizeof(*rows));
    for (size_t r = 0; r < table->nrows; ++r) {
        const CeAtom *row = table->rows[r];
        RegionRow *rr = &rows[r];
        rr->offset = row->offset;
        rr->id = row->items[c_id+1]->text;
        rr->context = row->items[c_ctx+1]->text;
        rr->guard = row->items[c_guard+1]->text;
        rr->fast = row->items[c_fast+1]->text;
        rr->fallback = row->items[c_fb+1]->text;
        rr->theorem = row->items[c_thm+1]->text;
        rr->counter_enter = row->items[c_enter+1]->text;
        rr->counter_admitted = row->items[c_adm+1]->text;
        rr->counter_declined = row->items[c_dec+1]->text;
        rr->counter_fallback = row->items[c_cfb+1]->text;
        if (!valid_region_ident(rr->id,"id",rr->offset,error) ||
            !valid_region_ident(rr->context,"context",rr->offset,error) ||
            !valid_region_ident(rr->guard,"guard",rr->offset,error) ||
            !valid_region_ident(rr->fast,"fast",rr->offset,error) ||
            !valid_region_ident(rr->fallback,"fallback",rr->offset,error) ||
            !valid_region_ident(rr->counter_enter,"counter_enter",rr->offset,error) ||
            !valid_region_ident(rr->counter_admitted,"counter_admitted",rr->offset,error) ||
            !valid_region_ident(rr->counter_declined,"counter_declined",rr->offset,error) ||
            !valid_region_ident(rr->counter_fallback,"counter_fallback",rr->offset,error))
            return false;
        if (!rr->theorem.len)
            return ce_error(error,rr->offset,"region %.*s requires a non-empty theorem name",(int)rr->id.len,rr->id.data);
        if (ce_equal(rr->guard,rr->fast) || ce_equal(rr->guard,rr->fallback) || ce_equal(rr->fast,rr->fallback))
            return ce_error(error,rr->offset,"region %.*s must use distinct C functions for guard, fast, and fallback",
                            (int)rr->id.len,rr->id.data);
        if (ce_equal(rr->id,rr->context) || ce_equal(rr->fallback,rr->context))
            return ce_error(error,rr->offset,"region %.*s id/fallback conflicts with context type",
                            (int)rr->id.len,rr->id.data);
        rr->admit_name = suffixed(arena,rr->id,"_admit");
        rr->dispatch_name = suffixed(arena,rr->id,"_dispatch");
        for (size_t prev = 0; prev < r; ++prev) {
            if (ce_equal(rows[prev].id,rr->id))
                return ce_error(error,rr->offset,"duplicate region id %.*s",(int)rr->id.len,rr->id.data);
            if (ce_equal(rows[prev].dispatch_name,rr->dispatch_name) ||
                ce_equal(rows[prev].admit_name,rr->dispatch_name) ||
                ce_equal(rows[prev].dispatch_name,rr->admit_name))
                return ce_error(error,rr->offset,"region %.*s generated function collides with earlier region",
                                (int)rr->id.len,rr->id.data);
        }
    }
    *out_rows = rows;
    *out_len = table->nrows;
    return true;
}

static CeAtom *build_region_protocol_atom(CeArena *arena, const RegionRow *r, CeError *error) {
    char *buf = NULL; size_t len = 0;
    FILE *f = open_memstream(&buf,&len);
    if (!f) { ce_error(error,r->offset,"cannot allocate region protocol"); return NULL; }
    fprintf(f,
            "(Protocol \"cesta-protocol/2\"\n"
            "  (Context %.*s)\n"
            "  (Hooks\n"
            "    (Hook guard %.*s guard (Requires) (Uses) (Proves region_admitted) (Reads region_state))\n"
            "    (Hook fast %.*s effect (Requires region_admitted) (Uses) (Proves) (Reads region_state) (Writes region_state)))\n"
            "  (Resources)\n"
            "  (Entry (Facts) (Owns))\n"
            "  (Body\n"
            "    (Call guard\n"
            "      (Call fast (Return answered) (Return raised))\n"
            "      (Return declined)))\n"
            "  (Instances region_state)\n"
            "  (Dependencies (Depends region_admitted region_state)))\n",
            (int)r->context.len,r->context.data,
            (int)r->guard.len,r->guard.data,
            (int)r->fast.len,r->fast.data);
    bool ok = !ferror(f);
    if (fclose(f)) ok = false;
    CeAtom *atom = NULL;
    if (ok) ok = ce_atom_read(arena,ce_text(arena,buf,len),&atom,error);
    else ce_error(error,r->offset,"cannot finish region protocol");
    free(buf);
    return ok ? atom : NULL;
}

static bool pure_callee_allowed(CeText name, const char **allow, size_t nallow) {
    for (size_t i = 0; i < nallow; ++i)
        if (ce_is(name,allow[i])) return true;
    return false;
}

/* Mechanically verify every declared region guard against Cesta's ownership
   checker (pure mode: zero writes, zero globals, zero allocations, zero
   callbacks, and only explicitly approved read-only pure callees). */
static bool verify_guards_pure(CeArena *arena, const RegionRow *rows, size_t nrows,
                               const char *unit_path, const char *compiler,
                               size_t nflags, char **flags,
                               const char **allow_pure, size_t nallow_pure,
                               CeError *error) {
    CeText source = {0};
    if (!ce_read_file(arena,unit_path,&source,error)) return false;

    CeGrammar grammar = {0};
    if (!ce_builtin_language(&grammar,false,error)) return false;

    char **args = ce_alloc(arena,(nflags + 4) * sizeof(*args));
    size_t nargs = 0;
    args[nargs++] = (char *)compiler;
    bool has_std = false;
    for (size_t i = 0; i < nflags; ++i) {
        has_std |= !strncmp(flags[i],"-std=",5);
        args[nargs++] = flags[i];
    }
    if (!has_std) args[nargs++] = "-std=c11";

    CeNativeOutput expanded = {.want_jit = true};
    bool ok = ce_native_export(&grammar,arena,source,NULL,unit_path,nargs,args,NULL,NULL,&expanded,error);
    ce_grammar_free(&grammar);
    if (!ok) return false;
    if (!expanded.ownership || !expanded.jit_unit.len)
        return ce_error(error,0,"--verify-guards requires a native-c/1 unit with (ownership ...) checks");

    CeAtom *summary = NULL;
    if (!ce_atom_read(arena,expanded.jit_unit,&summary,error) || !head(summary,"jit-unit"))
        return ce_error(error,0,"guard verification produced malformed ownership summary");

    const CeAtom *checked_effects = field(summary,"checked-effects");
    if (!checked_effects)
        return ce_error(error,0,"ownership summary missing checked-effects section");

    for (size_t r = 0; r < nrows; ++r) {
        CeText gname = rows[r].guard;
        const CeAtom *fn = NULL;
        for (size_t i = 1; i < checked_effects->len; ++i) {
            const CeAtom *item = checked_effects->items[i];
            if (head(item,"fn") && item->len >= 2 && item->items[1]->kind == CE_ATOM_SYMBOL &&
                ce_equal(item->items[1]->text,gname)) {
                fn = item;
                break;
            }
        }
        if (!fn)
            return ce_error(error,rows[r].offset,
                            "region %.*s guard '%.*s' has no ownership-checked C definition in %s",
                            (int)rows[r].id.len,rows[r].id.data,(int)gname.len,gname.data,unit_path);

        const CeAtom *w = field(fn,"writes");
        const CeAtom *gl = field(fn,"globals");
        const CeAtom *al = field(fn,"allocs");
        const CeAtom *cb = field(fn,"callbacks");
        const CeAtom *fc = field(fn,"foreign-callees");
        unsigned long long writes = 1, globals = 1, allocs = 1, callbacks = 1;
        if (!w || w->len != 2 || !parse_u64(w->items[1],&writes) ||
            !gl || gl->len != 2 || !parse_u64(gl->items[1],&globals) ||
            !al || al->len != 2 || !parse_u64(al->items[1],&allocs) ||
            !cb || cb->len != 2 || !parse_u64(cb->items[1],&callbacks) || !fc)
            return ce_error(error,rows[r].offset,"malformed checked-effects entry for guard %.*s",
                            (int)gname.len,gname.data);

        if (writes != 0)
            return ce_error(error,rows[r].offset,
                            "region %.*s guard '%.*s' is not pure: writes through parameter or record field (guards must take read-only inputs)",
                            (int)rows[r].id.len,rows[r].id.data,(int)gname.len,gname.data);
        if (globals != 0)
            return ce_error(error,rows[r].offset,
                            "region %.*s guard '%.*s' is not pure: touches %llu mutable global%s",
                            (int)rows[r].id.len,rows[r].id.data,(int)gname.len,gname.data,
                            globals,globals == 1 ? "" : "s");
        if (allocs != 0)
            return ce_error(error,rows[r].offset,
                            "region %.*s guard '%.*s' is not pure: performs allocation or ownership transfer",
                            (int)rows[r].id.len,rows[r].id.data,(int)gname.len,gname.data);
        if (callbacks != 0)
            return ce_error(error,rows[r].offset,
                            "region %.*s guard '%.*s' is not pure: invokes callback",
                            (int)rows[r].id.len,rows[r].id.data,(int)gname.len,gname.data);

        for (size_t i = 1; i < fc->len; ++i) {
            const CeAtom *callee = fc->items[i];
            if (!head(callee,"callee") || callee->len < 2 || callee->items[1]->kind != CE_ATOM_SYMBOL)
                return ce_error(error,rows[r].offset,"malformed foreign callee entry for guard %.*s",
                                (int)gname.len,gname.data);
            CeText cname = callee->items[1]->text;
            const CeAtom *cw = field(callee,"writes");
            const CeAtom *ca = field(callee,"allocs");
            const CeAtom *cc = field(callee,"callbacks");
            unsigned long long cwrites = 1, callocs = 1, ccallbacks = 1;
            if (!cw || cw->len != 2 || !parse_u64(cw->items[1],&cwrites) ||
                !ca || ca->len != 2 || !parse_u64(ca->items[1],&callocs) ||
                !cc || cc->len != 2 || !parse_u64(cc->items[1],&ccallbacks))
                return ce_error(error,rows[r].offset,"malformed foreign callee contract for %.*s",
                                (int)cname.len,cname.data);
            if (!pure_callee_allowed(cname,allow_pure,nallow_pure))
                return ce_error(error,rows[r].offset,
                                "region %.*s guard '%.*s' calls unapproved foreign function '%.*s' (declare pure body or pass --allow-pure-callee %.*s)",
                                (int)rows[r].id.len,rows[r].id.data,(int)gname.len,gname.data,
                                (int)cname.len,cname.data,(int)cname.len,cname.data);
            if (cwrites != 0 || callocs != 0 || ccallbacks != 0)
                return ce_error(error,rows[r].offset,
                                "region %.*s guard '%.*s' calls foreign '%.*s' whose ownership contract is not read-only pure (writes=%llu allocs=%llu callbacks=%llu)",
                                (int)rows[r].id.len,rows[r].id.data,(int)gname.len,gname.data,
                                (int)cname.len,cname.data,cwrites,callocs,ccallbacks);
        }
    }
    return true;
}

static void emit_c_string(FILE *f, CeText text) {
    fputc('"',f);
    for (size_t i = 0; i < text.len; ++i) {
        unsigned char c = text.data[i];
        if (c == '"' || c == '\\') { fputc('\\',f); fputc((int)c,f); }
        else if (c == '?' && i + 1 < text.len && text.data[i+1] == '?') fputs("\\?",f);
        else if (c < 0x20 || c >= 0x7f) fprintf(f,"\\%03o",c);
        else fputc((int)c,f);
    }
    fputc('"',f);
}

static bool render_region_header(CeArena *arena, const RegionRow *rows, size_t nrows,
                                 CeText protocol_header, CeText *out, CeError *error) {
    char *buf = NULL; size_t len = 0;
    FILE *f = open_memstream(&buf,&len);
    if (!f) return ce_error(error,0,"cannot allocate region header");

    fwrite(protocol_header.data,1,protocol_header.len,f);

    fputs("\n/* Regional admission dispatchers and Lean theorem metadata. */\n",f);
    fputs("#if defined(CestaRegionId) || defined(CESTA_REGION_COUNT) || defined(CESTA_REGION_ROWS) || \\\n"
          "    defined(cesta_region_theorem) || defined(cesta_out) || defined(cesta_region_id)",f);
    for (size_t r = 0; r < nrows; ++r) {
        fprintf(f," || \\\n    defined(%.*s) || defined(%.*s) || defined(CESTA_REGION_%.*s)",
                (int)rows[r].dispatch_name.len,rows[r].dispatch_name.data,
                (int)rows[r].fallback.len,rows[r].fallback.data,
                (int)rows[r].id.len,rows[r].id.data);
    }
    fputs("\n#error \"regional admission identifier conflicts with a macro\"\n#endif\n",f);

    fputs("\ntypedef enum CestaRegionId {\n",f);
    for (size_t r = 0; r < nrows; ++r)
        fprintf(f,"    CESTA_REGION_%.*s = %zu,\n",(int)rows[r].id.len,rows[r].id.data,r);
    fprintf(f,"    CESTA_REGION_COUNT = %zu\n} CestaRegionId;\n",nrows);

    fputs("\nstatic inline const char *cesta_region_theorem(CestaRegionId cesta_region_id) {\n"
          "    switch (cesta_region_id) {\n",f);
    for (size_t r = 0; r < nrows; ++r) {
        fprintf(f,"    case CESTA_REGION_%.*s: return ",(int)rows[r].id.len,rows[r].id.data);
        emit_c_string(f,rows[r].theorem);
        fputs(";\n",f);
    }
    fputs("    default: return \"\";\n    }\n}\n",f);

    fputs("\n#define CESTA_REGION_ROWS(X)",f);
    for (size_t r = 0; r < nrows; ++r) {
        fprintf(f," \\\n    X(%.*s, %.*s, %.*s, %.*s, %.*s, ",
                (int)rows[r].id.len,rows[r].id.data,
                (int)rows[r].context.len,rows[r].context.data,
                (int)rows[r].guard.len,rows[r].guard.data,
                (int)rows[r].fast.len,rows[r].fast.data,
                (int)rows[r].fallback.len,rows[r].fallback.data);
        emit_c_string(f,rows[r].theorem);
        fprintf(f,", %.*s, %.*s, %.*s, %.*s)",
                (int)rows[r].counter_enter.len,rows[r].counter_enter.data,
                (int)rows[r].counter_admitted.len,rows[r].counter_admitted.data,
                (int)rows[r].counter_declined.len,rows[r].counter_declined.data,
                (int)rows[r].counter_fallback.len,rows[r].counter_fallback.data);
    }
    fputc('\n',f);

    for (size_t r = 0; r < nrows; ++r) {
        const RegionRow *rr = &rows[r];
        fprintf(f,
                "\n#ifndef %.*s_COUNT_EVENT\n"
                "#define %.*s_COUNT_EVENT(ctx, counter) ((void)(ctx), (void)(counter))\n"
                "#endif\n"
                "static inline %.*s_outcome\n"
                "%.*s(%.*s *ctx)\n"
                "{\n"
                "    %.*s_COUNT_EVENT(ctx, %.*s);\n"
                "    %.*s_outcome cesta_out = %.*s(ctx);\n"
                "    if (cesta_out == %.*s_declined) {\n"
                "        %.*s_COUNT_EVENT(ctx, %.*s);\n"
                "        %.*s_COUNT_EVENT(ctx, %.*s);\n"
                "        return %.*s(ctx) ? %.*s_done : %.*s_raised;\n"
                "    }\n"
                "    %.*s_COUNT_EVENT(ctx, %.*s);\n"
                "    return cesta_out;\n"
                "}\n",
                (int)rr->id.len,rr->id.data,
                (int)rr->id.len,rr->id.data,
                (int)rr->admit_name.len,rr->admit_name.data,
                (int)rr->dispatch_name.len,rr->dispatch_name.data,
                (int)rr->context.len,rr->context.data,
                (int)rr->id.len,rr->id.data,(int)rr->counter_enter.len,rr->counter_enter.data,
                (int)rr->admit_name.len,rr->admit_name.data,(int)rr->admit_name.len,rr->admit_name.data,
                (int)rr->admit_name.len,rr->admit_name.data,
                (int)rr->id.len,rr->id.data,(int)rr->counter_declined.len,rr->counter_declined.data,
                (int)rr->id.len,rr->id.data,(int)rr->counter_fallback.len,rr->counter_fallback.data,
                (int)rr->fallback.len,rr->fallback.data,
                (int)rr->admit_name.len,rr->admit_name.data,(int)rr->admit_name.len,rr->admit_name.data,
                (int)rr->id.len,rr->id.data,(int)rr->counter_admitted.len,rr->counter_admitted.data);
    }

    bool ok = !ferror(f);
    if (fclose(f)) ok = false;
    if (ok) *out = ce_text(arena,buf,len);
    else ce_error(error,0,"cannot finish region header");
    free(buf);
    return ok;
}

static bool render_region_plan(CeArena *arena, const RegionRow *rows, size_t nrows,
                               CeText protocol_plan, bool guards_verified,
                               const char **allow_pure, size_t nallow_pure,
                               CeText *out, CeError *error) {
    char *buf = NULL; size_t len = 0;
    FILE *f = open_memstream(&buf,&len);
    if (!f) return ce_error(error,0,"cannot allocate region plan");

    fwrite(protocol_plan.data,1,protocol_plan.len,f);
    for (size_t r = 0; r < nrows; ++r) {
        const RegionRow *rr = &rows[r];
        fprintf(f,"(cesta-region-admission/1 %.*s (Context %.*s) (Guard %.*s) (Fast %.*s) (Fallback %.*s) (Theorem ",
                (int)rr->id.len,rr->id.data,
                (int)rr->context.len,rr->context.data,
                (int)rr->guard.len,rr->guard.data,
                (int)rr->fast.len,rr->fast.data,
                (int)rr->fallback.len,rr->fallback.data);
        ce_quote(f,rr->theorem);
        fprintf(f,") (Counters %.*s %.*s %.*s %.*s) (GuardVerified %s (Mode pure) (PureCallees",
                (int)rr->counter_enter.len,rr->counter_enter.data,
                (int)rr->counter_admitted.len,rr->counter_admitted.data,
                (int)rr->counter_declined.len,rr->counter_declined.data,
                (int)rr->counter_fallback.len,rr->counter_fallback.data,
                guards_verified ? "true" : "false");
        for (size_t i = 0; i < nallow_pure; ++i) fprintf(f," %s",allow_pure[i]);
        fputs(")))\n",f);
    }
    bool ok = !ferror(f);
    if (fclose(f)) ok = false;
    if (ok) *out = ce_text(arena,buf,len);
    else ce_error(error,0,"cannot finish region plan");
    free(buf);
    return ok;
}

static bool write_text_file(const char *path, CeText text, CeError *error) {
    FILE *f = path ? fopen(path,"wb") : stdout;
    if (!f) return ce_error(error,0,"cannot open %s: %s",path ? path : "stdout",strerror(errno));
    bool ok = !text.len || fwrite(text.data,1,text.len,f) == text.len;
    if (path) ok = fclose(f) == 0 && ok;
    else ok = fflush(f) == 0 && ok;
    return ok || ce_error(error,0,"cannot write %s",path ? path : "stdout");
}

static bool verify_text_file(CeArena *arena, const char *path, CeText expected, CeError *error) {
    CeText actual = {0};
    if (!ce_read_file(arena,path,&actual,error)) return false;
    return (actual.len == expected.len && !memcmp(actual.data,expected.data,expected.len)) ||
        ce_error(error,0,"recorded region output differs from checked table: %s",path);
}

int ce_region_command(int argc, char **argv) {
    const char *usage =
        "usage: cesta protocol regions check|plan|export|verify BUNDLE TABLE [-o HEADER] [--plan FILE]\n"
        "                              [--verify-guards UNIT.cesta [--allow-pure-callee NAME]... [--cc COMPILER [-- FLAGS]]]\n";
    if (argc < 6) { fputs(usage,stderr); return 2; }
    const char *mode = argv[3];
    bool checking = !strcmp(mode,"check"), planning = !strcmp(mode,"plan"),
         exporting = !strcmp(mode,"export"), verifying = !strcmp(mode,"verify");
    if (!checking && !planning && !exporting && !verifying) { fputs(usage,stderr); return 2; }

    const char *bundle_path = argv[4], *table_name = argv[5];
    const char *out_path = NULL, *plan_path = NULL, *guards_unit = NULL;
    const char *compiler = getenv("CESTA_CC");
    if (!compiler || !*compiler) compiler = "cc";

    CeArena arena = {0};
    CeError error = {{0},0};
    const char **allow_pure = ce_alloc(&arena,((size_t)argc + 1) * sizeof(*allow_pure));
    size_t nallow_pure = 0;
    char **cc_flags = ce_alloc(&arena,((size_t)argc + 1) * sizeof(*cc_flags));
    size_t ncc_flags = 0;

    for (int i = 6; i < argc; ++i) {
        if (!strcmp(argv[i],"--")) {
            while (++i < argc) cc_flags[ncc_flags++] = argv[i];
            break;
        }
        if (!strcmp(argv[i],"-o") && i+1 < argc && !out_path) out_path = argv[++i];
        else if (!strcmp(argv[i],"--plan") && i+1 < argc && !plan_path) plan_path = argv[++i];
        else if (!strcmp(argv[i],"--verify-guards") && i+1 < argc && !guards_unit) guards_unit = argv[++i];
        else if (!strcmp(argv[i],"--allow-pure-callee") && i+1 < argc) allow_pure[nallow_pure++] = argv[++i];
        else if (!strcmp(argv[i],"--cc") && i+1 < argc) compiler = argv[++i];
        else { fputs(usage,stderr); ce_arena_free(&arena); return 2; }
    }
    if ((checking && (out_path || plan_path)) || (planning && plan_path) ||
        (verifying && !out_path) || (!guards_unit && nallow_pure)) {
        fputs(usage,stderr); ce_arena_free(&arena); return 2;
    }

    RegionRow *rows = NULL; size_t nrows = 0;
    bool ok = load_regions(&arena,bundle_path,table_name,&rows,&nrows,&error);

    CeText proto_header = {0}, proto_plan = {0}, full_header = {0}, full_plan = {0};
    if (ok) {
        CeText *ids = ce_alloc(&arena,nrows * sizeof(*ids));
        CeAtom **atoms = ce_alloc(&arena,nrows * sizeof(*atoms));
        for (size_t r = 0; r < nrows && ok; ++r) {
            ids[r] = rows[r].admit_name;
            atoms[r] = build_region_protocol_atom(&arena,&rows[r],&error);
            if (!atoms[r]) ok = false;
        }
        if (ok) ok = ce_protocol_expand_atoms(&arena,ids,atoms,nrows,&proto_header,&proto_plan,&error);
    }

    if (ok && guards_unit)
        ok = verify_guards_pure(&arena,rows,nrows,guards_unit,compiler,ncc_flags,cc_flags,allow_pure,nallow_pure,&error);

    if (ok) {
        const char *outputs[2] = {out_path, plan_path};
        for (size_t i = 0; ok && i < 2; ++i) if (outputs[i]) {
            if (ce_same_file(outputs[i],bundle_path) || (guards_unit && ce_same_file(outputs[i],guards_unit)))
                ok = ce_error(&error,0,"region output would overwrite an input file");
            if (ok && i == 1 && outputs[0] && ce_same_file(outputs[0],outputs[1]))
                ok = ce_error(&error,0,"region outputs must have distinct paths");
        }
    }

    if (ok && checking) {
        printf("regions: %zu checked%s\n",nrows,guards_unit ? " (guards verified pure)" : "");
    } else if (ok) {
        ok = render_region_header(&arena,rows,nrows,proto_header,&full_header,&error) &&
             render_region_plan(&arena,rows,nrows,proto_plan,guards_unit != NULL,allow_pure,nallow_pure,&full_plan,&error);
        if (ok && verifying) {
            ok = verify_text_file(&arena,out_path,full_header,&error);
            if (ok && plan_path) ok = verify_text_file(&arena,plan_path,full_plan,&error);
        } else if (ok) {
            ok = write_text_file(out_path,planning ? full_plan : full_header,&error);
            if (ok && plan_path) ok = write_text_file(plan_path,full_plan,&error);
        }
    }

    if (!ok) fprintf(stderr,"%s: %s\n",bundle_path,error.message);
    ce_arena_free(&arena);
    return ok ? 0 : 1;
}
