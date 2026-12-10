/* Semantic enum-use inventory and ratcheting comparison gate (`cesta enum-use`).
   Identifies enum values, comparisons, boolean tests, and switch dispatches using
   Cesta's full phase-4 preprocessor provenance, name binding, and C11 elaboration. */

#define _POSIX_C_SOURCE 200809L
#include "enum_use.h"
#include "sema.h"
#include "pp.h"

#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

CeText ce_builtin_CPPGNUGrammar(void);

typedef struct {
    const char *kind;        /* compare-eq, compare-ne, compare-ord, compare-bool, switch, switch-case, value */
    const char *context;     /* if-cond, switch-case, ternary-cond, loop-cond, return, init, assign, call-arg, ... */
    CeText enumerator;       /* enumerator name, or synthetic tag like <enum-expr> / <int-case> */
    CeText function;         /* enclosing function name, or <file-scope> */
    const char *file;
    unsigned line;
    CeText macro;            /* outermost invoked macro name, if expanded from a macro */
    bool is_compare;         /* true for dialect-branching comparisons/switches */
} EnumSite;

typedef struct {
    char *scope;             /* optional FILE scope before ':', or NULL */
    char *function;
    size_t allowed;
    size_t line;
    bool applies_to_tu;
} AllowEntry;

typedef struct {
    CeText function;
    size_t count;
    const char *first_file;
    unsigned first_line;
} FnCount;

typedef struct {
    CeSema *sema;
    const CePPResult *pp;
    CeText source;
    const char *main_source;
    bool include_headers;
    bool have_pp;

    CeEntity **targets;
    size_t ntargets;
    CePointerMap enumerators; /* CeEntity* (CE_ENTITY_ENUMERATOR) -> CeEntity* (owning enum tag) */
    CePointerMap consumed;    /* CeTree* (direct operand/case var already reported) -> (void*)1 */

    CeText current_fn;
    const char *branch_ctx;
    bool in_target_switch;
    size_t *switch_cases;

    const char *cached_file;
    bool cached_is_main;

    EnumSite *sites;
    size_t nsites, site_cap;
} Audit;

static bool is_target_tag(const Audit *a, const CeEntity *tag) {
    if (!tag) return false;
    for (size_t i = 0; i < a->ntargets; ++i)
        if (a->targets[i] == tag) return true;
    return false;
}

static bool is_target_type(const Audit *a, const CeType *t) {
    return t && t->kind == CE_T_ENUM && is_target_tag(a,t->tag);
}

static CeEntity *var_enumerator(const Audit *a, const CeTree *t) {
    if (!t || ce_sema_kind(a->sema,t) != CE_K_Var || t->len < 1) return NULL;
    const CeUse *use = ce_sema_use(a->sema,t->children[0]);
    if (!use || !use->entity || use->entity->kind != CE_ENTITY_ENUMERATOR) return NULL;
    return ce_pointer_get(&a->enumerators,use->entity) ? use->entity : NULL;
}

static bool expr_targets_enum(const Audit *a, const CeTree *t,
                              CeEntity **out_enumerator, const CeTree **out_var) {
    if (out_enumerator) *out_enumerator = NULL;
    if (out_var) *out_var = NULL;
    if (!t) return false;
    const CeTree *cur = t;
    for (;;) {
        if (cur->production >= 0 && ce_sema_kind(a->sema,cur) == CE_K_SomeFullExpression && cur->len >= 1) {
            cur = cur->children[0];
            continue;
        }
        const CeExpr *x = ce_sema_expr(a->sema,cur);
        CeEntity *en = var_enumerator(a,cur);
        if (en) {
            if (out_enumerator) *out_enumerator = en;
            if (out_var) *out_var = cur;
            return true;
        }
        if (x && is_target_type(a,x->type)) return true;
        if (cur->production < 0) return false;
        unsigned k = ce_sema_kind(a->sema,cur);
        if (k == CE_K_Cast && cur->len >= 2) cur = cur->children[1];
        else if ((k == CE_K_UnaryPlus || k == CE_K_GNUExpressionExtension) && cur->len >= 1) cur = cur->children[0];
        else return false;
    }
}

static unsigned offset_line(CeText source, size_t offset) {
    unsigned line = 1;
    for (size_t i = 0; i < offset && i < source.len; ++i)
        if (source.data[i] == '\n') ++line;
    return line;
}

static bool file_matches_main(Audit *a, const char *file) {
    if (!a->have_pp || a->include_headers || !a->main_source) return true;
    if (!file) return false;
    if (file == a->cached_file) return a->cached_is_main;
    bool ok = !strcmp(file,a->main_source) || ce_same_file(file,a->main_source);
    a->cached_file = file;
    a->cached_is_main = ok;
    return ok;
}

static void record_site(Audit *a, const CeTree *node, const char *kind,
                        CeText enumerator, bool is_compare) {
    const char *file = a->main_source ? a->main_source : "<input>";
    unsigned line = 0;
    CeText macro = {0};
    if (a->have_pp) {
        const CePPOrigin *orig = ce_pp_origin(a->pp,node->offset);
        if (!orig) return;
        file = orig->presumed_file ? orig->presumed_file : file;
        line = orig->presumed_line;
        if (!file_matches_main(a,file)) return;
        const CePPExpansion *exp = orig->expansion ? orig->expansion : orig->argument;
        while (exp && exp->parent) exp = exp->parent;
        if (exp) macro = exp->macro;
    } else {
        line = offset_line(a->source,node->offset);
    }
    if (a->nsites == a->site_cap) {
        a->site_cap = a->site_cap ? a->site_cap*2 : 32;
        a->sites = ce_resize(a->sites,a->site_cap,sizeof(*a->sites));
    }
    a->sites[a->nsites++] = (EnumSite){
        .kind=kind,
        .context=a->branch_ctx ? a->branch_ctx : "expr",
        .enumerator=enumerator,
        .function=a->current_fn,
        .file=file,
        .line=line,
        .macro=macro,
        .is_compare=is_compare
    };
}

static CeText lit(const char *s) { return (CeText){(unsigned char *)s,strlen(s)}; }

static void walk(Audit *a, const CeTree *t);

static void walk_ctx(Audit *a, const CeTree *t, const char *ctx) {
    if (!t) return;
    const char *saved = a->branch_ctx;
    a->branch_ctx = ctx;
    walk(a,t);
    a->branch_ctx = saved;
}

static void check_bool_cond(Audit *a, const CeTree *anchor, const CeTree *cond, const char *ctx) {
    if (!cond) return;
    CeEntity *en = NULL; const CeTree *var = NULL;
    if (expr_targets_enum(a,cond,&en,&var)) {
        if (var) ce_pointer_put(&a->consumed,var,(void *)1);
        const char *saved = a->branch_ctx;
        a->branch_ctx = ctx;
        record_site(a,anchor ? anchor : cond,"compare-bool",en ? en->name : lit("<enum-expr>"),true);
        a->branch_ctx = saved;
    }
    walk_ctx(a,cond,ctx);
}

static void walk(Audit *a, const CeTree *t) {
    if (!t) return;
    if (t->production == -1) return;
    if (t->production == -2) {
        for (size_t i = 0; i < t->len; ++i) walk(a,t->children[i]);
        return;
    }
    unsigned k = ce_sema_kind(a->sema,t);
    switch (k) {
    case CE_K_FunctionDefinition: {
        CeText saved_fn = a->current_fn;
        const char *saved_ctx = a->branch_ctx;
        const CeTree *name = t->len >= 2 ? ce_declarator_name(a->sema,t->children[1]) : NULL;
        a->current_fn = name ? ce_sema_name(a->sema,name) : lit("<anonymous>");
        a->branch_ctx = "expr";
        if (t->len >= 4) walk(a,t->children[3]);
        a->current_fn = saved_fn;
        a->branch_ctx = saved_ctx;
        return;
    }
    case CE_K_EnumDefinition: case CE_K_EnumDefinitionComma:
    case CE_K_GNUEnumDefinition: case CE_K_GNUEnumDefinitionComma: {
        bool leading = k == CE_K_GNUEnumDefinition || k == CE_K_GNUEnumDefinitionComma;
        size_t list_idx = leading ? 2 : 1;
        if (list_idx < t->len) {
            const CeTree *list = t->children[list_idx];
            for (size_t i = 0; i < list->len; ++i) {
                const CeTree *item = list->children[i];
                if (ce_sema_kind(a->sema,item) == CE_K_EnumeratorValue && item->len >= 2)
                    walk_ctx(a,item->children[1],"enum-init");
            }
        }
        return;
    }
    case CE_K_If:
        check_bool_cond(a,t->children[0],t->children[0],"if-cond");
        walk_ctx(a,t->children[1],"if-then");
        return;
    case CE_K_IfElse:
        check_bool_cond(a,t->children[0],t->children[0],"if-cond");
        walk_ctx(a,t->children[1],"if-then");
        walk_ctx(a,t->children[2],"if-else");
        return;
    case CE_K_While:
        check_bool_cond(a,t->children[0],t->children[0],"loop-cond");
        walk_ctx(a,t->children[1],"loop-body");
        return;
    case CE_K_DoWhile:
        walk_ctx(a,t->children[0],"loop-body");
        check_bool_cond(a,t->children[1],t->children[1],"loop-cond");
        return;
    case CE_K_For:
        walk_ctx(a,t->children[0],"loop-init");
        check_bool_cond(a,t->children[1],t->children[1],"loop-cond");
        walk_ctx(a,t->children[2],"loop-step");
        walk_ctx(a,t->children[3],"loop-body");
        return;
    case CE_K_ForDeclaration:
        walk_ctx(a,t->children[0],"loop-init");
        check_bool_cond(a,t->children[1],t->children[1],"loop-cond");
        walk_ctx(a,t->children[2],"loop-step");
        walk_ctx(a,t->children[3],"loop-body");
        return;
    case CE_K_Conditional:
        check_bool_cond(a,t->children[0],t->children[0],"ternary-cond");
        walk_ctx(a,t->children[1],"ternary-then");
        walk_ctx(a,t->children[2],"ternary-else");
        return;
    case CE_K_GNUConditional:
        check_bool_cond(a,t->children[0],t->children[0],"ternary-cond");
        walk_ctx(a,t->children[1],"ternary-else");
        return;
    case CE_K_Switch: {
        CeEntity *ctrl_en = NULL; const CeTree *ctrl_var = NULL;
        bool on_target = expr_targets_enum(a,t->children[0],&ctrl_en,&ctrl_var);
        if (ctrl_var) ce_pointer_put(&a->consumed,ctrl_var,(void *)1);
        walk_ctx(a,t->children[0],"switch-cond");
        bool saved_in = a->in_target_switch;
        size_t *saved_cases = a->switch_cases;
        size_t my_cases = 0;
        a->in_target_switch = on_target;
        a->switch_cases = &my_cases;
        walk_ctx(a,t->children[1],"switch-body");
        a->in_target_switch = saved_in;
        a->switch_cases = saved_cases;
        if (on_target && my_cases == 0) {
            const char *saved_ctx = a->branch_ctx;
            a->branch_ctx = "switch-cond";
            record_site(a,t,"switch",ctrl_en ? ctrl_en->name : lit("<enum-expr>"),true);
            a->branch_ctx = saved_ctx;
        }
        return;
    }
    case CE_K_Case: case CE_K_GNUCaseDeclaration:
    case CE_K_GNUCaseRange: case CE_K_GNUCaseRangeDeclaration: {
        size_t nvals = (k == CE_K_Case || k == CE_K_GNUCaseDeclaration) ? 1 : 2;
        for (size_t i = 0; i < nvals && i < t->len; ++i) {
            CeEntity *en = NULL; const CeTree *var = NULL;
            bool hit = expr_targets_enum(a,t->children[i],&en,&var);
            if (hit || a->in_target_switch) {
                if (var) ce_pointer_put(&a->consumed,var,(void *)1);
                const char *saved_ctx = a->branch_ctx;
                a->branch_ctx = "switch-case";
                record_site(a,t->children[i],"switch-case",
                            en ? en->name : (hit ? lit("<enum-expr>") : lit("<int-case>")),true);
                a->branch_ctx = saved_ctx;
                if (a->switch_cases) ++(*a->switch_cases);
            }
            walk_ctx(a,t->children[i],"switch-case");
        }
        if (nvals < t->len) walk(a,t->children[nvals]);
        return;
    }
    case CE_K_Equal: case CE_K_NotEqual:
    case CE_K_Less: case CE_K_LessEqual: case CE_K_Greater: case CE_K_GreaterEqual: {
        CeEntity *len = NULL, *ren = NULL;
        const CeTree *lvar = NULL, *rvar = NULL;
        bool lhit = expr_targets_enum(a,t->children[0],&len,&lvar);
        bool rhit = expr_targets_enum(a,t->children[1],&ren,&rvar);
        if (lhit || rhit) {
            if (lvar) ce_pointer_put(&a->consumed,lvar,(void *)1);
            if (rvar) ce_pointer_put(&a->consumed,rvar,(void *)1);
            const char *kind = k == CE_K_Equal ? "compare-eq" :
                               k == CE_K_NotEqual ? "compare-ne" : "compare-ord";
            CeText ename = ren ? ren->name : (len ? len->name : lit("<enum-expr>"));
            record_site(a,t,kind,ename,true);
        }
        walk(a,t->children[0]);
        walk(a,t->children[1]);
        return;
    }
    case CE_K_Not: {
        check_bool_cond(a,t,t->children[0],a->branch_ctx ? a->branch_ctx : "expr");
        return;
    }
    case CE_K_And: case CE_K_Or: {
        check_bool_cond(a,t,t->children[0],a->branch_ctx ? a->branch_ctx : "expr");
        check_bool_cond(a,t,t->children[1],a->branch_ctx ? a->branch_ctx : "expr");
        return;
    }
    case CE_K_Return:
        if (t->len >= 1) walk_ctx(a,t->children[0],"return");
        return;
    case CE_K_Assign: case CE_K_MultiplyAssign: case CE_K_DivideAssign: case CE_K_RemainderAssign:
    case CE_K_AddAssign: case CE_K_SubtractAssign: case CE_K_ShiftLeftAssign: case CE_K_ShiftRightAssign:
    case CE_K_BitAndAssign: case CE_K_BitXorAssign: case CE_K_BitOrAssign:
        walk_ctx(a,t->children[0],"assign");
        walk_ctx(a,t->children[1],"assign");
        return;
    case CE_K_InitDeclaratorValue:
        if (t->len >= 2) walk_ctx(a,t->children[1],"init");
        return;
    case CE_K_Call:
        walk(a,t->children[0]);
        if (t->len >= 2) walk_ctx(a,t->children[1],"call-arg");
        return;
    case CE_K_StaticAssertion:
        if (t->len >= 1) walk_ctx(a,t->children[0],"static-assert");
        return;
    case CE_K_Var: {
        CeEntity *en = var_enumerator(a,t);
        if (en && !ce_pointer_get(&a->consumed,t))
            record_site(a,t,"value",en->name,false);
        return;
    }
    default:
        for (size_t i = 0; i < t->len; ++i) walk(a,t->children[i]);
        return;
    }
}

static void collect_enum_targets(Audit *a, const char *name) {
    CeEntity **all = NULL; size_t nall = 0;
    bool have_file_scope = false;
    for (size_t i = 0; i < a->sema->nentities; ++i) {
        CeEntity *e = a->sema->entities[i];
        CeEntity *tag = NULL;
        if (e->kind == CE_ENTITY_TYPEDEF && ce_is(e->name,name) &&
            e->type && e->type->kind == CE_T_ENUM && e->type->tag)
            tag = e->type->tag;
        else if (e->kind == CE_ENTITY_ENUM && ce_is(e->name,name))
            tag = e;
        if (!tag) continue;
        bool dup = false;
        for (size_t j = 0; j < nall; ++j) if (all[j] == tag) { dup = true; break; }
        if (dup) continue;
        all = ce_resize(all,nall+1,sizeof(*all));
        all[nall++] = tag;
        if (e->scope == CE_SCOPE_FILE) have_file_scope = true;
    }
    /* Prefer file-scope declarations when both file-scope and local shadow exist. */
    for (size_t i = 0; i < nall; ++i) {
        if (have_file_scope && all[i]->scope != CE_SCOPE_FILE) continue;
        a->targets = ce_resize(a->targets,a->ntargets+1,sizeof(*a->targets));
        a->targets[a->ntargets++] = all[i];
    }
    free(all);

    for (size_t t = 0; t < a->ntargets; ++t) {
        const CeTree *def = a->targets[t]->definition;
        if (!def) continue;
        unsigned dk = ce_sema_kind(a->sema,def);
        if (dk != CE_K_EnumDefinition && dk != CE_K_EnumDefinitionComma &&
            dk != CE_K_GNUEnumDefinition && dk != CE_K_GNUEnumDefinitionComma)
            continue;
        bool leading = dk == CE_K_GNUEnumDefinition || dk == CE_K_GNUEnumDefinitionComma;
        size_t list_idx = leading ? 2 : 1;
        if (list_idx >= def->len) continue;
        const CeTree *list = def->children[list_idx];
        for (size_t i = 0; i < list->len; ++i) {
            const CeTree *item = list->children[i];
            if (item->len < 1) continue;
            CeEntity *en = ce_pointer_get(&a->sema->entity_of,item->children[0]);
            if (en && en->kind == CE_ENTITY_ENUMERATOR)
                ce_pointer_put(&a->enumerators,en,a->targets[t]);
        }
    }
}

static bool scope_matches_path(const char *scope, const char *path) {
    if (!scope) return true;
    if (!path) return false;
    if (!strcmp(scope,path)) return true;
    size_t slen = strlen(scope), plen = strlen(path);
    if (plen > slen && path[plen-slen-1] == '/' && !strcmp(path+plen-slen,scope)) return true;
    return false;
}

static bool load_allowlist(const char *path, AllowEntry **out_entries, size_t *out_len, CeError *error) {
    CeArena tmp = {0}; CeText text = {0};
    if (!ce_read_file(&tmp,path,&text,error)) { ce_arena_free(&tmp); return false; }
    AllowEntry *entries = NULL; size_t len = 0;
    size_t line_no = 0, pos = 0;
    bool ok = true;
    while (pos < text.len && ok) {
        ++line_no;
        size_t start = pos;
        while (pos < text.len && text.data[pos] != '\n') ++pos;
        size_t end = pos;
        if (pos < text.len && text.data[pos] == '\n') ++pos;
        if (end > start && text.data[end-1] == '\r') --end;
        while (start < end && isspace((unsigned char)text.data[start])) ++start;
        if (start == end || text.data[start] == '#') continue;
        /* Strip trailing inline comment */
        for (size_t i = start; i < end; ++i)
            if (text.data[i] == '#') { end = i; break; }
        while (end > start && isspace((unsigned char)text.data[end-1])) --end;
        if (start == end) continue;

        /* Format: [FILE:]FUNC COUNT */
        size_t tok1_end = start;
        while (tok1_end < end && !isspace((unsigned char)text.data[tok1_end])) ++tok1_end;
        size_t tok2_start = tok1_end;
        while (tok2_start < end && isspace((unsigned char)text.data[tok2_start])) ++tok2_start;
        size_t tok2_end = tok2_start;
        while (tok2_end < end && !isspace((unsigned char)text.data[tok2_end])) ++tok2_end;
        if (tok1_end == start || tok2_start == end || tok2_end != end) {
            ok = ce_error(error,start,"allowlist line %zu: expected [FILE:]FUNCTION COUNT",line_no);
            break;
        }
        char numbuf[32];
        size_t nlen = tok2_end - tok2_start;
        if (nlen == 0 || nlen >= sizeof(numbuf)) {
            ok = ce_error(error,tok2_start,"allowlist line %zu: invalid count",line_no);
            break;
        }
        bool digits = true;
        for (size_t i = 0; i < nlen; ++i) {
            numbuf[i] = (char)text.data[tok2_start+i];
            if (!isdigit((unsigned char)numbuf[i])) digits = false;
        }
        numbuf[nlen] = '\0';
        errno = 0;
        unsigned long long val = digits ? strtoull(numbuf,NULL,10) : 0;
        if (!digits || errno == ERANGE || val > SIZE_MAX) {
            ok = ce_error(error,tok2_start,"allowlist line %zu: count must be a non-negative integer",line_no);
            break;
        }
        /* Split optional FILE:FUNC on last ':' */
        const unsigned char *t1 = text.data + start;
        size_t t1len = tok1_end - start;
        const unsigned char *colon = NULL;
        for (size_t i = t1len; i > 0; --i)
            if (t1[i-1] == ':') { colon = t1 + (i-1); break; }
        char *scope = NULL, *func = NULL;
        if (colon) {
            size_t slen = (size_t)(colon - t1);
            size_t flen = t1len - slen - 1;
            if (!slen || !flen) {
                ok = ce_error(error,start,"allowlist line %zu: empty file or function in FILE:FUNCTION",line_no);
                break;
            }
            scope = malloc(slen+1); func = malloc(flen+1);
            if (!scope || !func) { free(scope); free(func); ok = ce_error(error,0,"out of memory"); break; }
            memcpy(scope,t1,slen); scope[slen] = '\0';
            memcpy(func,colon+1,flen); func[flen] = '\0';
        } else {
            func = malloc(t1len+1);
            if (!func) { ok = ce_error(error,0,"out of memory"); break; }
            memcpy(func,t1,t1len); func[t1len] = '\0';
        }
        for (size_t i = 0; i < len; ++i) {
            bool same_scope = (!scope && !entries[i].scope) ||
                              (scope && entries[i].scope && !strcmp(scope,entries[i].scope));
            if (same_scope && !strcmp(func,entries[i].function)) {
                free(scope); free(func);
                ok = ce_error(error,start,"allowlist line %zu: duplicate entry",line_no);
                break;
            }
        }
        if (!ok) break;
        entries = ce_resize(entries,len+1,sizeof(*entries));
        entries[len++] = (AllowEntry){.scope=scope,.function=func,.allowed=(size_t)val,.line=line_no};
    }
    ce_arena_free(&tmp);
    if (!ok) {
        for (size_t i = 0; i < len; ++i) { free(entries[i].scope); free(entries[i].function); }
        free(entries);
        return false;
    }
    *out_entries = entries; *out_len = len;
    return true;
}

static void free_allowlist(AllowEntry *entries, size_t len) {
    for (size_t i = 0; i < len; ++i) { free(entries[i].scope); free(entries[i].function); }
    free(entries);
}

static void print_site(FILE *out, const EnumSite *s, bool show_enclosing, bool show_branch) {
    fputs("  (site ",out);
    fputs(s->kind,out);
    fputc(' ',out);
    ce_quote(out,s->enumerator);
    if (show_enclosing) {
        fputs(" (fn ",out);
        ce_quote(out,s->function);
        fputc(')',out);
    }
    if (show_branch) {
        fputs(" (context ",out);
        fputs(s->context,out);
        fputc(')',out);
    }
    fputs(" (at ",out);
    ce_quote(out,lit(s->file));
    fprintf(out," %u)",s->line);
    if (s->macro.len) {
        fputs(" (macro ",out);
        ce_quote(out,s->macro);
        fputc(')',out);
    }
    fputs(")\n",out);
}

static void usage(void) {
    fputs("usage: cesta enum-use (--enum NAME | --forbid-enum-compare NAME)\n"
          "                      [--enclosing] [--branch-context] [--allowlist FILE] [--ratchet]\n"
          "                      [--include-headers] [--require-enum] [--quiet]\n"
          "                      [--std=c11|gnu11] [--dialect=gcc|clang] [--abi=ABI]\n"
          "                      (PREPROCESSED-C | --cc COMPILER COMPILER-FLAGS SOURCE)\n",stderr);
}

int ce_enum_use_command(int argc, char **argv) {
    const char *enum_name = NULL, *forbid_name = NULL, *allowlist_path = NULL;
    bool show_enclosing = false, show_branch = false, ratchet = false;
    bool include_headers = false, require_enum = false, quiet = false;
    bool gnu = true, clang = false, dialect_given = false;
    const CeAbi *abi = &ce_abi_x86_64_sysv;
    const char *path = NULL;
    int compiler_at = -1;

    for (int i = 2; i < argc; ++i) {
        if (!strcmp(argv[i],"--cc")) { compiler_at = i; break; }
        if (!strcmp(argv[i],"--enum") && i+1 < argc) enum_name = argv[++i];
        else if (!strcmp(argv[i],"--forbid-enum-compare") && i+1 < argc) forbid_name = argv[++i];
        else if (!strcmp(argv[i],"--allowlist") && i+1 < argc) allowlist_path = argv[++i];
        else if (!strcmp(argv[i],"--enclosing")) show_enclosing = true;
        else if (!strcmp(argv[i],"--branch-context")) show_branch = true;
        else if (!strcmp(argv[i],"--ratchet")) ratchet = true;
        else if (!strcmp(argv[i],"--include-headers")) include_headers = true;
        else if (!strcmp(argv[i],"--require-enum")) require_enum = true;
        else if (!strcmp(argv[i],"--quiet")) quiet = true;
        else if (!strcmp(argv[i],"--std=c11")) gnu = false;
        else if (!strcmp(argv[i],"--std=gnu11")) gnu = true;
        else if (!strcmp(argv[i],"--dialect=clang")) { clang = true; dialect_given = true; }
        else if (!strcmp(argv[i],"--dialect=gcc")) { clang = false; dialect_given = true; }
        else if (!strncmp(argv[i],"--abi=",6)) {
            if (!(abi = ce_abi_named(argv[i]+6))) {
                fprintf(stderr,"cesta enum-use: unknown ABI %s\n",argv[i]+6); return 2;
            }
        }
        else if (!path && argv[i][0] != '-') path = argv[i];
        else { fprintf(stderr,"cesta enum-use: unknown argument %s\n",argv[i]); usage(); return 2; }
    }
    if (enum_name && forbid_name && strcmp(enum_name,forbid_name)) {
        fputs("cesta enum-use: --enum and --forbid-enum-compare must name the same enum\n",stderr);
        return 2;
    }
    const char *target_name = forbid_name ? forbid_name : enum_name;
    if (!target_name) { usage(); return 2; }
    if (ratchet && !allowlist_path) {
        fputs("cesta enum-use: --ratchet requires --allowlist FILE\n",stderr); return 2;
    }
    if ((allowlist_path || ratchet) && !forbid_name) {
        fputs("cesta enum-use: --allowlist/--ratchet require --forbid-enum-compare NAME\n",stderr); return 2;
    }

    CeArena arena = {0}; CeGrammar g = {0}; CeError error = {{0},0};
    CeTokens tokens = {0}; CeForest forest = {.root=-1}; CeDFA dfa = {0}; CeLR lr = {0};
    CeText source = {NULL,0}; CeSema sema = {0}; bool sema_ready = false;
    CePPResult preprocessed = {0}; bool have_pp = false;
    AllowEntry *allow = NULL; size_t nallow = 0;
    Audit audit = {0};
    FnCount *counts = NULL; size_t ncounts = 0;
    int result = 1;

    if (allowlist_path && !load_allowlist(allowlist_path,&allow,&nallow,&error)) {
        fprintf(stderr,"cesta enum-use: %s: %s\n",allowlist_path,error.message);
        goto done;
    }
    if (compiler_at >= 0) {
        for (int i = compiler_at+2; i < argc; ++i) {
            if (!strncmp(argv[i],"-std=",5)) gnu = !(argv[i][5] == 'c' || !strncmp(argv[i]+5,"iso",3));
            if (argv[i][0] != '-' &&
                (i == compiler_at+1 || (strcmp(argv[i-1],"-I") && strcmp(argv[i-1],"-isystem") &&
                                        strcmp(argv[i-1],"-include") && strcmp(argv[i-1],"-D") && strcmp(argv[i-1],"-U"))))
                path = argv[i];
        }
        if (!ce_pp_run(ce_builtin_CPPGNUGrammar(),argc-compiler_at,argv+compiler_at,false,&preprocessed,&error)) {
            fprintf(stderr,"cesta enum-use: preprocessing: %s\n",error.message);
            goto done;
        }
        have_pp = true;
        if (!dialect_given) clang = preprocessed.clang;
        source = preprocessed.text;
    }
    if (!path) { usage(); result = 2; goto done; }

    CeTree *tree = NULL;
    if (!ce_builtin_dialect(&g,gnu,clang,&error) || (!have_pp && !ce_read_file(&arena,path,&source,&error)) ||
        !ce_dfa_prepare(&g,&dfa,&error) || !ce_lr_prepare(&g,g.entries[0],&lr,&error) ||
        !ce_dfa_lex(&g,&dfa,source,&tokens,&error) || !ce_lr_parse(&g,&lr,&tokens,&forest,&error) ||
        !ce_tree_from_forest(&g,&forest,&tokens,&arena,&tree,&error)) goto done;
    if (!ce_sema_init(&sema,&g,source,&error)) goto done;
    sema.clang = clang; sema.abi = abi;
    sema_ready = true;
    if (!ce_bind(&sema,tree,&error) || !ce_sema_extents(&sema,tree,&tokens,&error) ||
        !ce_elaborate(&sema,tree,&error)) goto done;

    audit.sema = &sema;
    audit.pp = have_pp ? &preprocessed : NULL;
    audit.source = source;
    audit.main_source = path;
    audit.include_headers = include_headers;
    audit.have_pp = have_pp;
    audit.current_fn = lit("<file-scope>");
    audit.branch_ctx = "expr";

    collect_enum_targets(&audit,target_name);
    if (require_enum && !audit.ntargets) {
        fprintf(stderr,"cesta enum-use: enum %s is not declared in %s\n",target_name,path);
        goto done;
    }
    if (audit.ntargets) walk(&audit,tree);

    size_t total_compares = 0;
    for (size_t i = 0; i < audit.nsites; ++i)
        if (audit.sites[i].is_compare) ++total_compares;

    if (!quiet) {
        fprintf(stdout,"(cesta-enum-use/1 %s (file ",target_name);
        ce_quote(stdout,lit(path));
        fprintf(stdout,") (declared %s) (sites %zu) (comparisons %zu)\n",
                audit.ntargets ? "true" : "false",audit.nsites,total_compares);
        for (size_t i = 0; i < audit.nsites; ++i)
            print_site(stdout,&audit.sites[i],show_enclosing || forbid_name != NULL,show_branch);
        fputs(")\n",stdout);
    }

    if (forbid_name) {
        for (size_t i = 0; i < audit.nsites; ++i) {
            if (!audit.sites[i].is_compare) continue;
            size_t j = 0;
            while (j < ncounts && !ce_equal(counts[j].function,audit.sites[i].function)) ++j;
            if (j == ncounts) {
                counts = ce_resize(counts,ncounts+1,sizeof(*counts));
                counts[ncounts++] = (FnCount){
                    .function=audit.sites[i].function,
                    .count=1,
                    .first_file=audit.sites[i].file,
                    .first_line=audit.sites[i].line
                };
            } else ++counts[j].count;
        }
        bool failed = false;
        for (size_t i = 0; i < ncounts; ++i) {
            /* Specific FILE:FUNC entry overrides unscoped FUNC entry. */
            const AllowEntry *matched = NULL;
            for (size_t k = 0; k < nallow; ++k) {
                if (!ce_is(counts[i].function,allow[k].function)) continue;
                if (allow[k].scope) {
                    if (scope_matches_path(allow[k].scope,counts[i].first_file) ||
                        scope_matches_path(allow[k].scope,path)) {
                        matched = &allow[k]; break;
                    }
                } else if (!matched) matched = &allow[k];
            }
            size_t allowed = matched ? matched->allowed : 0;
            if (counts[i].count > allowed) {
                fprintf(stderr,"%s:%u: forbidden %s comparison in %.*s: found %zu, allowed %zu\n",
                        counts[i].first_file,counts[i].first_line,forbid_name,
                        (int)counts[i].function.len,counts[i].function.data,
                        counts[i].count,allowed);
                failed = true;
            }
        }
        if (ratchet) {
            for (size_t k = 0; k < nallow; ++k) {
                if (!scope_matches_path(allow[k].scope,path)) continue;
                size_t actual = 0;
                for (size_t i = 0; i < ncounts; ++i)
                    if (ce_is(counts[i].function,allow[k].function)) { actual = counts[i].count; break; }
                if (actual < allow[k].allowed) {
                    fprintf(stderr,"%s:%zu: ratchet: %s in %s has %zu %s comparisons (< allowed %zu); tighten allowlist\n",
                            allowlist_path,allow[k].line,allow[k].function,path,actual,forbid_name,allow[k].allowed);
                    failed = true;
                }
            }
        }
        if (failed) { result = 1; goto done; }
    }

    result = ferror(stdout) ? 1 : 0;
done:
    if (result && error.message[0] && !(have_pp && ce_pp_diagnostic(stderr,&preprocessed,&error))) {
        fprintf(stderr,"%s:%u: %s\n",path ? path : "<input>",offset_line(source,error.offset),error.message);
    }
    free(counts);
    free(audit.targets);
    free(audit.sites);
    ce_pointer_map_free(&audit.enumerators);
    ce_pointer_map_free(&audit.consumed);
    free_allowlist(allow,nallow);
    if (sema_ready) ce_sema_free(&sema);
    if (have_pp) ce_pp_result_free(&preprocessed);
    ce_lr_free(&lr); ce_dfa_free(&dfa); ce_forest_free(&forest); ce_tokens_free(&tokens);
    ce_grammar_free(&g); ce_arena_free(&arena);
    return result;
}
