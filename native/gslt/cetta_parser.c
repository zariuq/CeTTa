/* The authored lexer owns the identifier alphabet, comments, decoded
 * payloads and source spans. Cesta supplies the packed ModuleFile syntax.
 * Project only a unique derivation through the admitted AST actions. */
#define _POSIX_C_SOURCE 200809L
#include "cetta_parser.h"
#include "parse.h"
#include "lowering.h"
#include "native/parser_token_ast_v1.h"

#include <stdlib.h>
#include <string.h>

static bool form(Atom *value, const char *name, uint32_t arity) {
    return value && value->kind == ATOM_EXPR && value->expr.len == arity+1 &&
           atom_is_symbol(value->expr.elems[0], name);
}

static bool same_text(CeText text, CettaLdTextV1 term) {
    return ce_equal(text, (CeText){term.bytes,term.len});
}

/* Cesta uses a left spine for nonempty separators and for the empty
 * terminator with an empty base. Both preserve element order. */
static bool left_list(const CeGrammar *g, const CeProduction *p) {
    return (p->len == 2 || (p->len == 3 && g->symbols[p->rhs[1]].kind == CE_LITERAL)) &&
           ce_is(p->label,"(:)") && p->rhs[0] == p->lhs &&
           g->symbols[p->lhs].list_element == p->rhs[p->len-1];
}

/* Never infer grammar identity just from a path, language name or entry.
 * Check each admitted production occurrence against its actual syntax. */
static bool corresponds(const CeGrammar *g, const CettaLanguageDefCoreV1 *language,
                        const CettaLdParserProfileV1 *profile) {
    if (!profile->tokens || profile->tokens->policy_kind != CETTA_BNFC_DOCUMENTED_V1 ||
        !same_text(g->symbols[g->entries[0]].name, profile->start_sort) ||
        language->term_len != g->nproductions) return false;
    for (size_t i = 0; i < g->nproductions; ++i) {
        const CeProduction *p = &g->productions[i];
        const CettaLdGrammarRuleV1 *row = &language->terms[i];
        if (p->internal || !same_text(p->label,row->label) ||
            !same_text(g->symbols[p->lhs].name,row->category)) return false;
        bool left = left_list(g,p);
        size_t next = 0, field = 0;
        for (size_t j = 0; j < row->syntax_pattern.len; ++j) {
            const CettaLdSyntaxItemV1 *item = &row->syntax_pattern.items[j];
            if (item->kind == CETTA_LD_SYNTAX_TERMINAL_V1 && !item->as.text.len) continue;
            if (next >= p->len) return false;
            const CeSymbol *s = &g->symbols[p->rhs[left ? p->len-1-next : next]];
            ++next;
            if (item->kind == CETTA_LD_SYNTAX_TERMINAL_V1) {
                if (s->kind != CE_LITERAL || !same_text(s->name,item->as.text)) return false;
            } else {
                if (s->kind == CE_LITERAL || s->erased || field >= row->param_len ||
                    item->kind != CETTA_LD_SYNTAX_NONTERMINAL_V1) return false;
                const CettaLdTermParamV1 *param = &row->params[field++];
                if (param->kind != CETTA_LD_PARAM_SIMPLE_V1 ||
                    param->type.kind != CETTA_LD_TYPE_BASE_V1 ||
                    !same_text(s->name,param->type.as.base)) return false;
            }
        }
        if (field != row->param_len || next != p->len) return false;
    }
    return true;
}

typedef struct {
    const CeGrammar *grammar;
    const CeForest *forest;
    Arena scratch;
    Atom **tokens, **values, **labels;
    int *fallback;
    uint32_t *ends;
    Atom *rule, *cons, *singleton;
} Projection;

static int symbol_for(const CeGrammar *g, const CettaParserTokenProfileV1 *profile,
                      const PPNativeV1ForestExtension *extension, uint32_t terminal, CeText raw) {
    Atom *tag = NULL;
    for (size_t i = 0; i < extension->terminal_len; ++i) {
        if (extension->terminals[i].terminal_id != terminal) continue;
        Atom *identity = extension->terminals[i].identity;
        if (!form(identity,"pp-span-terminal",1)) return -1;
        tag = identity->expr.elems[1];
        break;
    }
    if (!tag) return -1;
    if (form(tag,"pp-keyword",1)) {
        for (size_t i = 0; i < g->nsymbols; ++i)
            if (g->symbols[i].kind == CE_LITERAL && ce_equal(g->symbols[i].name,raw)) return (int)i;
        return -1;
    }
    for (Atom *p = profile->declarations; form(p,"LCons",2); p = p->expr.elems[2]) {
        Atom *row = p->expr.elems[1];
        if (!form(row,"RegularTokenDeclV1",5) || !atom_eq(tag,row->expr.elems[2])) continue;
        Atom *name = row->expr.elems[1];
        if (name->kind != ATOM_GROUNDED || name->ground.gkind != GV_STRING) return -1;
        for (size_t i = 0; i < g->nsymbols; ++i)
            if (g->symbols[i].kind == CE_TOKEN && ce_is(g->symbols[i].name,name->ground.sval)) return (int)i;
    }
    return -1;
}

static bool token_chain(Projection *p, const CettaParserTokenProfileV1 *profile,
                        const CettaLdParserPackV1 *compiled, const CettaParserTokenScanV1 *scan,
                        const uint8_t *bytes, size_t length, CeTokens *out) {
    const PPNativeV1ForestExtension *ext = &compiled->token_bindings.extension;
    size_t n = scan->lattice.edge_len;
    if (!n || n >= SIZE_MAX/sizeof(CeToken) || scan->layout_inserted_len) return false;
    out->data = arena_alloc(&p->scratch,n*sizeof(*out->data));
    p->tokens = arena_alloc(&p->scratch,n*sizeof(*p->tokens));
    p->fallback = arena_alloc(&p->scratch,n*sizeof(*p->fallback));
    p->ends = arena_alloc(&p->scratch,(n+1)*sizeof(*p->ends));
    if (!out->data || !p->tokens || !p->fallback || !p->ends) return false;
    p->ends[0] = 0;
    for (size_t i = 0; i < n; ++i) {
        const CettaLpNativeUtf8LatticeEdge *e = &scan->edges[i];
        if (e->value_kind == CETTA_LP_NATIVE_UTF8_TERMINAL_VALUE_EOF) return i+1 == n;
        /* The two readings of a contextual word share an extent. The
         * scanner orders its edges by terminal ID, in either order. */
        const CettaLpNativeUtf8LatticeEdge *name = NULL;
        if (i+1 < n && scan->edges[i+1].scalar_left == e->scalar_left) {
            if (!scan->otherwise || scan->otherwise[i] == scan->otherwise[i+1]) return false;
            name = scan->otherwise[i] ? e : e+1;
            if (name == e) ++e;
            ++i;
            if (name->scalar_right != e->scalar_right ||
                name->value_kind != CETTA_LP_NATIVE_UTF8_TERMINAL_VALUE_WITNESS ||
                name->value >= scan->witness_len) return false;
        } else if (scan->otherwise && scan->otherwise[i]) return false;
        if (e->value_kind != CETTA_LP_NATIVE_UTF8_TERMINAL_VALUE_WITNESS ||
            e->value >= scan->witness_len || e->byte_left >= e->byte_right ||
            e->byte_right > length) return false;
        Atom *value = scan->witness_values[e->value];
        if (atom_is_symbol(value,"TokenLayoutV1")) continue;
        CeText raw = {(unsigned char *)bytes+e->byte_left,e->byte_right-e->byte_left};
        int symbol = symbol_for(p->grammar,profile,ext,e->terminal_id,raw);
        if (symbol < 0) return false;
        int fallback = -1;
        if (name) {
            fallback = symbol_for(p->grammar,profile,ext,name->terminal_id,raw);
            if (fallback < 0 || p->grammar->symbols[symbol].kind != CE_LITERAL ||
                p->grammar->symbols[fallback].kind != CE_TOKEN) return false;
            /* The primary literal is erased by the constructor. Only
             * its reading as a name supplies a retained token. */
            value = scan->witness_values[name->value];
        }
        out->data[out->len] = (CeToken){symbol,raw,e->byte_left};
        p->fallback[out->len] = fallback;
        p->tokens[out->len++] = value;
        /* A constructor includes the trivia before its first token. */
        p->ends[out->len] = e->scalar_right;
    }
    return false;
}

/* Rebuild a separated list from right to left, using each element's
 * original token interval. The projection then sees its usual cons cells. */
static Atom *list_value(Projection *p, int id) {
    const CeForestNode *nodes = p->forest->nodes;
    size_t end = nodes[id].end;
    Atom *tail = NULL;
    const CeProduction *top = &p->grammar->productions[nodes[id].alternatives[0].production];
    bool terminated = top->len == 2 && left_list(p->grammar,top);
    if (terminated) {
        Atom *at = atom_int(&p->scratch,p->ends[end]);
        Atom *args[] = {p->rule,atom_string(&p->scratch,"[]"),at,at};
        tail = atom_expr(&p->scratch,args,4);
        if (!tail) return NULL;
    }
    for (;;) {
        const CeForestNode *cell = &nodes[id];
        const CeProduction *prod = &p->grammar->productions[cell->alternatives[0].production];
        if (terminated && !prod->len && ce_is(prod->label,"[]")) return tail;
        bool base = prod->len == 1 && ce_is(prod->label,"(:[])");
        if (!base && !left_list(p->grammar,prod)) return NULL;
        CePacked last = nodes[cell->alternatives[0].left].alternatives[0];
        Atom *element = p->values[last.right];
        if (!element) return NULL;
        Atom *args[] = {p->rule,tail ? p->cons : p->singleton,
            atom_int(&p->scratch,p->ends[nodes[last.right].begin]),
            atom_int(&p->scratch,p->ends[end]),element,tail};
        tail = atom_expr(&p->scratch,args,tail ? 6 : 5);
        if (!tail || base) return tail;
        int prefix = terminated ? last.left : nodes[last.left].alternatives[0].left;
        id = nodes[prefix].alternatives[0].right;
    }
}

static Atom *rule_value(Projection *p, const CeForestNode *node) {
    const CeForestNode *nodes = p->forest->nodes;
    CePacked choice = node->alternatives[0];
    const CeProduction *prod = &p->grammar->productions[choice.production];
    Atom **args = arena_alloc(&p->scratch,(prod->len+4)*sizeof(*args));
    if (!args) return NULL;
    if (!p->labels[choice.production])
        p->labels[choice.production] = atom_string_n(&p->scratch,(char *)prod->label.data,prod->label.len);
    size_t first = prod->len+4;
    for (int id = choice.left; id >= 0; id = nodes[id].alternatives[0].left) {
        int child = nodes[id].alternatives[0].right;
        if (child < 0 || p->grammar->symbols[nodes[child].symbol].kind == CE_LITERAL) continue;
        if (!p->values[child]) p->values[child] = list_value(p,child);
        if (!p->values[child] || first == 4) return NULL;
        args[--first] = p->values[child];
    }
    first -= 4;
    args[first] = p->rule;
    args[first+1] = p->labels[choice.production];
    args[first+2] = atom_int(&p->scratch,p->ends[node->begin]);
    args[first+3] = atom_int(&p->scratch,p->ends[node->end]);
    return atom_expr(&p->scratch,args+first,(uint32_t)(prod->len+4-first));
}

/* The first packed edge at a Cesta node refers only to earlier nodes.
 * Check this order while marking the unique derivation, then fold those
 * nodes in order. Even long lists use no recursion on the C stack. */
static Atom *concrete_tree(Projection *p) {
    const CeForest *f = p->forest;
    size_t count = (size_t)f->root+1;
    if (count > SIZE_MAX/sizeof(*p->values)) return NULL;
    bool *needed = arena_alloc(&p->scratch,count*sizeof(*needed));
    p->values = arena_alloc(&p->scratch,count*sizeof(*p->values));
    p->labels = arena_alloc(&p->scratch,p->grammar->nproductions*sizeof(*p->labels));
    if (!needed || !p->values || !p->labels) return NULL;
    memset(needed,0,count*sizeof(*needed));
    memset(p->values,0,count*sizeof(*p->values));
    memset(p->labels,0,p->grammar->nproductions*sizeof(*p->labels));
    needed[f->root] = true;
    for (size_t i = count; i-- > 0;) if (needed[i]) {
        const CeForestNode *n = &f->nodes[i];
        if (!n->len) continue;
        if (n->len != 1) return NULL;
        CePacked edge = n->alternatives[0];
        if (edge.left >= (int)i || edge.right >= (int)i) return NULL;
        if (edge.left >= 0) needed[edge.left] = true;
        if (edge.right >= 0) needed[edge.right] = true;
    }
    p->rule = atom_symbol(&p->scratch,"CstRuleV1");
    p->cons = atom_string(&p->scratch,"(:)");
    p->singleton = atom_string(&p->scratch,"(:[])");
    for (size_t i = 0; i < count; ++i) if (needed[i]) {
        const CeForestNode *n = &f->nodes[i];
        if (n->kind != CE_FOREST_SYMBOL) continue;
        if (!n->len) p->values[i] = p->tokens[n->begin];
        else if (!left_list(p->grammar,&p->grammar->productions[n->alternatives[0].production])) {
            p->values[i] = rule_value(p,n);
            if (!p->values[i]) return NULL;
        }
    }
    return p->values[f->root];
}

static const char *module_string(const Atom *value) {
    return value && value->kind==ATOM_GROUNDED && value->ground.gkind==GV_STRING &&
        !memchr(value->ground.sval,0,value->ground.slen)?value->ground.sval:NULL;
}

/* Preserve the host's structured selection. A name can contribute
 * only an identifier path. The module grammar checks the complete
 * application before lookup, including imported argument names. */
static bool write_selection(FILE *out, Atom *term, size_t depth) {
    if (!term || depth>256) return false;
    bool application=term->kind==ATOM_EXPR;
    if (application && !term->expr.len) return false;
    const char *name=module_string(application?term->expr.elems[0]:term);
    if (!name || !*name || strpbrk(name," \t\r\n\v\f,(){}") || strstr(name,"--")) return false;
    fputs(name,out);
    if (application) {
        fputc('(',out);
        for (size_t i=1;i<term->expr.len;++i) {
            if (i!=1) fputc(',',out);
            if (!write_selection(out,term->expr.elems[i],depth+1)) return false;
        }
        fputc(')',out);
    }
    return !ferror(out);
}

static bool declared_view(CeGrammar *g, CeArena *storage, CeTree *root, Atom *view,
                          const uint8_t *bytes, size_t length, GsltProgram *program) {
    CettaGsltSource *sources=NULL;
    CettaGsltLibrary library={0};
    size_t count=0;
    if (form(view,"gslt:catalog",4)) {
        const char *name=module_string(view->expr.elems[2]);
        Atom *files=view->expr.elems[3];
        if (!name || !files || files->kind!=ATOM_EXPR || files->expr.len>=SIZE_MAX/sizeof(*sources))
            return false;
        count=files->expr.len+1;
        sources=ce_alloc(storage,count*sizeof(*sources));
        sources[0]=(CettaGsltSource){name,(const char *)bytes,length};
        for (size_t i=1;i<count;++i) {
            Atom *row=files->expr.elems[i-1];
            if (!row || row->kind!=ATOM_EXPR || row->expr.len!=2) return false;
            const char *file=module_string(row->expr.elems[0]);
            Atom *text=row->expr.elems[1];
            const char *body=module_string(text);
            if (!file || !body) return false;
            sources[i]=(CettaGsltSource){file,body,text->ground.slen};
        }
        Atom *dirs=view->expr.elems[4];
        if (!dirs || dirs->kind!=ATOM_EXPR || dirs->expr.len>SIZE_MAX/sizeof(const char *)) return false;
        if (dirs->expr.len) {
            const char **names=ce_alloc(storage,dirs->expr.len*sizeof(*names));
            for (size_t i=0;i<dirs->expr.len;++i)
                if (!(names[i]=module_string(dirs->expr.elems[i]))) return false;
            library=(CettaGsltLibrary){names,dirs->expr.len};
        }
        view=view->expr.elems[1];
    }
    const char *entry=module_string(view);
    if (entry) {
        if (strchr(entry,'(')) return false;
        return cetta_gslt_declared_sources(g,storage,root,sources,count,library,entry,program);
    }
    char *text=NULL;
    size_t n=0;
    FILE *out=open_memstream(&text,&n);
    if (!out) return false;
    bool ok=write_selection(out,view,0);
    if (fclose(out)) ok=false;
    if (ok) ok=cetta_gslt_declared_sources(g,storage,root,sources,count,library,text,program);
    free(text);
    return ok;
}

Atom *cetta_gslt_project(Arena *arena, const CettaLanguageDefCoreV1 *language,
    const CettaLdParserProfileV1 *profile, const CettaLdParserPackV1 *compiled,
    const CettaParserTokenScanV1 *scan, const uint8_t *bytes, size_t length,
    const Atom *authored, uint32_t depth, uint32_t work, CettaGsltProjection *view) {
    if (!authored || authored->kind != ATOM_GROUNDED || authored->ground.gkind != GV_STRING ||
        !cetta_gslt_current((CeText){(unsigned char *)authored->ground.sval,authored->ground.slen}))
        return NULL;
    CeGrammar g = {0};
    CeArena storage = {0};
    CeForest forest = {.root=-1};
    CeTokens tokens = {0};
    CeError error = {0};
    Projection p = {.grammar=&g,.forest=&forest};
    arena_init(&p.scratch);
    Atom *tree = NULL;
    if (cetta_gslt_grammar(&g,&storage,&error) && corresponds(&g,language,profile) &&
        token_chain(&p,profile->tokens,compiled,scan,bytes,length,&tokens) &&
        cetta_gslt_forest(&g,&tokens,p.fallback,&forest,&error) && ce_forest_count(&forest,2) == 1) {
        if (view->entry) {
            CeTree *root=NULL;
            GsltProgram program;
            if (ce_tree_from_forest(&g,&forest,&tokens,&storage,&root,&error) &&
                declared_view(&g,&storage,root,view->entry,bytes,length,&program) &&
                program.rules<=INT64_MAX && program.frames<=INT64_MAX) {
                Atom *items[]={atom_symbol(arena,"Declared"),atom_int(arena,(int64_t)program.rules),
                               atom_int(arena,(int64_t)program.frames),atom_string(arena,program.text)};
                tree=atom_expr(arena,items,4);
                view->declared=true;
            }
        }
        if (!tree) {
            Atom *value = concrete_tree(&p);
            if (value && !cetta_parser_token_ast_v1_project_owned(arena,profile->tokens,
                    &profile->start_sort,&scan->source.view,value,depth,work,&tree,NULL,0)) tree = NULL;
        }
    }
    ce_forest_free(&forest);
    ce_grammar_free(&g);
    ce_arena_free(&storage);
    arena_free(&p.scratch);
    return tree;
}
