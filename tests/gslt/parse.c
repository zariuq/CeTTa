/* This client links the GSLT reader without a CeTTa runtime. */
#include "parse.h"
#include "lowering.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(test) do { if (!(test)) { fprintf(stderr,"failed at line %d: %s\n",__LINE__,#test); exit(1); } } while (0)

static const CeTree *find_label(const CeGrammar *grammar, const CeTree *tree, const char *label) {
    if (ce_tree_label(grammar,tree,label)) return tree;
    for (size_t i = 0; i < tree->len; ++i) {
        const CeTree *found = find_label(grammar,tree->children[i],label);
        if (found) return found;
    }
    return NULL;
}

static void name_cases(CeGrammar *grammar) {
    const char *accepted[] = {
        "_", "Module", "Theory", "Types", "Moduleα", "α", "À", "Ö", "Ø", "ö", "ø", "ſ",
        "Α", "Ο", "Ρ", "Τ", "Ω", "κ", "μ", "Χ′", "x₀", "xᵢ", "𝒜", "𝖟",
        "ἀ", "῾", "℀", "⅏", "nⱼ"
    };
    const char *refused[] = {
        "9x", "×", "÷", "ƀ", "Π", "Σ", "λ", "′x", "₀k", "xλ", "x?",
        "𝒛", "𝖠", "ỿ", "⅐", "nⱽ"
    };
    for (unsigned pass = 0; pass < 2; ++pass) {
        const char **names = pass ? refused : accepted;
        size_t count = pass ? sizeof(refused)/sizeof(*refused) : sizeof(accepted)/sizeof(*accepted);
        for (size_t i = 0; i < count; ++i) {
            CeArena arena = {0};
            CeError error = {0};
            CeTree *tree = NULL;
            char *text = ce_format(&arena,"Module %s { Theory Test() { Types { A; } } theory Test() }",names[i]);
            bool ok = cetta_gslt_parse(grammar,&arena,ce_cstr(&arena,text),&tree,&error);
            if (ok != !pass) fprintf(stderr,"name %s at %zu: %s\n",names[i],error.offset,error.message);
            CHECK(ok == !pass);
            if (ok) CHECK(tree->len == 4 && ce_is(tree->children[1]->spelling,names[i]));
            else CHECK(!tree && error.message[0]);
            ce_arena_free(&arena);
        }
    }
}

/* The packed chart for independent declarations should scale with
 * their number. Check source order and offsets before comparing sizes. */
static size_t declaration_list(CeGrammar *g, size_t count) {
    CeArena a={0};
    CeError e={0};
    size_t space=80+32*count;
    char *text=ce_alloc(&a,space);
    size_t n=(size_t)snprintf(text,space,"Module Many { Theory T { Types { A; } Terms { ");
    size_t *at=ce_alloc(&a,count*sizeof(*at));
    for (size_t i=0;i<count;++i) {
        at[i]=n;
        n+=(size_t)snprintf(text+n,space-n,"C%zu . |- : A; ",i);
        CHECK(n<space);
    }
    n+=(size_t)snprintf(text+n,space-n,"} } theory T }");
    CHECK(n<space);
    CeTokens tokens={0};
    CeForest forest={.root=-1};
    CeTree *tree=NULL;
    CHECK(ce_lex(g,(CeText){(unsigned char *)text,n},&tokens,&e));
    CHECK(cetta_gslt_forest(g,&tokens,NULL,&forest,&e));
    CHECK(ce_forest_count(&forest,2)==1);
    CHECK(ce_tree_from_forest(g,&forest,&tokens,&a,&tree,&e));
    const CeTree *block=find_label(g,tree,"BTerms");
    CHECK(block && block->children[0]->len==count);
    for (size_t i=0;i<count;++i) {
        const CeTree *row=block->children[0]->children[i];
        CHECK(row->offset==at[i] && ce_is(row->children[0]->spelling,ce_format(&a,"C%zu",i)));
    }
    size_t size=forest.len;
    ce_forest_free(&forest);
    ce_tokens_free(&tokens);
    ce_arena_free(&a);
    return size;
}

static void quoted_cases(CeGrammar *grammar) {
    const struct { const char *input, *decoded; } cases[] = {
        {"\"a/b\"", "a/b"}, {"\"a\\\\b\"", "a\\b"}, {"\"a\\\"b\"", "a\"b"},
        {"\"a\\'b\"", "a'b"}, {"\"a\\nb\"", "a\nb"}, {"\"a\\tb\"", "a\tb"},
        {"\"a\\rb\"", "a\rb"}, {"\"a\\fb\"", "a\fb"}, {"\"λ\"", "λ"},
        {"'λ'", "λ"}, {"'\\n'", "\n"}, {"'\\''", "'"}, {"'\\\\'", "\\"},
        {"\"a\\/b\"", NULL}, {"\"\\q\"", NULL}, {"\"\\b\"", NULL}, {"\"\\x41\"", NULL},
        {"\"line\nbreak\"", NULL}, {"'ab'", NULL}, {"''", NULL}, {"'\\\"'", NULL}
    };
    for (size_t i = 0; i < sizeof(cases)/sizeof(*cases); ++i) {
        CeArena arena = {0};
        CeError error = {0};
        CeTree *tree = NULL;
        const char *source = ce_format(&arena,
            "Module M { Theory T() { Terms { token Test %s; } } theory T() }",cases[i].input);
        bool ok = cetta_gslt_parse(grammar,&arena,ce_cstr(&arena,source),&tree,&error);
        CHECK(ok == (cases[i].decoded != NULL));
        if (ok) {
            const CeTree *item = find_label(grammar,tree,*cases[i].input == '\'' ? "RegChar" : "RegString");
            CHECK(item && item->len == 1);
            CeText raw = item->children[0]->spelling, decoded = {0};
            size_t pos = 0;
            CHECK(ce_is(raw,cases[i].input));
            CHECK(ce_quoted_value(&arena,raw,&pos,&decoded,&error) && pos == raw.len);
            CHECK(ce_is(decoded,cases[i].decoded));
        } else CHECK(!tree && error.message[0]);
        ce_arena_free(&arena);
    }
}

int main(void) {
    CeArena grammar_storage = {0}, arena = {0};
    CeError error = {0};
    CeGrammar g = {0};
    CeTree *tree = NULL;
    CeText text = {0};
    CHECK(ce_read_file(&arena,"langdef/parsers/module_v1.cf",&text,&error));
    CHECK(cetta_gslt_current(text));
    text.data[0] ^= 1;
    CHECK(!cetta_gslt_current(text));
    text.data[0] ^= 1;
    CHECK(!cetta_gslt_current((CeText){text.data,text.len-1}));
    CHECK(!cetta_gslt_current((CeText){NULL,text.len}));
    CHECK(cetta_gslt_grammar(&g,&grammar_storage,&error));
    name_cases(&g);
    quoted_cases(&g);
    CHECK(declaration_list(&g,512)<5*declaration_list(&g,128));

    /* A surrogate in a quoted name, an overlong sequence in trivia,
     * a value above U+10FFFF and a truncated scalar all fail at ingress. */
    const char *invalid[] = {
        "Module M { Theory T { Rewrites { {- \xc0\x80 -} R: X ~> Y; } } }",
        "Module M { Theory T { Rewrites { {- \xf0\x9f -} R: X ~> Y; } } }",
        "Module M { Theory T() { Terms { «a\xed\xa0\x80z» . |- : A; } } }",
        "-- \xc0\xaf\nModule M { }", "/- \xf4\x90\x80\x80 -/ Module M { }", "Module M { } -- \xf0\x9f"
    };
    for (size_t i = 0; i < sizeof(invalid)/sizeof(*invalid); ++i) {
        text = ce_cstr(&arena,invalid[i]);
        CHECK(!cetta_gslt_parse(&g,&arena,text,&tree,&error) && !tree);
        CHECK(strstr(error.message,"UTF-8") && error.offset < text.len && text.data[error.offset] >= 128);
    }

    const char embedded_zero[] = "Module M { Theory T { Rewrites { {- \0 -} R: X ~> Y; } } }";
    text = (CeText){(unsigned char *)embedded_zero,sizeof(embedded_zero)-1};
    CHECK(!cetta_gslt_parse(&g,&arena,text,&tree,&error) && !tree);

    /* A parsed tree owns its spellings even when the caller supplied a
     * temporary source. Contextual words can also name guest sorts. */
    text = ce_cstr(&arena,
        "Module Module { Theory T { Types { Terms; } Terms { C . Terms ::= \"x\"; }"
        " Rewrites { R, S: (C) ~> (C); } Judgments { can(Terms) -> (Terms); } } theory T }");
    CHECK(cetta_gslt_parse(&g,&arena,text,&tree,&error));
    memset(text.data,0,text.len);
    CHECK(ce_tree_label(&g,tree,"MFile") && ce_is(tree->children[1]->spelling,"Module"));
    const char *labels[] = {"MClosed","TRule","JPlain","JSort","CName"};
    for (size_t i = 0; i < sizeof(labels)/sizeof(*labels); ++i) CHECK(find_label(&g,tree,labels[i]));

    /* Reading a source never attempts to resolve its imports. */
    text = ce_cstr(&arena,"/- header -/ import \"missing.module\" as M Module N {"
                         " Theory T() { Types { A; } Terms { «aλ.ϕ» . |- : A; } } theory T() }");
    CHECK(cetta_gslt_parse(&g,&arena,text,&tree,&error));
    CHECK(find_label(&g,tree,"TDeclQuoted"));

    text = ce_cstr(&arena,"Module M { Theory T() { Rewrites { R: (F \"A\" (B)) ~> x; } } theory T() }");
    CeTokens tokens = {0};
    CeForest forest = {.root=-1};
    CHECK(ce_lex(&g,text,&tokens,&error));
    CHECK(cetta_gslt_forest(&g,&tokens,NULL,&forest,&error));
    CHECK(ce_forest_count(&forest,3) == 2);
    ce_forest_free(&forest);
    ce_tokens_free(&tokens);
    CHECK(!cetta_gslt_parse(&g,&arena,text,&tree,&error) && !tree);
    CHECK(strstr(error.message,"ambiguity"));

    /* A family entry starts with two identifiers. Once the keyword
     * theory was legal, a subsequent brace cannot turn it into a name. */
    text = ce_cstr(&arena,"Module M { theory X {} }");
    CHECK(!cetta_gslt_parse(&g,&arena,text,&tree,&error) && !tree);
    text = ce_cstr(&arena,"Module M { Theory T() { Types { A; } } theory T() } tail");
    CHECK(!cetta_gslt_parse(&g,&arena,text,&tree,&error) && !tree);
    CHECK(error.offset == text.len-4);
    CHECK(!cetta_gslt_parse(&g,&arena,(CeText){NULL,1},&tree,&error) && !tree);
    CHECK(ce_read_file(&arena,"langdef/relay/Dependent.module",&text,&error));
    CHECK(cetta_gslt_parse(&g,&arena,text,&tree,&error) && ce_tree_label(&g,tree,"MFile"));
    GsltProgram program={0};
    CHECK(cetta_gslt_declared_program(&g,&arena,tree,"Core",&program));
    CHECK(program.rules && !program.frames && strstr(program.text,"(infer "));
    CHECK(!cetta_gslt_declared_program(&g,&arena,tree,"Unknown",&program));
    CHECK(ce_read_file(&arena,"tests/tcalc/modules/oslf/PiParallel.module",&text,&error));
    CHECK(cetta_gslt_parse(&g,&arena,text,&tree,&error));
    CHECK(cetta_gslt_declared_program(&g,&arena,tree,"",&program));
    CHECK(program.rules==1 && program.frames==4);
    CHECK(strstr(program.text,"(at \"Proc\" ") && strstr(program.text,"(at (HashBag \"Proc\") "));
    CHECK(strstr(program.text,"(context (HashBag \"Name\") each)"));

    /* A conversion declaration remains a law. Its steps, binder scope,
     * member quantifier and open relation are genuine side conditions. */
    CHECK(ce_read_file(&arena,"tests/tcalc/guarded_equations.module",&text,&error));
    CHECK(cetta_gslt_parse(&g,&arena,text,&tree,&error));
    CHECK(cetta_gslt_declared_program(&g,&arena,tree,"GuardedEquations",&program));
    CHECK(program.rules==6 && !program.frames);
    CHECK(strstr(program.text,"(equation \"Disclose\"") && !strstr(program.text,"(rewrite \"Disclose\""));
    CHECK(strstr(program.text,"(scope (sorts \"Term\")") && strstr(program.text,"(each (HashSet \"Term\")"));
    CHECK(strstr(program.text,"(relation \"Permitted\" (sorts \"Term\") $x)"));
    CHECK(ce_read_file(&arena,"tests/tcalc/modules/names/AbsentBelow.module",&text,&error));
    CHECK(cetta_gslt_parse(&g,&arena,text,&tree,&error));
    CHECK(cetta_gslt_declared_program(&g,&arena,tree,"Law",&program));
    CHECK(!program.rules && !program.frames);
    CHECK(strstr(program.text,"(when (inhabited (HashBag \"Term\") $xs) (each "));
    CHECK(ce_read_file(&arena,"tests/tcalc/modules/gslt/Rho.module",&text,&error));
    CHECK(cetta_gslt_parse(&g,&arena,text,&tree,&error));
    CHECK(cetta_gslt_declared_program(&g,&arena,tree,"RhoCalc",&program));
    CHECK(program.rules==1 && program.frames==3);
    CHECK(strstr(program.text,"(equation \"QuoteDrop\" (\"NQuote\" (\"PDrop\" $N)) = $N)"));
    /* A named theory and a nested application share their declared
     * program, even though its imports live exclusively in memory. */
    CHECK(ce_read_file(&arena,"examples/oslf/Consensus.module",&text,&error));
    CHECK(cetta_gslt_parse(&g,&arena,text,&tree,&error));
    CeText imported;
    CHECK(ce_read_file(&arena,"examples/oslf/Quorums.module",&imported,&error));
    CettaGsltSource pages[]={
        {"app/Claims.module",(const char *)text.data,text.len},
        {"app/models/../Quorums.module",(const char *)imported.data,imported.len}
    };
    const char *tests="Tests(Q.Family(Q.Membership()))";
    CHECK(!cetta_gslt_declared_program(&g,&arena,tree,tests,&program));
    CettaGsltLibrary local={0};
    CHECK(!cetta_gslt_declared_sources(&g,&arena,tree,pages,1,local,tests,&program));
    CHECK(cetta_gslt_declared_sources(&g,&arena,tree,pages,2,local,tests,&program));
    CHECK(program.rules==11 && !program.frames);
    CHECK(strstr(program.text,"(sorts (HashSet \"Voter\") \"Voter\")"));
    const char *declared=program.text;
    CHECK(cetta_gslt_declared_sources(&g,&arena,tree,pages,2,local,"Three",&program));
    CHECK(!strcmp(declared,program.text));
    const char *bad[]={"Tests","Tests()","Tests(Q.Family())","Tests(Unknown())",
        "Tests(Q.Membership(),Q.Membership())","Tests(Q.Membership()) trailing",
        "Tests(Q.Family(Q.Membership())","Tests(Q.Family(No.Such()))"};
    for (size_t i=0;i<sizeof(bad)/sizeof(*bad);++i)
        CHECK(!cetta_gslt_declared_sources(&g,&arena,tree,pages,2,local,bad[i],&program));
    const char *dirs[]={"missing","lib"};
    CettaGsltLibrary search={dirs,2};
    pages[1].name="lib/Quorums.module";
    CHECK(!cetta_gslt_declared_sources(&g,&arena,tree,pages,2,local,tests,&program));
    CHECK(cetta_gslt_declared_sources(&g,&arena,tree,pages,2,search,tests,&program));
    CHECK(!strcmp(declared,program.text));
    pages[1].name="app/Claims.module";
    CHECK(!cetta_gslt_declared_sources(&g,&arena,tree,pages,2,search,tests,&program));
    ce_grammar_free(&g);
    ce_arena_free(&grammar_storage);
    ce_arena_free(&arena);
    puts("(gslt-parser passed)");
    return 0;
}
