/* Agreement, continuation and complexity controls over arbitrary byte
 * inputs. A failure reports the input and stops, including in release mode. */
#include "lexical.h"
#include "tisa_load.h"
#include "double.h"

#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

static CeText input;
static size_t questions, grants, splits;
static size_t parallel_parts;
static TisaProgram reference;
static void check(bool result, const char *why, int line) {
    if (result) return;
    fprintf(stderr,"lexical.c:%d: %s (%zu bytes)",line,why,input.len);
    for (size_t j=0;j<input.len && j<32;++j) fprintf(stderr," %02x",input.data[j]);
    fputc('\n',stderr);
    exit(1);
}
#define REQUIRE(expr) check((expr),#expr,__LINE__)
#define OK(expr) check((expr),err.message,__LINE__)

typedef struct {
    CeGrammar g;
    CeDFA bootstrap;
    CeLexPlan plan;
} Fixture;

static CeText text(const char *s) { return (CeText){(unsigned char *)s,strlen(s)}; }

static void prepare(Fixture *f, CeText syntax) {
    CeError err={{0},0};
    OK(ce_grammar_read(&f->g,syntax,&err));
    OK(ce_grammar_finish(&f->g,&err));
    OK(ce_dfa_prepare(&f->g,&f->bootstrap,&err));
    OK(ce_lex_plan(&f->g,&f->plan,&err));
}
static void release(Fixture *f) {
    ce_lex_plan_free(&f->plan);
    ce_dfa_free(&f->bootstrap);
    ce_grammar_free(&f->g);
    input=(CeText){0};
}

typedef struct { bool ok; CeTokens tokens; CeError error; } Answer;
static void compare(const Answer *a, Answer *b) {
    REQUIRE(b->ok==a->ok);
    if (!a->ok) {
        REQUIRE(!b->tokens.len && !b->tokens.data);
        if (b->error.offset!=a->error.offset || strcmp(b->error.message,a->error.message)) {
            fprintf(stderr,"expected %zu %s, received %zu %s\n",a->error.offset,
                    a->error.message,b->error.offset,b->error.message);
            REQUIRE(false);
        }
    }
    REQUIRE(a->tokens.len==b->tokens.len);
    for (size_t i=0;i<b->tokens.len;++i) {
        CeToken x=a->tokens.data[i], y=b->tokens.data[i];
        REQUIRE(y.symbol==x.symbol && y.offset==x.offset && y.text.len==x.text.len);
        REQUIRE(y.text.data==input.data+y.offset);
    }
    ce_tokens_free(&b->tokens);
}

/* No prefix is mistaken for a complete sequence. An interrupted scan
 * resumes with only the new grant and the previous machine state. */
static uint64_t machine(Fixture *f, const Answer *a, size_t cut, uint64_t grant, bool ref) {
    CeLexRun r={0};
    CeError err={{0},0};
    Answer got={0};
    OK(ce_lex_begin(&r,&f->plan,input,&err));
    r.reference=ref ? &reference.prog : NULL;
    bool closed=cut>input.len;
    for (;;) {
        uint64_t used=r.work;
        CeLexResult s=ce_lex_resume(&r,closed ? input.len : cut,closed,grant,&got.tokens,&got.error);
        REQUIRE(r.work>=used && r.work-used<=grant);
        if (s==CE_LEX_PAUSED || s==CE_LEX_OPEN) {
            REQUIRE(!got.tokens.data && !got.tokens.len);
            if (s==CE_LEX_PAUSED) {
                REQUIRE(r.work-used==grant);
                grant=UINT64_MAX-r.work;
                ++grants;
            } else {
                REQUIRE(!closed);
                closed=true;
                ++splits;
            }
        } else {
            if (s==CE_LEX_FAULT) fprintf(stderr,"fault: %s\n",got.error.message);
            REQUIRE(s==CE_LEX_COMPLETE || s==CE_LEX_BAD_BYTE || s==CE_LEX_OPEN_COMMENT);
            got.ok=s==CE_LEX_COMPLETE;
            break;
        }
    }
    uint64_t work=r.work;
    ce_lex_end(&r);
    compare(a,&got);
    return work;
}

static void probe(Fixture *f, CeText source, bool all) {
    input=source;
    Answer a={0}, b={0};
    a.ok=ce_lex(&f->g,input,&a.tokens,&a.error);
    b.ok=ce_dfa_lex(&f->g,&f->bootstrap,input,&b.tokens,&b.error);
    compare(&a,&b);
    uint64_t work=machine(f,&a,SIZE_MAX,UINT64_MAX,false);
    REQUIRE(work==machine(f,&a,SIZE_MAX,UINT64_MAX,true));
    if (all) {
        for (uint64_t t=0;t<=work;++t) {
            REQUIRE(machine(f,&a,SIZE_MAX,t,false)==work);
            REQUIRE(machine(f,&a,SIZE_MAX,t,true)==work);
        }
        for (size_t i=0;i<=input.len;++i) {
            uint64_t w=machine(f,&a,i,0,false);
            REQUIRE(machine(f,&a,i,1,true)==w);
        }
    }
    ce_tokens_free(&a.tokens);
    ++questions;
}

static size_t pieces(Fixture *f, CeText source, size_t requested) {
    input=source;
    Answer serial={0}, parallel={0};
    serial.ok=ce_lex(&f->g,input,&serial.tokens,&serial.error);
    size_t n=0;
    parallel.ok=ce_lex_parallel(&f->plan,input,requested,&n,&parallel.tokens,&parallel.error);
    compare(&serial,&parallel);
    ce_tokens_free(&serial.tokens);
    REQUIRE(n && n<=requested);
    parallel_parts+=n;
    return n;
}

static void boundaries(void) {
    Fixture f={0};
    prepare(&f,text("Name . S ::= Ident; W . S ::= \"==\"; "
                    "comment \"//\"; comment \"/*\" \"*/\"; comment \"/+<\" \">+/\";"));
    REQUIRE(pieces(&f,text("identifier"),4)==1);
    REQUIRE(pieces(&f,text("=="),2)==1);
    REQUIRE(pieces(&f,text("/*a b c d e f*/"),4)==1);
    REQUIRE(pieces(&f,text("//a b c d e f"),4)==1);
    const char *tests[]={"a == b c == d /* a b c */ z", "a // b c\nz //hi\nend",
                         "abc /* // hi\n */ y//ok", "a b @ c /+< not closed",
                         "a b /* unterminated @ y z", "a /+< x >+/ b == c", "x y == ! !"};
    for (size_t j=0;j<sizeof tests/sizeof *tests;++j)
        for (size_t n=2;n<=5;++n) pieces(&f,text(tests[j]),n);
    release(&f);
}

static void examples(void) {
    Fixture f={0};
    prepare(&f,text("If . S ::= \"if\"; Root . S ::= Ident Number; "
                    "token Number (digit+ ('.' digit+)?); comment \"//\"; comment \"/*\" \"*/\";"));
    const char chars[]="ifx01./* ";
    size_t n=1;
    unsigned char bytes[8];
    for (size_t len=0;len<=4;++len) {
        for (size_t i=0;i<n;++i) {
            size_t q=i;
            for (size_t j=0;j<len;++j) {
                bytes[j]=(unsigned char)chars[q%(sizeof(chars)-1)];
                q/=sizeof(chars)-1;
            }
            probe(&f,(CeText){bytes,len},len<=2);
        }
        n*=sizeof(chars)-1;
    }
    for (unsigned j=0;j<256;++j) {
        bytes[0]=(unsigned char)j;
        probe(&f,(CeText){bytes,1},true);
    }
    const char *strings[]={"if ifx 01.23","if/*/","//tail","if /* abc **/ //ok\n x",
        "if/**/x//bad?\n01.","if/*?*/!","  1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1"};
    for (size_t i=0;i<sizeof strings/sizeof *strings;++i) probe(&f,text(strings[i]),true);
    release(&f);

    prepare(&f,text("A . S ::= \"a\"; X . S ::= \"x\"; S . S ::= \"/\"; "
                    "comment \"//+\" \"aaab\"; comment \"//\"; comment \"<>\" \"abcabx\";"));
    probe(&f,text("a//+aaaaaabx"),true);
    probe(&f,text("a//+aa"),true);
    probe(&f,text("a//x\nx"),true);
    probe(&f,text("a<>abcabcabxa"),true);
    probe(&f,text("a/"),true);
    release(&f);
}

static int id(Fixture *f, const char *s) {
    for (size_t i=0;i<f->g.nsymbols;++i) if (ce_is(f->g.symbols[i].name,s)) return (int)i;
    REQUIRE(false);
    return -1;
}

static void spelling(void) {
    Fixture f={0};
    prepare(&f,text("Five . S ::= \"a\" \"b\" \"c\" \"d\" \"e\";"));
    int a=id(&f,"a"), b=id(&f,"b"), c=id(&f,"c"), d=id(&f,"d"), e=id(&f,"e");
    CeLexSpelling maps[]={{a,b},{b,c}};
    CeLexPair pairs[]={{c,d,b},{c,d,e},{e,e,c},{d,e,a}};
    f.g.nspellings=2; f.g.npairs=4;
    f.g.spellings=malloc(sizeof maps); f.g.pairs=malloc(sizeof pairs);
    memcpy(f.g.spellings,maps,sizeof maps); memcpy(f.g.pairs,pairs,sizeof pairs);
    ce_lex_plan_free(&f.plan);
    CeError err={{0},0};
    OK(ce_lex_plan(&f.g,&f.plan,&err));
    probe(&f,text("a d e"),true);
    REQUIRE(pieces(&f,text("a d e"),3)==1);
    CeTokens out={0};
    OK(ce_lex_full(&f.plan,input,&out,&err));
    REQUIRE(out.len==3 && out.data[0].symbol==c && out.data[1].symbol==e && out.data[2].symbol==a);
    ce_tokens_free(&out);
    release(&f);
}

static void alternatives(void) {
    Fixture f={0};
    prepare(&f,text("If . S ::= \"if\"; I . S ::= Id; J . S ::= Name; "
                    "token Id letter+; token Name letter+;"));
    input=text(" ifx");
    CeError err={{0},0};
    CeTokens out={0};
    OK(ce_lex_full(&f.plan,input,&out,&err));
    REQUIRE(out.len==1 && out.data[0].symbol==id(&f,"Id") && out.data[0].text.len==3);
    ce_tokens_free(&out);
    GsltChoices run={0};
    OK(gslt_choices_begin(&run,&f.plan.machine,input,1,&err));
    const GsltCandidate *choices=NULL;
    size_t len=0;
    for (unsigned j=0;j<50 && !run.complete;++j) {
        OK(gslt_choices_resume(&run,1,&choices,&len,&err));
        if (!run.complete) REQUIRE(!choices && !len);
    }
    REQUIRE(run.complete && len==3);
    REQUIRE(choices[0].tag==1 && choices[0].end==4 && choices[0].successor);
    REQUIRE(choices[1].tag==2 && choices[1].end==4 && !choices[1].successor);
    REQUIRE(choices[2].tag==0 && choices[2].end==3 && choices[2].successor);
    gslt_choices_end(&run);
    release(&f);
}

/* A keyword belongs to the language but is unavailable at the root.
 * The ordinary choice fails. The same grammar and unmodified parser
 * admit both a name and a pair along the surviving lexical edges. */
static void alternative_trees(void) {
    Fixture f={0};
    prepare(&f,text("entrypoints Expr; Keyword . Reserved ::= \"if\"; "
                    "Pair . Expr ::= \"i\" \"f\"; Identifier . Expr ::= Name; token Name letter+;"));
    CeError err={{0},0};
    CeArena a={0};
    CeLexicon labels={0};
    OK(gslt_ordered_lexicon(&a,&f.g,&labels,&err));
    input=text("if");
    CeForest forest={0};
    CeTokens single={0};
    int start=f.g.entries[0];
    OK(ce_lex_full(&f.plan,input,&single,&err));
    REQUIRE(single.len==1 && single.data[0].symbol==id(&f,"if"));
    REQUIRE(!ce_parse(&f.g,&single,start,&forest,&err));
    ce_forest_free(&forest);
    ce_tokens_free(&single);
    GsltChoices left={0}, right={0};
    const GsltCandidate *x=NULL, *y=NULL;
    size_t n=0, m=0;
    OK(gslt_choices_begin(&left,&f.plan.machine,input,0,&err));
    OK(gslt_choices_resume(&left,UINT64_MAX,&x,&n,&err));
    REQUIRE(n==3 && x[0].end==2 && x[1].end==2 && x[2].end==1);
    OK(gslt_choices_begin(&right,&f.plan.machine,input,x[2].end,&err));
    OK(gslt_choices_resume(&right,UINT64_MAX,&y,&m,&err));
    REQUIRE(m==2 && y[0].end==2);
    CeToken name={labels.rules[x[1].tag].symbol,input,0};
    CeToken pair[]={{labels.rules[x[2].tag].symbol,{input.data,1},0},
                    {labels.rules[y[0].tag].symbol,{input.data+1,1},1}};
    CeTokens paths[]={{&name,1},{pair,2}};
    const char *names[]={"Identifier","Pair"};
    for (size_t j=0;j<2;++j) {
        OK(ce_parse(&f.g,paths+j,start,&forest,&err));
        REQUIRE(ce_forest_count(&forest,2)==1);
        int k=forest.nodes[forest.root].alternatives[0].production;
        REQUIRE(k>=0 && ce_is(f.g.productions[k].label,names[j]));
        ce_forest_free(&forest);
    }
    gslt_choices_end(&left);
    gslt_choices_end(&right);
    ce_arena_free(&a);
    release(&f);
}

static void streaming(void) {
    Fixture f={0};
    prepare(&f,text("If . S ::= \"if\"; I . S ::= Ident; comment \"//\";"));
    CeError err={{0},0};
    CeLexRun run={0};
    CeTokens out={0};
    input=text("if ifx");
    OK(ce_lex_begin(&run,&f.plan,input,&err));
    REQUIRE(ce_lex_resume(&run,2,false,100,&out,&err)==CE_LEX_OPEN && !out.data);
    REQUIRE(ce_lex_resume(&run,2,true,100,&out,&err)==CE_LEX_COMPLETE);
    REQUIRE(out.len==1 && out.data[0].symbol==id(&f,"if") && out.data[0].text.len==2);
    ce_tokens_free(&out);
    ce_lex_end(&run);

    /* Each grant can interrupt the same token again. Closing or growing
       the buffer cannot change the owner of any already published token. */
    for (size_t stop=0;stop<34;++stop) {
        unsigned char bytes[92];
        memset(bytes,'a',sizeof bytes);
        memcpy(bytes,"if //",5);
        memcpy(bytes+5+stop,"\nifx",4);
        input=(CeText){bytes,9+stop};
        probe(&f,input,true);
        OK(ce_lex_begin(&run,&f.plan,input,&err));
        CeLexResult status;
        size_t visible=0;
        do {
            status=ce_lex_resume(&run,visible,visible==input.len,1,&out,&err);
            if (status==CE_LEX_OPEN) ++visible;
            REQUIRE(run.work<512 && visible<=input.len);
            REQUIRE(status==CE_LEX_COMPLETE || !out.data);
        } while (status==CE_LEX_OPEN || status==CE_LEX_PAUSED);
        REQUIRE(status==CE_LEX_COMPLETE && out.len==2 && out.data[1].offset==6+stop);
        ce_tokens_free(&out);
        ce_lex_end(&run);
    }
    release(&f);

    prepare(&f,text("A . S ::= \"a\"; B . S ::= Long; token Long 'a'+ 'b';"));
    unsigned char *first=malloc(6), *more=malloc(24);
    memcpy(first,"aaaa a",6);
    memcpy(more,"axaa aab",8);
    OK(ce_lex_begin(&run,&f.plan,(CeText){first,6},&err));
    REQUIRE(ce_lex_resume(&run,6,false,100,&out,&err)==CE_LEX_OPEN && !out.data);
    REQUIRE(!ce_lex_grow(&run,(CeText){more,24},&err));
    REQUIRE(run.source.data==first && run.exposed==6);
    more[1]='a';
    OK(ce_lex_grow(&run,(CeText){more,24},&err));
    free(first);
    REQUIRE(ce_lex_resume(&run,8,true,100,&out,&err)==CE_LEX_COMPLETE);
    REQUIRE(out.len==5 && out.data[0].text.data==more &&
            out.data[4].text.data==more+5 && out.data[4].text.len==3);
    ce_tokens_free(&out);
    ce_lex_end(&run);
    free(more);
    release(&f);
}

static void long_suffix(void) {
    Fixture f={0};
    prepare(&f,text("One . S ::= \"a\"; Many . S ::= Long; token Long 'a'+ 'b';"));
    REQUIRE(f.plan.machine.memo_columns>0);
    probe(&f,text("aaaaaaaaa"),true);
    probe(&f,text("aaaaaaaaab"),true);
    for (size_t n=1024;n<=65536;n*=8) {
        unsigned char *bytes=malloc(n);
        memset(bytes,'a',n);
        input=(CeText){bytes,n};
        CeLexRun r={0};
        CeError err={{0},0};
        CeTokens out={0};
        OK(ce_lex_begin(&r,&f.plan,input,&err));
        REQUIRE(ce_lex_resume(&r,n,true,16*n,&out,&err)==CE_LEX_COMPLETE);
        REQUIRE(out.len==n);
        for (size_t i=0;i<n;++i)
            REQUIRE(out.data[i].text.len==1 && out.data[i].offset==i);
        printf("suffix %zu bytes, %" PRIu64 " units\n",n,r.work);
        ce_lex_end(&r);
        ce_tokens_free(&out);
        free(bytes);
    }
    release(&f);
}

static void program(void) {
    uint64_t in=40, out=0;
    TcIsaRuntimeFrame f={.s0_ptr=(uintptr_t)&in,.s1_ptr=(uintptr_t)&out,.s0_len=8,.s1_len=8};
    uint64_t v[TISA_NUM_VREGS]={(uintptr_t)&f};
    REQUIRE(tisa_entry_valid(&ce_double_contract,&f,v));
    ce_double(&f,0,0,0,0,0);
    REQUIRE(f.status==1 && f.ret_val==42 && in==40 && out==42);
}

/* Explore from the paired starts, independently of the builder's
 * partition. Every byte must preserve the state map, complete acceptance
 * slices and rollback label. Renumbering states is harmless. */
static void congruent(const GsltByteMachine *a, const GsltByteMachine *b) {
    REQUIRE(a->kinds==b->kinds && a->memo_columns==b->memo_columns);
    uint32_t *map=calloc(a->rows,sizeof(*map));
    uint32_t *pending=calloc(a->rows,sizeof(*pending));
    REQUIRE(map && pending);
    map[a->start]=b->start;
    pending[0]=a->start;
    size_t tail=1;
    for (size_t j=0;j<tail;++j) {
        uint32_t q=pending[j], w=map[q];
        REQUIRE(w && w<b->rows);
        size_t n=a->offsets[q+1]-a->offsets[q];
        REQUIRE(n==b->offsets[w+1]-b->offsets[w]);
        REQUIRE(!memcmp(a->tags+a->offsets[q],b->tags+b->offsets[w],n*sizeof(uint32_t)));
        for (size_t k=0;k<256;++k) {
            uint64_t x=gslt_byte_edge(a,q,(unsigned)k), y=gslt_byte_edge(b,w,(unsigned)k);
            REQUIRE((x>>32)==(y>>32));
            if (!x || !y) { REQUIRE(x==y); continue; }
            REQUIRE((uint32_t)x<a->rows && (uint32_t)y<b->rows);
            if (!map[(uint32_t)x]) {
                map[(uint32_t)x]=(uint32_t)y;
                pending[tail++]=(uint32_t)x;
            }
            REQUIRE(map[(uint32_t)x]==(uint32_t)y);
        }
    }
    REQUIRE(tail+1==a->rows);
    free(pending);
    free(map);
}

static void frozen(const char *grammar, const char *profile) {
    CeArena a={0};
    CeError err={{0},0};
    CeText source;
    CeGrammar g={0};
    CeLexPlan old={0}, fresh={0};
    OK(ce_read_file(&a,grammar,&source,&err));
    OK(ce_grammar_read(&g,source,&err));
    OK(ce_grammar_finish(&g,&err));
    if (profile) OK(ce_profile_load(&g,profile,&err));
    OK(ce_lex_plan(&g,&fresh,&err));
    OK(ce_lex_compiled(&g,&old,&err));
    REQUIRE(old.frozen && !fresh.frozen);
    congruent(&fresh.machine,&old.machine);
    ce_lex_plan_free(&old);
    ce_lex_plan_free(&fresh);
    if (!profile && g.nlex>1) {
        /* Number the same NFA in reverse allocation order. A change of
         * compiler can do this without changing the source language. */
        for (size_t j=0;j<g.nnfa/2;++j) {
            CeNfaState state=g.nfa[j];
            g.nfa[j]=g.nfa[g.nnfa-1-j];
            g.nfa[g.nnfa-1-j]=state;
        }
        for (size_t j=0;j<g.nnfa;++j) for (size_t k=0;k<2;++k) {
            int *to=g.nfa[j].out+k;
            if (*to>=0) *to=(int)g.nnfa-1-*to;
        }
        for (size_t j=0;j<g.nlex;++j) {
            g.lex[j].start=(int)g.nnfa-1-g.lex[j].start;
            g.lex[j].end=(int)g.nnfa-1-g.lex[j].end;
        }
        OK(ce_lex_compiled(&g,&old,&err));
        REQUIRE(old.frozen);
        ce_lex_plan_free(&old);
        /* Swap two declarations without changing counts or the NFA. */
        CeLexRule first=g.lex[0];
        g.lex[0]=g.lex[1];
        g.lex[1]=first;
        OK(ce_lex_compiled(&g,&old,&err));
        REQUIRE(!old.frozen);
        ce_lex_plan_free(&old);
        g.lex[1]=g.lex[0];
        g.lex[0]=first;
        size_t i=0;
        while (i<g.nnfa && g.nfa[i].epsilon) ++i;
        REQUIRE(i<g.nnfa);
        g.nfa[i].bytes.word[1]^=1;
        OK(ce_lex_compiled(&g,&old,&err));
        REQUIRE(!old.frozen);
        ce_lex_plan_free(&old);
    }
    ce_grammar_free(&g);
    ce_arena_free(&a);
}

int main(int argc, char **argv) {
    REQUIRE(argc>=2);
    TisaTextError parse={0};
    TcIsaTextStyle style;
    char why[256];
    if (!tisa_load_file(argv[1],&reference,&style,&parse)) {
        fprintf(stderr,"%u:%u: %s\n",parse.line,parse.column,parse.message);
        return 1;
    }
    check(tisa_admit(&reference.prog,NULL,why,sizeof why),why,__LINE__);
    program();
    examples();
    spelling();
    boundaries();
    alternatives();
    alternative_trees();
    streaming();
    long_suffix();
    if (argc>2) {
        frozen(argv[2],NULL);
        frozen("cesta/build/C11.cf",NULL);
        frozen("cesta/build/CPPGNU.cf",NULL);
        frozen("cesta/build/CGNU.cf","cesta/grammar/CGNU.profile");
        frozen("cesta/build/CGNU.cf","cesta/grammar/CGNUC11.profile");
        frozen("cesta/build/CGNU.cf","cesta/grammar/CClang.profile");
        frozen("cesta/build/CGNU.cf","cesta/grammar/CClangC11.profile");
        Fixture f={0};
        CeArena arena={0};
        CeError err={{0},0};
        CeText syntax, source;
        OK(ce_read_file(&arena,argv[2],&syntax,&err));
        prepare(&f,syntax);
        for (int j=3;j<argc;++j) {
            OK(ce_read_file(&arena,argv[j],&source,&err));
            probe(&f,source,false);
            pieces(&f,source,4);
        }
        release(&f);
        ce_arena_free(&arena);
    }
    tisa_program_free(&reference);
    printf("PASS %zu lexical questions, %zu budget pauses, %zu open prefixes, %zu batch parts\n",
           questions,grants,splits,parallel_parts);
    return 0;
}
