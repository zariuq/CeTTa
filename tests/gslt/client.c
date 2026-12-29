/* This client links the GSLT library alone. */
#include "gslt.h"

#include <stdlib.h>
#include <string.h>

#define CHECK(test) do { if (!(test)) { fprintf(stderr, "line %d: %s\n", __LINE__, #test); exit(1); } } while (0)

static size_t index_of(CettaGslt *g, const char *label, const char *sort, size_t count) {
    for (size_t i=0;i<cetta_gslt_constructors(g);++i) {
        const char *name=NULL, *result=NULL;
        size_t arity=0;
        CHECK(cetta_gslt_constructor(g,i,&name,&result,&arity));
        if (strcmp(name,label)) continue;
        CHECK(!strcmp(result,sort) && arity==count);
        return i;
    }
    fprintf(stderr,"missing %s\n",label);
    exit(1);
}

static void compact(void) {
    CettaGslt *g=cetta_gslt_open("tests/gslt/Dispatch.module",NULL,(CettaGsltReading){0},stderr);
    CHECK(g && !strcmp(cetta_gslt_name(g),"Gate"));
    size_t i=index_of(g,"Receive","Control",1);
    CettaGsltPort p;
    CHECK(cetta_gslt_port(g,i,0,&p));
    CHECK(!strcmp(p.result,"Control") && p.levels==2 && p.binders);
    CHECK(!strcmp(p.binders[0],"first") && !strcmp(p.binders[1],"second"));
    CHECK(!strcmp(p.domains[0],"Bit") && !strcmp(p.domains[1],"Bit"));
    CHECK(!cetta_gslt_port(g,i,1,&p) && !cetta_gslt_port(g,i,0,NULL));
    CHECK(!cetta_gslt_constructor(g,cetta_gslt_constructors(g),NULL,NULL,NULL));
    i=index_of(g,"Poll","Control",2);
    CHECK(cetta_gslt_port(g,i,1,&p) && !strcmp(p.name,"fresh") && !p.levels);
    const char *program=cetta_gslt_program(g);
    CHECK(strstr(program,"(absent (urgent $index0))"));
    CHECK(strstr(program,"(rewrite \"First\"") && strstr(program,"(rewrite \"Again\""));
    CHECK(strstr(program,"(@apply $k $a $b)"));
    cetta_gslt_close(g);
}

static void refuse(const char *text, const char *why) {
    CettaGsltSource source={"Bad.module",text,strlen(text)};
    FILE *errors=tmpfile();
    CHECK(errors);
    CettaGslt *g=cetta_gslt_open_sources(&source,1,NULL,(CettaGsltReading){0},errors);
    if (g) fprintf(stderr,"unexpected acceptance of %s\n",text);
    CHECK(!g);
    CHECK(!fseek(errors,0,SEEK_SET));
    char line[512];
    CHECK(fgets(line,sizeof(line),errors) && strstr(line,why));
    CHECK(!fclose(errors));
}

static void scope(void) {
    char text[]="Module Cut { Theory V { Types { X; } Terms { "
        "X . X ::= \"v\"; Lambda . X ::= id:X \".\" ^id.X; } Exports { X => Term; } } theory V }";
    CettaGsltSource source={"Cut.module",text,sizeof(text)-1};
    CettaGslt *g=cetta_gslt_open_sources(&source,1,NULL,(CettaGsltReading){0},stderr);
    memset(text,' ',sizeof(text));
    CHECK(g && cetta_gslt_constructors(g)==2);
    index_of(g,"X","Term",0);
    size_t i=index_of(g,"Lambda","Term",1);
    CettaGsltPort p;
    CHECK(cetta_gslt_port(g,i,0,&p) && p.levels==1 && !strcmp(p.binders[0],"id"));
    CHECK(!strcmp(p.domains[0],"Term") && !strcmp(p.result,"Term"));
    cetta_gslt_close(g);
    refuse("Module M { Theory T { Types { A; B; } Exports { A => B; } } }","distinct sorts");
    refuse("Module M { Theory T { Types { A; } Exports { B => C; } } }","undeclared sort");
    refuse("Module M { Theory Base { Types { A; } } Theory T { let z = Base in "
           "(z Exports { A => B; }) \\/ z } theory T }", "shared declaration");
    refuse("Module M { Theory T { Types { A; } Terms { A ::= \"C\"; } Rewrites { "
           "Bad: if not missing(C) then C ~> C; } } }", "declared judgment");
    refuse("Module M { Theory T { Types { A; } Terms { C . A ::= ^x:A.^y:A.A; } "
           "Rewrites { K(k:A -> A -> A): (C ^x.^y.?k[x,x]) ~> (C ^u.^v.?k[u,v]); } } }",
           "repeated binder dependency");
    refuse("Module M { Theory T { Types { A; B; } Judgments { same(A,B,A); } "
           "Formation { A : same; } } }","two endpoints");
    refuse("Module M { Theory T { Types { A; } Judgments { same(A,A); } "
           "Formation { A : same; } } }","at least one index");
    refuse("Module M { Theory T { Types { A; B; } Judgments { same(A) == (B); } } }",
           "compatible endpoint ports");
    refuse("Module M { Theory T { Types { A; } Judgments { path(A,A) ~>* (A); } } }",
           "compatible endpoint ports");
    refuse("Module M { Theory T { Types { A; } Terms { A ::= \"Begin\" | \"Stop\"; } "
           "Judgments { path(A) ~>* (A); } Inferences { Fake: path(Begin,Stop); } } }",
           "cannot have an inference");
    const char formed[]="Module M { Theory T { Types { A; } Judgments { same(A,A,A); } "
           "Formation { A : same; } Terms { A ::= \"F\" | \"G\"; } Equations { "
           "\"Collapse\" . |- \"F\" = \"G\"; } } }";
    source=(CettaGsltSource){"Formed.module",formed,sizeof(formed)-1};
    g=cetta_gslt_open_sources(&source,1,NULL,(CettaGsltReading){0},stderr);
    CHECK(g && strstr(cetta_gslt_program(g),
        "(infer \"Collapse\" (($index0 \"A\")) (same (\"F\") (\"F\") $index0) "
        "(same (\"G\") (\"G\") $index0) --- (same (\"F\") (\"G\") $index0))"));
    CHECK(!strstr(cetta_gslt_program(g),"(equation \"Collapse\""));
    cetta_gslt_close(g);
    refuse("Module M { Theory T { Types { A; B; } Judgments { same(A,A,A); } "
           "Formation { A : same; } Terms { A ::= \"F\"; B ::= \"G\"; } Equations { "
           "\"Collapse\" . |- \"F\" = \"G\"; } } }","wrong sort");
    const char guarded[]="Module M { Theory T { Types { A; } Terms { A ::= \"F\" | \"G\"; } "
           "Judgments { ok(A); } Equations { E: if ok(F) then F = G; } } }";
    source=(CettaGsltSource){"Conditional.module",guarded,sizeof(guarded)-1};
    g=cetta_gslt_open_sources(&source,1,NULL,(CettaGsltReading){0},stderr);
    CHECK(g && strstr(cetta_gslt_program(g),
        "(equation \"E\" (at \"A\" (\"F\") = (\"G\") (when (relation \"ok\" (sorts \"A\") (\"F\")))))"));
    cetta_gslt_close(g);
    refuse("Module M { Theory T { Types { A; } Terms { A ::= \"F\"; } "
           "Judgments { same(A,A); } Inferences { same ::= _ ≡ _; } "
           "Inferences { W: F ≡ F; } } }","unknown judgment");
}

static void grouped(void) {
    CettaGslt *g=cetta_gslt_open("tests/tcalc/calculator/fixtures/multi_anon_binder_order.module",
                                 "Named",(CettaGsltReading){0},stderr);
    CHECK(g);
    CettaGsltPort p;
    CHECK(cetta_gslt_port(g,index_of(g,"BiLam","Term",1),0,&p));
    CHECK(p.levels==2 && !strcmp(p.binders[0],"x") && !strcmp(p.binders[1],"y"));
    CHECK(strstr(cetta_gslt_program(g),"(@apply $f x y)"));
    cetta_gslt_close(g);
    refuse("Module G { Theory T { Types { A; } Terms { Two . ^[x,y].p:[A -> A] |- : A; } } }",
           "match its domains");
    refuse("Module G { Theory T { Types { A; } Terms { Two . ^[x,y].p:[A -> A -> A] |- : A; } "
           "Rewrites { K(p:A): (Two ^[3].p) ~> (Two ^[2].p); } } }","does not fit");
    /* A plain header parameter depends on neither binder. An implicit
     * body would have to select the same binder twice. */
    const char text[]="Module G { Theory T { Types { A; } Terms { Two . ^[x,y].p:[A -> A -> A] |- : A; } "
                      "Rewrites { K(p:A): (Two ^[x,x].p) ~> (Two ^[x,y].p); } } }";
    CettaGsltSource source={"Closed.module",text,sizeof(text)-1};
    g=cetta_gslt_open_sources(&source,1,NULL,(CettaGsltReading){0},stderr);
    CHECK(g && strstr(cetta_gslt_program(g),"(x. (x_. $p))"));
    cetta_gslt_close(g);
    refuse("Module G { Theory T { Types { A; } Terms { Two . ^[x,y].p:[A -> A -> A] |- : A; } "
           "Rewrites { K: (Two ^[x,x].p) ~> (Two ^[x,y].p); } } }","repeated binder dependency");
    refuse("Module G { Theory T { Types { A; } Terms { Two . ^[x,y].p:[A -> A -> A] |- : A; } "
           "Rewrites { K(p:A): (Two ^[2].p) ~> (Two ^[2].p); } } }","needs a named binder");
    /* A synthetic name for v must never make this loose index legal. */
    refuse("Module G { Theory T { Types { A; } Terms { A ::= \"Ok\"; Pair . A ::= A A; } "
           "Rewrites { K: if n # (Pair v #0) then Ok ~> Ok; } } }","unbound or ill-sorted local");
}

static void notation(void) {
    refuse("Module M { Theory T { Types { X; } Terms { Stop . |- \"stop\" : X; Box . v:X |- : X; } "
           "Rewrites { Free . |- \"Box\"(stop) ~> stop; } } }","written like constructor");
    refuse("Module M { Theory T { Types { X; } Terms { Stop . X ::= \"stop\"; Box . X ::= X; } "
           "Rewrites { Free: (Box stop) ~> stop; } } }","written like constructor");
    refuse("Module M { Theory T { Terms { X ::= \"A\" | \"B\" | \"C\"; "
           "priorities A > B; priorities C, B; priorities C > A; } } }","contradict");
    refuse("Module M { Theory T { Terms { X ::= \"A\" | \"B\"; "
           "priorities left A; priorities right B, A; } } }","both sides");
    refuse("Module M { Theory T { Terms { X ::= \"A\"; priorities A > Z; } } }","in scope");
    refuse("Module M { Theory T { Terms { token Word letter+; token Word digit; } } }","conflicting token");
    /* Compiling the conditional law cannot license an observer to
     * discard the outer constructor before examining its guard. */
    const char law[]="Module M { Theory T { Terms { A . |- : X; Box . x:X |- : X; } "
           "Equations { Unbox . x:X | x ~> x |- \"Box\"(x) = x; } } }";
    CettaGsltSource guarded={"Unbox.module",law,sizeof(law)-1};
    CettaGslt *unbox=cetta_gslt_open_sources(&guarded,1,NULL,(CettaGsltReading){0},stderr);
    CHECK(unbox && strstr(cetta_gslt_program(unbox),
        "(equation \"Unbox\" (at \"X\" (\"Box\" $x) = $x (when (step \"X\" $x $x))))"));
    cetta_gslt_close(unbox);
    refuse("Module M { Theory T { Types { X; } } Family F {} Family F {} }","duplicate family");

    const char text[]="Module M { Theory A { Types { X; } Terms { Stop . |- \"stop\" : X; Box . p:X |- : X; "
        "Abs . ^b:[X -> X] |- : X; priorities Abs > Box; } } "
        "Theory B { A Rewrites { Free . stop:X |- \"Box\"(stop) ~> stop; "
        "Bind . |- \"Abs\"(^stop.stop) ~> \"Stop\"; } } Family F {} theory B }";
    CettaGsltSource source={"Names.module",text,sizeof(text)-1};
    CettaGslt *g=cetta_gslt_open_sources(&source,1,NULL,(CettaGsltReading){0},stderr);
    CHECK(g && !strcmp(cetta_gslt_name(g),"B"));
    CHECK(strstr(cetta_gslt_program(g),"(\"Box\" $stop) ~> $stop"));
    CHECK(strstr(cetta_gslt_program(g),"(\"Abs\" (stop. stop)) ~> (\"Stop\")"));
    cetta_gslt_close(g);
}

static void indexed(void) {
    const char *path="tests/gslt/IndexedFibre.module";
    CettaGslt *g=cetta_gslt_open(path,"Products",(CettaGsltReading){0},stderr);
    CHECK(g);
    size_t i=index_of(g,"Pair","(\"Pair_\" A B)",4), count;
    const char *type=NULL;
    CHECK(cetta_gslt_telescope(g,i,&type,&count) && count==2);
    CHECK(strstr(type,"(Pi \"Sort\" (A.") && strstr(type,"(result (\"Pair_\" A B))"));
    CHECK(!cetta_gslt_telescope(g,index_of(g,"Sun","Shade",0),&type,&count));
    CHECK(!cetta_gslt_telescope(g,cetta_gslt_constructors(g),NULL,NULL));
    cetta_gslt_close(g);
    g=cetta_gslt_open(path,"Blocks",(CettaGsltReading){0},stderr);
    CHECK(g);
    i=index_of(g,"Bind","Expr",1);
    CHECK(cetta_gslt_variadic(g,i,0) && !cetta_gslt_variadic(g,i,1));
    CHECK(!cetta_gslt_variadic(g,index_of(g,"Pairing","Expr",1),0));
    cetta_gslt_close(g);
}

static void collection_domains(void) {
    CettaGslt *g=cetta_gslt_open("tests/gslt/BatchScopes.module","Routes",(CettaGsltReading){0},stderr);
    CHECK(g);
    size_t i=index_of(g,"Fill","Ballot",2);
    CettaGsltPort p, batch;
    CHECK(cetta_gslt_port(g,i,0,&p) && cetta_gslt_port(g,i,1,&batch));
    CHECK(p.levels==1 && !batch.levels && !strcmp(batch.result,"(HashBag (Vec \"Person\"))"));
    CHECK(!strcmp(p.result,batch.result) && !strcmp(p.domains[0],batch.result));
    cetta_gslt_close(g);
    refuse("Module G { Theory T { Types { A; } Terms { "
           "Box . ^p:[HashBag(Vec(Missing)) -> A] |- : A; } } }","unknown binder sort");
    refuse("Module G { Theory T { Types { A; } Terms { "
           "Box . ^p:[HashBag(A) -> HashSet(A)] |- : A; } "
           "Rewrites { K: (Box ^x.x) ~> (Box ^x.x); } } }","ill-sorted local");
}

int main(void) {
    compact();
    scope();
    grouped();
    indexed();
    collection_domains();
    notation();
    puts("Typed GSLT ports, lexical scope, simultaneous rule labels and refusal controls passed");
    return 0;
}
