/* Build-time client. Only the closed normal form passes from the Transform
 * solver to the word compiler. A native client links the resulting entry
 * and its inferred region contract, with no parser or assembler at run time. */
#include "lower.h"
#include "tcalc_syntax.h"
#include "tisa_print.h"
#include "tisa_x86.h"

#include <limits.h>
#include <stdlib.h>
#include <string.h>

static bool identifier(const char *text, size_t n) {
    if (!n || n>INT_MAX) return false;
    for (size_t j=0;j<n;++j) {
        char x=text[j];
        if (!((x>='a' && x<='z') || (x>='A' && x<='Z') || x=='_' ||
              (j && x>='0' && x<='9'))) return false;
    }
    return true;
}

static TcProgram *read_source(const char *path, TcTerms *terms, TcDeclarations *decls) {
    FILE *f=fopen(path,"rb");
    if (!f) { perror(path); return NULL; }
    long length=fseek(f,0,SEEK_END) ? -1 : ftell(f);
    char *text=length>=0 && !fseek(f,0,SEEK_SET) ? malloc((size_t)length+1) : NULL;
    bool ok=text && fread(text,1,(size_t)length,f)==(size_t)length;
    if (fclose(f) || !ok) {
        fprintf(stderr,"%s: cannot read the Transform program\n",path);
        free(text);
        return NULL;
    }
    text[length]=0;
    TcSyntaxError error={0};
    TcProgram *program=tc_read_program(terms,text,(size_t)length,decls,&error);
    if (!program) fprintf(stderr,"%s:%zu:%zu: %s\n",path,error.line,error.column,error.message);
    free(text);
    return program;
}

/* The linked image has a control-flow enforcement entry followed by the
 * unchanged bytes of the admitted program. Calls are ordinary SysV calls. */
static bool assembly(FILE *out, const char *name, const TcIsaX86 *image) {
    fprintf(out,".text\n.p2align 4\n.globl %s\n.hidden %s\n.type %s,@function\n"
        "%s:\n.byte 0xf3,0x0f,0x1e,0xfa\n",name,name,name,name);
    for (size_t i=0;i<image->len;++i)
        fprintf(out,"%s0x%02x%s",i%16 ? "," : ".byte ",image->bytes[i],
                i%16==15 || i+1==image->len ? "\n" : "");
    fprintf(out,".size %s,.-%s\n.section .note.GNU-stack,\"\",@progbits\n",name,name);
    return !ferror(out);
}

static bool header(FILE *out, const char *name, TcTerms *terms, const TcWordImage *kernel) {
    fprintf(out,"#include \"tisa_ref.h\"\nextern uint64_t %s(TcIsaRuntimeFrame *, "
        "uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);\n",name);
    const TcIsaProgram *p=&kernel->program;
    for (uint8_t r=0;r<p->nregions;++r) {
        size_t n;
        const char *key=tc_bytes(terms,kernel->names[r],&n);
        if (!identifier(key,n)) return false;
        fprintf(out,"enum { %s_region_%.*s=%u, %s_width_%.*s=%u };\n",
                name,(int)n,key,r,name,(int)n,key,kernel->widths[r]);
    }
    fprintf(out,"static const TcIsaProgram %s_contract={.nregions=%u",name,p->nregions);
    for (uint8_t r=0;r<p->nregions;++r)
        fprintf(out,",\n    .regions[%u]={.region_id=%u,.mode=%u,.align_bytes=%u,.min_byte_len=%u}",
                r,r,p->regions[r].mode,p->regions[r].align_bytes,p->regions[r].min_byte_len);
    fputs("};\n",out);
    return !ferror(out);
}

static bool generate(TcTerms *terms, TcProgram *program, const TcDeclarations *d,
                     const char *name, const char *assembly_path, const char *header_path) {
    if (!d->has_step || d->step!=TC_STEP_UNIQUE || d->has_region || d->has_store ||
        d->has_schedule || d->has_observe || d->has_backend || d->has_matches ||
        d->has_ask || d->judgments || d->goal.sort || d->proof_claim || d->presentations) {
        fputs("word program requires unqualified unique specialization\n",stderr);
        return false;
    }
    TcInterpretation how={.step=TC_STEP_UNIQUE,.budget=d->has_budget ? d->budget : UINT64_MAX};
    TcOutcomes *result=tc_explore(program,&how);
    size_t count=0;
    bool complete=result && tc_outcomes_finished(result) && tc_outcomes_complete_memory(result) &&
                  !tc_outcomes_ambiguous(result) && !tc_outcomes_cyclic(result) &&
                  !tc_outcomes_decider_failed(result) && !tc_outcomes_shortcuts_disagreed(result) &&
                  tc_outcomes_count(result)==1;
    const TcTerm *atoms=complete ? tc_outcome_atoms(result,0,&count) : NULL;
    TcWordImage kernel={0};
    TcIsaX86 image={0};
    char error[256]="specialization requires one closed outcome";
    bool ok=count==1 && tc_words_lower(terms,atoms[0],&kernel,error,sizeof error) &&
            tisa_x86_emit_compact(&kernel.program,&image,error,sizeof error);
    if (!ok) fprintf(stderr,"lowering %s: %s\n",name,error);
    if (ok) {
        FILE *s=fopen(assembly_path,"w");
        FILE *h=fopen(header_path,"w");
        ok=s && h && assembly(s,name,&image) && header(h,name,terms,&kernel) &&
           tisa_print_program(stdout,TISA_TEXT_SEXPR,&kernel.program) &&
           fputc('\n',stdout)!=EOF && !fflush(stdout);
        if (s && fclose(s)) ok=false;
        if (h && fclose(h)) ok=false;
        if (!ok) fprintf(stderr,"cannot export word program %s\n",name);
        else fprintf(stderr,"%s: %llu Transform states, %zu native bytes\n",name,
                     (unsigned long long)tc_outcomes_states(result),image.len);
    }
    tisa_x86_free(&image);
    tc_words_free(&kernel);
    tc_outcomes_free(result);
    return ok;
}

int main(int argc, char **argv) {
    if (argc!=5 || !identifier(argv[2],strlen(argv[2]))) {
        fputs("usage: lower-words INPUT.tcalc NAME OUTPUT.S OUTPUT.h >OUTPUT.tisa\n",stderr);
        return 2;
    }
    TcTerms *terms=tc_terms_new();
    TcDeclarations declarations={0};
    TcProgram *program=terms ? read_source(argv[1],terms,&declarations) : NULL;
    bool ok=program && generate(terms,program,&declarations,argv[2],argv[3],argv[4]);
    tc_judgments_free(declarations.judgments);
    free(declarations.region);
    tc_program_free(program);
    tc_terms_free(terms);
    return ok ? 0 : 1;
}
