/* Lower scoped word programs after higher-order specialization. The
 * lexical environment contains only register numbers. Substitution and
 * alpha conversion belong to Transform, including inside assignments. */
#include "lower.h"
#include "tcalc_binder.h"
#include "tisa_ref.h"
#include "tisa_shapes.h"

#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

struct TcWordChunk {
    TcWordChunk *older;
    size_t count;
    TcIsaStmt statements[64];
};

typedef struct {
    TcTerms *terms;
    TcWordImage *out;
    char *message;
    size_t capacity;
    bool failed;
    uint8_t depth;
    uint8_t places[TISA_NUM_VREGS];
    unsigned used;
} Lower;

static void refuse(Lower *c, const char *why) {
    if (!c->failed && c->message && c->capacity)
        snprintf(c->message,c->capacity,"%s",why);
    c->failed=true;
}

static TcIsaStmt *statement(Lower *c, TcIsaCtrlKind kind) {
    if (c->failed) return NULL;
    TcWordChunk *b=c->out->chunks;
    if (!b || b->count == sizeof b->statements/sizeof b->statements[0]) {
        b=calloc(1,sizeof *b);
        if (!b) { refuse(c,"cannot allocate a word program"); return NULL; }
        b->older=c->out->chunks;
        c->out->chunks=b;
    }
    TcIsaStmt *s=b->statements+b->count++;
    s->kind=kind;
    return s;
}

static TcIsaStmt *seq(Lower *c, TcIsaStmt *left, TcIsaStmt *right) {
    if (!left) return right;
    if (!right) return left;
    TcIsaStmt *s=statement(c,TISA_CTRL_SEQ);
    if (s) { s->u.seq.first=left; s->u.seq.second=right; }
    return s;
}

static void emit(Lower *c, TcIsaStmt **chain, TcIsaInstr i) {
    TcIsaStmt *s=statement(c,TISA_CTRL_INSTR);
    if (s) { s->u.instr=i; *chain=seq(c,*chain,s); }
}

static TcTerm field(Lower *c, TcTerm term, uint32_t i) {
    return tc_item(c->terms,term,i);
}

static bool form(Lower *c, TcTerm t, const char *name, uint32_t arity) {
    return tc_kind(c->terms,t)==TC_EXPRESSION && tc_length(c->terms,t)==arity+1 &&
           field(c,t,0)==tc_symbol(c->terms,name,strlen(name));
}

static bool number(Lower *c, TcTerm term, uint64_t *out) {
    if (tc_kind(c->terms,term)==TC_INTEGER && tc_value(c->terms,term)>=0) {
        *out=(uint64_t)tc_value(c->terms,term);
        return true;
    }
    if (tc_kind(c->terms,term)!=TC_BIG_INTEGER) return false;
    size_t n;
    const char *digits=tc_bytes(c->terms,term,&n);
    uint64_t value=0;
    for (size_t i=0;i<n;++i) {
        unsigned digit=(unsigned)(digits[i]-'0');
        if (digit>9 || value>(UINT64_MAX-digit)/10) return false;
        value=10*value+digit;
    }
    *out=value;
    return n!=0;
}

static uint8_t allocate(Lower *c) {
    for (uint8_t r=1;r<TISA_NUM_VREGS;++r)
        if (!(c->used & (1u<<r))) {
            c->used |= 1u<<r;
            return r;
        }
    refuse(c,"too many simultaneously live words");
    return 0;
}

/* Index zero is the most recently introduced local. A closed symbol
 * (including one spelling a register) can never masquerade as a place. */
static uint8_t place(Lower *c, TcTerm t) {
    uint64_t i;
    if (tc_binder_tag(c->terms,t)==TC_BINDER_INDEX && tc_length(c->terms,t)==2 &&
        number(c,field(c,t,1),&i) && i<c->depth)
        return c->places[c->depth-1-i];
    refuse(c,"expected a place bound by local");
    return 0;
}

/* A destination can hold a partial result as soon as its old contents
 * have had their last use. No expression introduces a binder. */
static bool uses(Lower *c, TcTerm t, uint8_t reg) {
    if (tc_binder_tag(c->terms,t)==TC_BINDER_INDEX) return place(c,t)==reg;
    if (tc_kind(c->terms,t)==TC_EXPRESSION)
        for (uint32_t j=1;j<tc_length(c->terms,t);++j)
            if (uses(c,field(c,t,j),reg)) return true;
    return false;
}

static uint8_t region(Lower *c, TcTerm t) {
    for (uint8_t r=0;r<c->out->program.nregions;++r)
        if (c->out->names[r]==t) return r;
    refuse(c,"undeclared region");
    return 0;
}

static uint8_t scale(unsigned width) { return width==1 ? 0 : width==4 ? 2 : 3; }

static void expression(Lower *, TcIsaStmt **, TcTerm, uint8_t);

static uint8_t operand(Lower *c, TcIsaStmt **code, TcTerm t) {
    if (tc_binder_tag(c->terms,t)==TC_BINDER_INDEX) return place(c,t);
    uint8_t dest=allocate(c);
    if (dest) expression(c,code,t,dest);
    return dest;
}

static void memory_op(Lower *c, TcIsaStmt **code, TcTerm term, uint8_t value, bool write) {
    uint8_t r=region(c,field(c,term,1));
    TcTerm index=field(c,term,2);
    if (c->failed) return;
    uint8_t width=(uint8_t)c->out->widths[r];
    uint64_t offset=0;
    bool fixed=number(c,index,&offset) && offset <= INT32_MAX/width;
    uint8_t x=fixed ? UINT8_MAX : operand(c,code,index);
    uint8_t addr=write || x==value ? allocate(c) : value;
    emit(c,code,(TcIsaInstr){.op=TISA_OP_LOAD,.dst=addr,.ty=TISA_TYPE_PTR,
        .region_id=TISA_REGION_FRAME,.subop=TISA_MEM_U64,.disp32=r*16});
    if (!fixed)
        emit(c,code,(TcIsaInstr){.op=TISA_OP_ADDR,.dst=addr,.ty=TISA_TYPE_PTR,
            .region_id=r,.src1=addr,.src2=x,.scale_lg2=scale(width)});
    emit(c,code,(TcIsaInstr){.op=write ? TISA_OP_STORE : TISA_OP_LOAD,.ty=TISA_TYPE_U64,
        .dst=write ? 0 : value,.src1=addr,.src2=write ? value : 0,.region_id=r,
        .subop=width,.disp32=fixed ? (int32_t)(offset*width) : 0});
}

typedef struct { const char *head; TcIsaOpcode op; uint8_t sub; } Binary;
static const Binary operators[] = {
    {"Add",TISA_OP_BIN,TISA_BIN_ADD}, {"Sub",TISA_OP_BIN,TISA_BIN_SUB},
    {"Mul",TISA_OP_BIN,TISA_BIN_MULLO}, {"And",TISA_OP_BIN,TISA_BIN_AND},
    {"Or",TISA_OP_BIN,TISA_BIN_OR}, {"Eq",TISA_OP_CMP,TISA_CMP_EQ},
    {"Ne",TISA_OP_CMP,TISA_CMP_NE}, {"Ult",TISA_OP_CMP,TISA_CMP_ULT},
    {"Ule",TISA_OP_CMP,TISA_CMP_ULE},
    /* Signed words. A sum, difference or product that is none ends the
     * program with the outcome OVERFLOW. */
    {"Plus",TISA_OP_BIN,TISA_BIN_SADD_CHK}, {"Minus",TISA_OP_BIN,TISA_BIN_SSUB_CHK},
    {"Times",TISA_OP_BIN,TISA_BIN_SMUL_CHK}, {"Less",TISA_OP_CMP,TISA_CMP_SLT},
    {"AtMost",TISA_OP_CMP,TISA_CMP_SLE},
    /* Quotient rounded towards zero and its remainder, for every pair of words. */
    {"SDiv",TISA_OP_BIN,TISA_BIN_SDIV}, {"SRem",TISA_OP_BIN,TISA_BIN_SREM}
};

static const Binary *binary(Lower *c, TcTerm t) {
    for (size_t j=0;j<TISA_LEN(operators);++j)
        if (form(c,t,operators[j].head,2)) return operators+j;
    return NULL;
}

static void expression(Lower *c, TcIsaStmt **code, TcTerm t, uint8_t d) {
    if (c->failed) return;
    unsigned outer=c->used;
    uint64_t n;
    if (number(c,t,&n)) {
        emit(c,code,(TcIsaInstr){.op=TISA_OP_IMM,.dst=d,.ty=TISA_TYPE_U64,.imm64=n});
    } else if (tc_binder_tag(c->terms,t)==TC_BINDER_INDEX) {
        uint8_t x=place(c,t);
        if (x!=d) emit(c,code,(TcIsaInstr){.op=TISA_OP_MOV,.dst=d,.ty=TISA_TYPE_U64,.src1=x});
    } else if (form(c,t,"Get",2)) {
        memory_op(c,code,t,d,false);
    } else if (form(c,t,"Size",1)) {
        uint8_t r=region(c,field(c,t,1));
        uint8_t bits=scale(c->out->widths[r]);
        emit(c,code,(TcIsaInstr){.op=TISA_OP_LOAD,.dst=d,.ty=TISA_TYPE_U64,
            .region_id=TISA_REGION_FRAME,.subop=TISA_MEM_U64,.disp32=r*16+8});
        if (bits) emit(c,code,(TcIsaInstr){.op=TISA_OP_SHIFT,.dst=d,.ty=TISA_TYPE_U64,
            .src1=d,.subop=TISA_SHIFT_SHRU,.bit_width=bits});
    } else if (form(c,t,"Shl",2) || form(c,t,"Shr",2) || form(c,t,"Sar",2)) {
        if (!number(c,field(c,t,2),&n) || n>=64) { refuse(c,"shift count must be below 64"); return; }
        expression(c,code,field(c,t,1),d);
        emit(c,code,(TcIsaInstr){.op=TISA_OP_SHIFT,.dst=d,.ty=TISA_TYPE_U64,.src1=d,
            .subop=form(c,t,"Shl",2) ? TISA_SHIFT_SHL : form(c,t,"Shr",2) ? TISA_SHIFT_SHRU : TISA_SHIFT_SHRS,
            .bit_width=(uint8_t)n});
    } else {
        const Binary *b=binary(c,t);
        if (!b) { refuse(c,"unbound or invalid word expression"); return; }
        TcTerm left=field(c,t,1), right=field(c,t,2);
        if (b->op==TISA_OP_BIN && tisa_binaries[b->sub].commutes &&
            number(c,left,&n) && !number(c,right,&n)) {
            TcTerm tmp=left; left=right; right=tmp;
        }
        TcIsaInstr op={.op=b->op,.dst=d,.ty=TISA_TYPE_U64,.subop=b->sub};
        if (number(c,right,&n)) {
            /* The sole input can already be in the destination. */
            if (tc_binder_tag(c->terms,left)==TC_BINDER_INDEX) op.src1=place(c,left);
            else { expression(c,code,left,d); op.src1=d; }
            op.imm64=n;
            op.bit_width=1;
            if (op.op==TISA_OP_BIN && op.subop==TISA_BIN_AND && n==UINT32_MAX)
                op=(TcIsaInstr){.op=TISA_OP_EXTRACT,.dst=d,.ty=TISA_TYPE_U64,
                                .src1=op.src1,.bit_width=32};
        } else if (tc_binder_tag(c->terms,left)==TC_BINDER_INDEX && place(c,left)!=d) {
            op.src1=place(c,left);
            if (tc_binder_tag(c->terms,right)==TC_BINDER_INDEX) op.src2=place(c,right);
            else { expression(c,code,right,d); op.src2=d; }
        } else {
            if (uses(c,right,d)) op.src1=operand(c,code,left);
            else { expression(c,code,left,d); op.src1=d; }
            if (op.src1!=d && tc_binder_tag(c->terms,right)!=TC_BINDER_INDEX) {
                expression(c,code,right,d); op.src2=d;
            } else op.src2=operand(c,code,right);
        }
        emit(c,code,op);
    }
    c->used=outer;
}

static TcIsaStmt *commands(Lower *c, TcTerm term) {
    if (c->failed) return NULL;
    TcIsaStmt *code=NULL;
    unsigned outer=c->used;
    if (form(c,term,"Skip",0)) return NULL;
    if (form(c,term,"Seq",2)) {
        TcIsaStmt *first=commands(c,field(c,term,1));
        return seq(c,first,commands(c,field(c,term,2)));
    }
    if (form(c,term,"Local",2)) {
        TcTerm abs=field(c,term,2);
        if (tc_binder_tag(c->terms,abs)!=TC_BINDER_LAMBDA || tc_length(c->terms,abs)!=2) {
            refuse(c,"local needs a continuation binding its place");
            return NULL;
        }
        uint8_t r=allocate(c);
        if (!r) return NULL;
        expression(c,&code,field(c,term,1),r);
        c->places[c->depth++]=r;
        code=seq(c,code,commands(c,field(c,abs,1)));
        --c->depth;
    } else if (form(c,term,"Set",2)) {
        uint8_t r=place(c,field(c,term,1));
        expression(c,&code,field(c,term,2),r);
    } else if (form(c,term,"Put",3)) {
        uint8_t r=operand(c,&code,field(c,term,3));
        memory_op(c,&code,term,r,true);
    } else if (form(c,term,"If",3)) {
        TcTerm test=field(c,term,1);
        uint8_t r=allocate(c);
        expression(c,&code,test,r);
        const Binary *b=binary(c,test);
        if (!b || b->op!=TISA_OP_CMP)
            emit(c,&code,(TcIsaInstr){.op=TISA_OP_CMP,.src1=r,.ty=TISA_TYPE_U64,
                .dst=r,.bit_width=1,.subop=TISA_CMP_NE,.imm64=0});
        c->used=outer;
        TcIsaStmt *branch=statement(c,TISA_CTRL_IF);
        if (!branch) return NULL;
        branch->u.if_cond.cond_reg=r;
        branch->u.if_cond.then_branch=commands(c,field(c,term,2));
        branch->u.if_cond.else_branch=commands(c,field(c,term,3));
        code=seq(c,code,branch);
    } else if (form(c,term,"Paid",3)) {
        uint64_t cost;
        if (!number(c,field(c,term,1),&cost) || !cost || cost>UINT32_MAX) {
            refuse(c,"loop price must be a positive 32-bit word");
            return NULL;
        }
        code=statement(c,TISA_CTRL_FUNDED_LOOP);
        if (!code) return NULL;
        code->u.funded_loop.units=(uint32_t)cost;
        code->u.funded_loop.body=commands(c,field(c,term,2));
        code->u.funded_loop.pause=commands(c,field(c,term,3));
    } else if (form(c,term,"Leave",0)) {
        code=statement(c,TISA_CTRL_LEAVE);
    } else if (form(c,term,"Return",1)) {
        uint8_t r=operand(c,&code,field(c,term,1));
        TcIsaStmt *end=statement(c,TISA_CTRL_RETURN);
        if (!end) return NULL;
        end->u.ret.outcome=TISA_OUTCOME_FIRED;
        end->u.ret.ret_reg=r;
        code=seq(c,code,end);
    } else refuse(c,"unknown command or unspecialized call");
    c->used=outer;
    return code;
}

void tc_words_free(TcWordImage *out) {
    while (out->chunks) {
        TcWordChunk *old=out->chunks;
        out->chunks=old->older;
        free(old);
    }
    *out=(TcWordImage){0};
}

bool tc_words_lower(TcTerms *terms, TcTerm kernel, TcWordImage *out, char *error, size_t capacity) {
    Lower c={.terms=terms,.out=out,.message=error,.capacity=capacity,.used=1};
    if (!kernel || !form(&c,kernel,"Kernel",2) || !tc_ground(terms,kernel)) {
        refuse(&c,"expected one closed Kernel term");
        return false;
    }
    TcTerm regions=field(&c,kernel,1);
    if (tc_kind(terms,regions)!=TC_EXPRESSION || tc_length(terms,regions)>TISA_MAX_REGIONS) {
        refuse(&c,"expected a list of at most nine regions");
        return false;
    }
    for (uint32_t j=0;j<tc_length(terms,regions);++j) {
        TcTerm decl=field(&c,regions,j);
        bool read=form(&c,decl,"Read",2) || form(&c,decl,"ReadMin",3);
        if (!read && !form(&c,decl,"Write",2) && !form(&c,decl,"WriteMin",3)) {
            refuse(&c,"unrecognized region mode"); break;
        }
        TcTerm width=field(&c,decl,1), name=field(&c,decl,2);
        unsigned size=form(&c,width,"Byte",0) ? 1 : form(&c,width,"Half",0) ? 4 :
                      form(&c,width,"Word",0) ? 8 : 0;
        if (!size || tc_kind(terms,name)!=TC_STRING) { refuse(&c,"invalid region declaration"); break; }
        uint64_t minimum=0;
        if (tc_length(terms,decl)==4 &&
            (!number(&c,field(&c,decl,3),&minimum) || minimum>UINT32_MAX/size)) {
            refuse(&c,"region's minimum byte length does not fit"); break;
        }
        for (uint32_t k=0;k<j;++k)
            if (out->names[k]==name) refuse(&c,"duplicate region name");
        out->names[j]=name;
        out->widths[j]=size;
        out->program.regions[j]=(TcIsaRegionDecl){.region_id=(uint8_t)j,
            .mode=read ? TISA_CAP_RO : TISA_CAP_RW,.align_bytes=size,
            .min_byte_len=(uint32_t)(size*minimum)};
        ++out->program.nregions;
    }
    out->program.root=commands(&c,field(&c,kernel,2));
    if (c.failed || !tisa_admit(&out->program,NULL,error,capacity)) {
        tc_words_free(out);
        return false;
    }
    return true;
}
