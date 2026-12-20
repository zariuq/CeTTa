/* All guest-specific mutable data belongs to the selected Dedukti session. */
#define OP_CACHE_SIZE (1u << 17)

#define DK_MAX_MODULES 256

#define MAX_RULE_PVARS 32

#define MAX_RULE_ARGS  16

typedef struct {
  uint32_t head_sym;
  uint32_t nargs;
  uint32_t npvars;
  Term     pats[MAX_RULE_ARGS];
  Term     rhs;
} DkRule;

typedef struct {
  Term    term[MAX_RULE_PVARS];
  uint8_t under_binders[MAX_RULE_PVARS];
} PatMatch;

typedef enum { DK_STATIC, DK_DEFINABLE, DK_DEFINITION, DK_THEOREM, DK_INJECTIVE } DkDeclKind;

typedef struct {
  char    *text;
  uint32_t len, hash, module;
  bool is_private;
  Term     nterm;
  bool     declared;
  DkDeclKind kind;
  uint64_t revision;
  Occ      const_occ; /* CONST_TYPE(nterm, tp) in protected SPACE_SIG */
  Occ      def_occ;   /* DEFINABLE(nterm) in protected SPACE_SIG (0 if static) */
  Term     tp;
  Term     def; /* non-zero for := definitions */
  DkRule  *rules;
  uint32_t nrules, caprules;
} DkSym;

typedef struct {
  uint32_t fv;       /* 1 + max free DB index, 0 if closed */
  uint32_t uval;     /* integer value for S_INT or sym_id for S_NAME */
  Term     whnf;     /* cached WHNF for closed terms */
  uint32_t whnf_gen; /* generation of cached WHNF */
  Term     normal;
  uint32_t normal_gen;
  Term     shift1;   /* cached shift(0, +1) */
  Occ      head_evidence; /* immutable proof that this application spine starts at a constant */
  uint8_t  init;
  uint8_t  has_pvar; /* 1 if contains C_TM_PVAR or C_TM_JOKER */
} NodeMeta;

typedef struct {
  Term a, b, res;
  uint32_t param;
  int32_t amount;
  uint8_t op;
} OpSlot;

typedef struct { uint32_t index; Term term; } IntTerm;

typedef struct {
  Term ctx, term, expected, inferred;
  Occ typing;
  uint32_t module;
  uint64_t revision;
} DkJudgmentMemo;

typedef union DkAllocation DkAllocation;
union DkAllocation {
  struct { DkAllocation *prev, *next; } links;
  max_align_t alignment;
};
typedef struct {
  int S_INT, S_NAME, S_TM, S_CTX, S_SIG, S_HELPER, S_TYPED;
  int C_TM_TYPE, C_TM_KIND, C_TM_NONE;
  int C_TM_DB, C_TM_CONST, C_TM_PVAR, C_TM_JOKER;
  int C_TM_AP, C_TM_LAM, C_TM_PI;
  int C_CTX_NIL, C_CTX_CONS, C_CTX_PATTERN, C_CTX_EQUAL;
  int C_PATTERN_SCOPE, C_SUBPATTERN, C_CONST_HEAD;
  int R_HEAD_CONST, R_HEAD_APP;
  int R_SCOPE_START, R_SUB_START, R_SUB_FUN, R_SUB_ARG, R_SCOPE_OBLIGATION, R_SCOPED_ADMIT;
  int C_TYPED;
  int C_IS_SORT, C_DOM_SORT;
  int C_DECLARED, C_CONST_TYPE, C_DEFINABLE;
  int C_HELPER_CTX_LOOKUP, C_HELPER_SUBST0, C_HELPER_CONV;
  int R_DECL_STATIC, R_DECL_DEF;
  int R_SORT, R_CONST, R_VAR, R_PI, R_LAM, R_LAM_UNTYPED, R_APP, R_CONV, R_REWRITE_ADMIT;
  Term T_TYPE, T_KIND, T_NONE, T_CTX_NIL;
  Occ OCC_IS_SORT_TYPE, OCC_IS_SORT_KIND, OCC_DOM_TYPE, OCC_DOM_KIND;
  uint64_t stat_rule_fires[9];
  uint32_t g_whnf_gen;
  uint64_t g_theory_revision;
  bool g_bounded, g_exhausted;
  uint64_t g_remaining;
  const char *g_no_verdict;
  DkSym *syms;
  uint32_t nsyms, capsyms;
  uint32_t *sym_tab;
  size_t sym_tab_cap;
  NodeMeta *NMETA;
  size_t nmeta_cap;
  IntTerm *int_terms;
  size_t int_terms_cap, int_terms_count;
  char *g_modules[DK_MAX_MODULES];
  uint32_t g_nmodules;
  uint32_t g_cur_module;
  DkJudgmentMemo *typing_memo;
  size_t typing_memo_cap, typing_memo_used;
  uint64_t typing_memo_revision;
  uint32_t typing_memo_module;
  bool g_live;
  const char *g_live_module;
  OpSlot op_cache[OP_CACHE_SIZE];
  bool g_eta;
  bool g_complete_matching;
  bool g_strict_lf;
  bool g_allow_static_rules;
  bool g_pvar_tp_inferred[MAX_RULE_PVARS];
  jmp_buf *boundary;
  bool poisoned;
  uintptr_t stack_low,stack_high;
  DkAllocation *allocations;
} DkKernel;

static _Thread_local DkKernel *dk;
