/* The default CLI and embedded sessions drive the same kernel. Each session
   owns its naming and proof registries, scratch caches and Transform store. */
typedef union MgAllocation MgAllocation;
union MgAllocation {
  struct { MgAllocation *before, *after; } links;
  max_align_t alignment;
};
typedef struct {
  Occ  prim_sig_occs[sizeof(setmm_primitive_types)];
  Term prim_types[sizeof(setmm_primitive_types)];
  uint32_t dk_thm_seq;
  size_t dk_items_len, dk_items_cap;
  struct DkEmitItem *dk_items;
  const char *g_emit_dk_path;
  struct PtrChunk *ptr_chunks;
  struct SxChunk *sx_chunks;
  uint64_t stat_rule_fires[9];
  struct PfChunk *pf_chunks;
  uint64_t stat_total_tc_fires;
  uint32_t nprims;
  struct OpSlot *op_cache;
  Term small_ints[64];
  int C_INT_ZERO,C_INT_DIGIT[2],C_SUCCESSOR,S_INDEX;
  int R_SUCC[3],R_LT_ZERO[2],R_LT_ADJ,R_LT_LIFT[2][2],R_NTH_ZERO[2],R_NTH_NEXT[2];
  size_t nmeta_cap;
  struct NodeMeta *NMETA;
  uint64_t next_decl_seq;
  size_t sym_tab_cap;
  uint32_t *sym_tab;
  uint32_t nsyms, capsyms;
  struct MgSym *syms;
  Term T_TP_PROP, T_TP_SET, T_TPLN, T_TMLN, T_CTX_EMPTY;
  int R_SUB_BIRTH, R_SUB_USE_HYP, R_ACT_GATE;
  int R_TERM_LAM, R_PROOF_LAM, R_TYPE_APP, R_TYPE_LAM;
  int R_HYP, R_KNOWN, R_TERM_APP, R_PROOF_APP;
  int C_WRAP, R_WRAP_ZERO, R_WRAP_NEXT;
  int R_DECL_PARAM, R_DECL_DEF, R_DECL_AXIOM, R_THM_IMPORT;
  int R_PROP_BASE, R_PROP_TALL;
  int R_TY_DB, R_TY_PRIM, R_TY_NAME, R_TY_AP, R_TY_TAP, R_TY_LAM, R_TY_TLAM, R_TY_IMP, R_TY_ALL;
  int R_WF_PROP, R_WF_BASE, R_WF_VAR, R_WF_ARR;
  int C_ACT_REQ, C_ACT_COMMIT;
  int C_HANDLE, C_SUB_MARK, C_SUB_HYP, C_SUB_AUTH;
  int C_HELPER_TP_INST0, C_HELPER_TM_INST0, C_HELPER_TINST0;
  int C_HELPER_TPL_SHIFT1, C_HELPER_TML_SHIFT1;
  int C_HELPER_CONV, C_HELPER_LT, C_HELPER_TPL_LOOKUP, C_HELPER_TML_LOOKUP;
  int C_SIG_PRIM, C_SIG_TERM, C_KNOWN_THM;
  int C_PLAIN_WF, C_HAS_TYPE, C_IS_PROP, C_THM;
  int C_TPLN, C_TPLC, C_TMLN, C_TMLC, C_CTX;
  int C_TM_IMP, C_TM_ALL, C_TM_TAP, C_TM_TLAM, C_TM_TALL;
  int C_TM_DB, C_TM_NAME, C_TM_PRIM, C_TM_AP, C_TM_LAM;
  int C_TP_PROP, C_TP_BASE, C_TP_VAR, C_TP_ARR, C_TP_ALL;
  int S_INT, S_NAME, S_TP, S_TM, S_TPL, S_TML, S_CTX, S_SIG, S_HELPER, S_THM, S_HANDLE;
  int selected_profile;
  bool g_live;
  bool g_allow_imports;
  bool g_allow_axioms;
  uint64_t g_sx_int_max;
  const char *g_sx_buf_end;
  size_t ml_size, ml_cap, ml_syn_cap, ml_occ_cap, ml_proofs;
  uint32_t *ml_syntax, *ml_occs;
  struct MgLiveRow *ml_rows;
  size_t ml_hash_cap,ml_hash_len;
  struct MgHashCell *ml_hashes;
  TcWorld *world;
  MgAllocation *allocations;
  TcGuestValue *reply;
  size_t reply_count, reply_cap;
  jmp_buf *handler;
  uintptr_t stack_low,stack_high;
  bool poisoned;
} MgSession;

static MgSession mg_cli = {
  .g_sx_int_max=INT32_MAX,.g_allow_axioms=true,.g_allow_imports=true,.next_decl_seq=1
};
static _Thread_local MgSession *mg = &mg_cli;

static _Noreturn void mg_resource_error(void) {
  if (mg->handler) { mg->poisoned=true; longjmp(*mg->handler,1); }
  exit(TC_STACK_GUARD_EXIT);
}

/* Keep transient allocations reachable when a resource failure unwinds the
   active operation. Teardown can then reclaim both completed and interrupted
   requests without enumerating their stack-local workspaces. */
static void *mg_realloc(void *ptr,size_t bytes) {
  if (mg==&mg_cli) {
    void *p=realloc(ptr,bytes);
    if (!p && bytes) mg_resource_error();
    return p;
  }
  if (bytes>SIZE_MAX-sizeof(MgAllocation)) mg_resource_error();
  MgAllocation *old=ptr ? (MgAllocation *)ptr-1 : NULL;
  MgAllocation *before=old ? old->links.before : NULL;
  MgAllocation *after=old ? old->links.after : mg->allocations;
  MgAllocation *p=realloc(old,sizeof(*p)+bytes);
  if (!p) mg_resource_error();
  p->links.before=before; p->links.after=after;
  if (before) before->links.after=p; else mg->allocations=p;
  if (after) after->links.before=p;
  return p+1;
}

static void *mg_malloc(size_t bytes) { return mg_realloc(NULL,bytes); }

static void *mg_calloc(size_t count,size_t bytes) {
  if (bytes && count>SIZE_MAX/bytes) mg_resource_error();
  if (mg==&mg_cli) {
    void *p=calloc(count,bytes);
    if (!p && count && bytes) mg_resource_error();
    return p;
  }
  void *p=mg_malloc(count*bytes);
  memset(p,0,count*bytes);
  return p;
}

static void mg_free(void *ptr) {
  if (!ptr) return;
  if (mg==&mg_cli) { free(ptr); return; }
  MgAllocation *p=(MgAllocation *)ptr-1;
  if (p->links.before) p->links.before->links.after=p->links.after;
  else mg->allocations=p->links.after;
  if (p->links.after) p->links.after->links.before=p->links.before;
  free(p);
}

static char *mg_strdup(const char *text) {
  size_t n=strlen(text)+1;
  char *out=mg_malloc(n);
  return memcpy(out,text,n);
}


static inline void mg_stack_room(void) {
  if (!mg->handler) return;
  uintptr_t here=(uintptr_t)__builtin_frame_address(0);
  if (here<mg->stack_low || here>=mg->stack_high || here-mg->stack_low<65536)
    mg_resource_error();
}
