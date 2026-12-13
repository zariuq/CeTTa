/* Megalodon's mathematical identities (mathdata.ml seo_tp, tm_hashroot;
   syntax.ml tm_beta_eta_exeq_norm, ptm_lam_id and ptm_all_id). Evaluate
   these on resident Transform addresses after the type/proposition check. */
#include "tc_sha256.h"
typedef struct { uint8_t bytes[32]; } MgContent;

static void ml_be32(uint8_t dst[4], uint32_t v) {
  dst[0]=(uint8_t)(v>>24); dst[1]=(uint8_t)(v>>16);
  dst[2]=(uint8_t)(v>>8); dst[3]=(uint8_t)v;
}

static MgContent ml_digest(const uint8_t *bytes, size_t n) {
  MgContent r;
  tc_sha256(bytes,n,r.bytes);
  return r;
}

static MgContent ml_hash_index(uint32_t n) {
  uint8_t raw[8]={0,0,0,1};
  ml_be32(raw+4,n);
  return ml_digest(raw,sizeof(raw));
}

static MgContent ml_hash_tag(MgContent a, uint32_t tag) {
  uint8_t raw[40]={0,0,0,8};
  ml_be32(raw+4,tag); memcpy(raw+8,a.bytes,32);
  return ml_digest(raw,sizeof(raw));
}

static MgContent ml_hash_pair(MgContent a, MgContent b) {
  uint8_t raw[68]={0,0,0,7};
  memcpy(raw+4,a.bytes,32); memcpy(raw+36,b.bytes,32);
  return ml_digest(raw,sizeof(raw));
}

static bool ml_digest_parse(const char *text, MgContent *out) {
  if (strlen(text)!=64) return false;
  for (size_t i=0;i<32;++i) {
    int a=ml_nibble(text[2*i]), b=ml_nibble(text[2*i+1]);
    if (a<0 || b<0) return false;
    out->bytes[i]=(uint8_t)(a*16+b);
  }
  return true;
}

static bool ml_symbol_digest(uint32_t id, MgContent *out) {
  if (!id || id>mg->nsyms || !mg->syms[id].has_term) return false;
  if (mg->syms[id].live_content) { memcpy(out->bytes,mg->syms[id].live_digest,32); return true; }
  /* Such names are available only in the independently admitted startup
     signature, or from a definition whose contents were already checked. */
  return ml_digest_parse(mg->syms[id].text,out);
}

typedef struct {
  uint8_t *bytes;
  size_t len, cap;
  unsigned pending, word;
} MgTypeBits;

static void ml_bits(MgTypeBits *w, unsigned width, uint32_t x) {
  w->word |= x << w->pending;
  w->pending += width;
  while (w->pending >= 8) {
    w->bytes=ml_reserve(w->bytes,&w->cap,w->len,1);
    w->bytes[w->len++]=(uint8_t)w->word;
    w->word >>= 8; w->pending -= 8;
  }
}

static bool ml_varbits(MgTypeBits *w, uint32_t i) {
  if (i<4) { ml_bits(w,2,0); ml_bits(w,2,i); }
  else if (i<20) { ml_bits(w,2,1); ml_bits(w,4,i-4); }
  else if (i<276) { ml_bits(w,2,2); ml_bits(w,8,i-20); }
  else if (i<65536) { ml_bits(w,2,3); ml_bits(w,16,i); }
  else return false;
  return true;
}

static bool ml_type_bits(Term t, MgTypeBits *w) {
  mg_stack_room();
  uint8_t k; uint32_t h; int n; const Term *a;
  tc_node(t,&k,&h,&n,&a);
  if ((int)h==mg->C_TP_PROP) { ml_bits(w,2,1); return true; }
  if ((int)h==mg->C_TP_ARR) { ml_bits(w,2,0); return ml_type_bits(a[0],w) && ml_type_bits(a[1],w); }
  if ((int)h==mg->C_TP_BASE) { ml_bits(w,2,2); return ml_varbits(w,int_val(a[0])); }
  if ((int)h==mg->C_TP_VAR) { ml_bits(w,3,3); return ml_varbits(w,int_val(a[0])); }
  if ((int)h==mg->C_TP_ALL) { ml_bits(w,3,7); return ml_type_bits(a[0],w); }
  return false;
}

/* Source identity expands these distinguished polymorphic instances even
   when a mathematics document represents the operator by its content name. */
static Term ml_special_instance(uint32_t name, Term type) {
  static const char *const names[]={
    "912ad2cdc2d23bb8aa0a5070945f2a90976a948b0e8308917244591f3747f099",
    "5a6af35fb6d6bea477dd0f822b8e01ca0d57cc50dfd41744307bc94597fdaa4a",
    "7966a66a9bb198103c2a540ccd5ebebdff33c10843cc10eebfc98715e142989c"
  };
  MgContent id, expect;
  if (!ml_symbol_digest(name,&id)) return 0;
  size_t kind=0;
  while (kind<3) {
    ml_digest_parse(names[kind],&expect);
    if (!memcmp(expect.bytes,id.bytes,32)) break;
    ++kind;
  }
  if (kind==3) return 0;
  Term d0=mk_tm_db(0),d1=mk_tm_db(1),d2=mk_tm_db(2), prop=mg->T_TP_PROP;
  if (kind==0) {
    Term left=mk_tm_all(type,mk_tm_imp(mk_tm_ap(d2,d0),d1));
    return mk_tm_lam(mk_tp_arr(type,prop),mk_tm_all(prop,mk_tm_imp(left,d0)));
  }
  Term pred=mk_tp_arr(type,mk_tp_arr(type,prop));
  Term fst=mk_tm_ap(mk_tm_ap(d0,d2),d1), snd=mk_tm_ap(mk_tm_ap(d0,d1),d2);
  Term body=mk_tm_all(pred,mk_tm_imp(fst,snd));
  if (kind==2) {
    if (mg->selected_profile==PROF_HF) {
      uint32_t neg=sym_intern("058f630dd89cad5a22daa56e097e3bdf85ce16ebd3dbf7994e404e2a98800f7f");
      body=mk_tm_ap(mk_tm_name(neg),body);
    } else body=mk_tm_imp(body,mk_tm_all(prop,d0));
  }
  return mk_tm_lam(type,mk_tm_lam(type,body));
}

static Term ml_expand(Term t) {
  mg_stack_room();
  if (!meta_of(t)->has_name) return t;
  Term memo=op_cache_get(OP_CONTENT_EXPAND,t,0,0,0);
  if (memo) return memo;
  uint8_t k; uint32_t h; int n; const Term *args;
  tc_node(t,&k,&h,&n,&args);
  Term a=n>0?args[0]:0, b=n>1?args[1]:0, out=t;
  if ((int)h==mg->C_TM_AP) out=mk_tm_ap(ml_expand(a),ml_expand(b));
  else if ((int)h==mg->C_TM_IMP) out=mk_tm_imp(ml_expand(a),ml_expand(b));
  else if ((int)h==mg->C_TM_ALL) out=mk_tm_all(a,ml_expand(b));
  else if ((int)h==mg->C_TM_LAM) out=mk_tm_lam(a,ml_expand(b));
  else if ((int)h==mg->C_TM_TLAM) out=mk_tm_tlam(ml_expand(a));
  else if ((int)h==mg->C_TM_TALL) out=mk_tm_tall(ml_expand(a));
  else if ((int)h==mg->C_TM_TAP) {
    uint32_t head; tc_node(a,&k,&head,&n,&args);
    Term special=(int)head==mg->C_TM_NAME ? ml_special_instance(meta_of(args[0])->uval,b) : 0;
    out=special ? special : mk_tm_tap(ml_expand(a),b);
  }
  op_cache_put(OP_CONTENT_EXPAND,t,0,0,0,out);
  return out;
}

/* Terms and types in this cache are immutable and fully formed. A failed
   hash (e.g. a local parameter with no stock identity) is never cached. */
typedef struct MgHashCell { Term key; MgContent value; } MgHashCell;

static bool ml_hash_root(Term t, MgContent *out);
static bool ml_hash_new(Term t, MgContent *out) {
  if (tc_sort_of(t)==mg->S_TP) {
    MgTypeBits w={0};
    bool ok=ml_type_bits(t,&w);
    if (ok) {
      if (w.pending) ml_bits(&w,8-w.pending,0);
      *out=ml_hash_tag(ml_digest(w.bytes,w.len),64);
    }
    mg_free(w.bytes);
    return ok;
  }
  uint8_t k; uint32_t h; int n; const Term *args;
  tc_node(t,&k,&h,&n,&args);
  Term a=n>0?args[0]:0,b=n>1?args[1]:0;
  MgContent l,r;
  if ((int)h==mg->C_TM_NAME) {
    uint32_t id=meta_of(a)->uval;
    if (ml_symbol_digest(id,out)) return true;
    /* The stock HF neq expansion can introduce the distinguished negation
       reference even when that opaque name was absent from the source term. */
    return ml_digest_parse(mg->syms[id].text,out);
  }
  if ((int)h==mg->C_TM_DB || (int)h==mg->C_TM_PRIM) {
    *out=ml_hash_tag(ml_hash_index(int_val(a)),(int)h==mg->C_TM_DB ? 97 : 96);
    return true;
  }
  unsigned tag;
  if ((int)h==mg->C_TM_AP) tag=98;
  else if ((int)h==mg->C_TM_LAM) tag=99;
  else if ((int)h==mg->C_TM_IMP) tag=100;
  else if ((int)h==mg->C_TM_ALL) tag=101;
  else if ((int)h==mg->C_TM_TAP) tag=102;
  else if ((int)h==mg->C_TM_TLAM) tag=103;
  else if ((int)h==mg->C_TM_TALL) tag=104;
  else return false;
  if (!ml_hash_root(a,&l)) return false;
  if (n==2) {
    if (!ml_hash_root(b,&r)) return false;
    l=ml_hash_pair(l,r);
  }
  *out=ml_hash_tag(l,tag);
  return true;
}

static bool ml_hash_root(Term t, MgContent *out) {
  mg_stack_room();
  size_t slot=0;
  if (mg->ml_hash_cap) {
    slot=int_bucket(t,mg->ml_hash_cap);
    while (mg->ml_hashes[slot].key) {
      if (mg->ml_hashes[slot].key==t) { *out=mg->ml_hashes[slot].value; return true; }
      slot=(slot+1)&(mg->ml_hash_cap-1);
    }
  }
  if (!ml_hash_new(t,out)) return false;
  if (mg->ml_hash_len*2>=mg->ml_hash_cap) {
    size_t cap=mg->ml_hash_cap?mg->ml_hash_cap*2:128;
    MgHashCell *m=got(mg_calloc(cap,sizeof(*m)),"identity cache");
    for (size_t i=0;i<mg->ml_hash_cap;i++) if (mg->ml_hashes[i].key) {
      size_t j=int_bucket(mg->ml_hashes[i].key,cap);
      while (m[j].key) j=(j+1)&(cap-1);
      m[j]=mg->ml_hashes[i];
    }
    mg_free(mg->ml_hashes); mg->ml_hashes=m; mg->ml_hash_cap=cap;
  }
  slot=int_bucket(t,mg->ml_hash_cap);
  while (mg->ml_hashes[slot].key) slot=(slot+1)&(mg->ml_hash_cap-1);
  mg->ml_hashes[slot]=(MgHashCell){t,*out}; ++mg->ml_hash_len;
  return true;
}

static bool ml_content_id(Term t, bool definition, MgContent *out) {
  uint32_t levels=0;
  uint8_t k; uint32_t h; int n; const Term *args;
  for (;;) {
    tc_node(t,&k,&h,&n,&args);
    if ((int)h!=(definition ? mg->C_TM_TLAM : mg->C_TM_TALL)) break;
    t=args[0]; ++levels;
  }
  Term norm=tm_nf(ml_expand(t));
  if (!ml_hash_root(norm,out)) return false;
  while (levels--) *out=ml_hash_tag(*out,definition ? 103 : 104);
  return true;
}
