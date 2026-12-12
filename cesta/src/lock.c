#define _POSIX_C_SOURCE 200809L
#include "lock.h"
#include "diagnose.h"
#include "digest.h"
#include "pp.h"
#include "sema.h"

#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

CeText ce_builtin_CPPGNUGrammar(void);
bool ce_builtin_dialect(CeGrammar *g, bool gnu, bool clang, CeError *error);

static bool head(const CeAtom *a, const char *word) {
    return a && a->kind == CE_ATOM_LIST && a->len &&
           a->items[0]->kind == CE_ATOM_SYMBOL && ce_is(a->items[0]->text,word);
}

static bool symbol(const CeAtom *a, const char *word) {
    return a && a->kind == CE_ATOM_SYMBOL && ce_is(a->text,word);
}

static const CeAtom *part(const CeAtom *list, const char *word) {
    for (size_t i = 1; list && list->kind == CE_ATOM_LIST && i < list->len; ++i)
        if (head(list->items[i],word)) return list->items[i];
    return NULL;
}

static bool is_reg_file(const char *path) {
    struct stat st;
    return !stat(path,&st) && S_ISREG(st.st_mode);
}

static int cmp_str_ptr(const void *a, const void *b) {
    return strcmp(*(const char *const *)a,*(const char *const *)b);
}

static bool digest_chunk(CeDigest *d, const char *tag, const void *bytes, size_t len) {
    char hdr[64];
    int n = snprintf(hdr,sizeof hdr,"%s:%zu:",tag,len);
    return n > 0 && (size_t)n < sizeof hdr &&
           ce_digest_update(d,hdr,(size_t)n) &&
           (len == 0 || ce_digest_update(d,bytes,len)) &&
           ce_digest_update(d,"\n",1);
}

static bool digest_file_list(CeArena *arena, const char *domain,
                             const char **paths, size_t npaths,
                             char out_hex[65], CeError *error) {
    CeDigest d; ce_digest_init(&d);
    if (!ce_digest_update(&d,domain,strlen(domain)) || !ce_digest_update(&d,"\n",1))
        return ce_error(error,0,"digest failure");
    if (npaths > 1) qsort(paths,npaths,sizeof(*paths),cmp_str_ptr);
    for (size_t i = 0; i < npaths; ++i) {
        if (i > 0 && !strcmp(paths[i],paths[i-1])) continue;
        CeText bytes = {0};
        if (!ce_read_file(arena,paths[i],&bytes,error)) return false;
        if (!digest_chunk(&d,"path",paths[i],strlen(paths[i])) ||
            !digest_chunk(&d,"bytes",bytes.data,bytes.len))
            return ce_error(error,0,"digest input overflow for %s",paths[i]);
    }
    ce_digest_finish(&d,out_hex);
    return true;
}

static const char *const abi_kinds[CE_T_KINDS] = {
    [CE_T_VOID]="void",[CE_T_BOOL]="bool",[CE_T_CHAR]="char",[CE_T_SCHAR]="schar",[CE_T_UCHAR]="uchar",
    [CE_T_SHORT]="short",[CE_T_USHORT]="ushort",[CE_T_INT]="int",[CE_T_UINT]="uint",[CE_T_LONG]="long",
    [CE_T_ULONG]="ulong",[CE_T_LLONG]="llong",[CE_T_ULLONG]="ullong",[CE_T_INT128]="int128",
    [CE_T_UINT128]="uint128",[CE_T_FLOAT]="float",[CE_T_DOUBLE]="double",[CE_T_LDOUBLE]="ldouble",
    [CE_T_FLOAT32]="float32",[CE_T_FLOAT64]="float64",[CE_T_FLOAT128]="float128",[CE_T_FLOAT32X]="float32x",
    [CE_T_FLOAT64X]="float64x",[CE_T_FLOAT16]="float16",[CE_T_BFLOAT16]="bfloat16"
};

static void abi_text(FILE *file, CeText t) {
    CeAtom atom = {.kind=CE_ATOM_TEXT,.text=t};
    ce_atom_write(&atom,file);
}

typedef struct { const CeEntity **tags; size_t len; bool *seen; size_t limit; } AbiRecords;

static void abi_struct_type(CeSema *sema, FILE *file, const CeType *t, bool param,
                            AbiRecords *records, unsigned depth);

static void abi_record_layout(CeSema *sema, FILE *file, const CeEntity *tag,
                              AbiRecords *records, unsigned depth) {
    fprintf(file,"%llu %u",tag->record->size,tag->record->align);
    for (size_t j = 0; j < tag->record->nmembers; ++j) {
        const CeMember *m = &tag->record->members[j];
        fputs(" (field ",file); abi_text(file,m->name);
        fprintf(file," %llu %u %u ",m->offset,m->bit_offset,m->bitfield ? m->bit_width : 0);
        abi_struct_type(sema,file,m->type,false,records,depth+1);
        fputc(')',file);
    }
}

static void abi_struct_type(CeSema *sema, FILE *file, const CeType *t, bool param,
                            AbiRecords *records, unsigned depth) {
    if (!t || depth > 64) { fputs("unknown",file); return; }
    static const char *const qnames[] = {"const","volatile","restrict","atomic"};
    static const unsigned qbits[] = {CE_Q_CONST,CE_Q_VOLATILE,CE_Q_RESTRICT,CE_Q_ATOMIC};
    unsigned quals = param ? 0 : t->qualifiers, wrapped = 0;
    for (size_t k = 0; k < 4; ++k) if (quals & qbits[k]) { fprintf(file,"(%s ",qnames[k]); ++wrapped; }
    if (t->kind == CE_T_POINTER) {
        fputs("(pointer ",file); abi_struct_type(sema,file,t->base,false,records,depth+1); fputc(')',file);
    } else if (t->kind == CE_T_ARRAY) {
        fprintf(file,"(array %lld ",t->length); abi_struct_type(sema,file,t->base,false,records,depth+1); fputc(')',file);
    } else if (t->kind == CE_T_COMPLEX) {
        fputs("(complex ",file); abi_struct_type(sema,file,t->base,false,records,depth+1); fputc(')',file);
    } else if (t->kind == CE_T_FUNCTION) {
        fputs("(function ",file); abi_struct_type(sema,file,t->base,false,records,depth+1); fputs(" (",file);
        for (size_t i = 0; i < t->nparameters; ++i) {
            if (i) fputc(' ',file);
            abi_struct_type(sema,file,t->parameters[i],true,records,depth+1);
        }
        fprintf(file,") %s %s)",t->variadic ? "variadic" : "fixed",t->prototype ? "prototype" : "unprototyped");
    } else if (t->kind == CE_T_ENUM) {
        unsigned integer = ce_type_integer_kind(t);
        fputs(integer < CE_T_KINDS && abi_kinds[integer] ? abi_kinds[integer] : "enum",file);
    } else if (t->kind == CE_T_STRUCT || t->kind == CE_T_UNION) {
        const CeEntity *tag = t->tag;
        bool complete = tag && tag->record && tag->record->complete;
        fprintf(file,"(%s ",t->kind == CE_T_STRUCT ? "struct" : "union");
        if (tag && tag->name.len) {
            abi_text(file,tag->name);
            if (complete && tag->id <= records->limit && !records->seen[tag->id]) {
                records->seen[tag->id] = true;
                records->tags[records->len++] = tag;
            }
        } else {
            fputs("\"\"",file);
            if (complete) { fputc(' ',file); abi_record_layout(sema,file,tag,records,depth+1); }
        }
        fputc(')',file);
    } else {
        fputs(t->kind < CE_T_KINDS && abi_kinds[t->kind] ? abi_kinds[t->kind] : "unknown",file);
    }
    while (wrapped--) fputc(')',file);
}

static bool is_system_origin(const CePPResult *pp, const CeEntity *e) {
    if (!e || !e->declaration) return true;
    const CePPOrigin *origin = ce_pp_origin(pp,e->declaration->offset);
    if (!origin || !origin->file || origin->file[0] == '<') return true;
    for (size_t i = 0; i < pp->ndependencies; ++i)
        if (ce_same_file(pp->dependencies[i].file,origin->file))
            return pp->dependencies[i].system;
    return false;
}

static bool abi_constant_name(const char *name) {
    const char *letters = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_";
    return *name && strchr(letters,*name) &&
        name[strspn(name,"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_0123456789")] == 0;
}

static bool abi_check_pragmas(CeText preprocessed, const char *package, CeError *error) {
    /* Phase 4 emits active directives at the start of a line, including
       directives produced by _Pragma. The layout model ignores them. */
    unsigned char *end = preprocessed.data + preprocessed.len;
    for (unsigned char *line = preprocessed.data; line < end;) {
        unsigned char *newline = memchr(line,'\n',(size_t)(end-line));
        if (!newline) newline = end;
        const char prefix[] = "#pragma ";
        const size_t prefix_len = sizeof(prefix)-1;
        if ((size_t)(newline-line) > prefix_len && !memcmp(line,prefix,prefix_len)) {
            unsigned char *name = line+prefix_len;
            const unsigned char *after = name;
            while (after < newline && *after != ' ' && *after != '\t' && *after != '(')
                ++after;
            CeText directive = {name,(size_t)(after-name)};
            if (ce_is(directive,"pack") || ce_is(directive,"ms_struct") ||
                ce_is(directive,"scalar_storage_order") || ce_is(directive,"options"))
                return ce_error(error,0,"package %s: ABI lock does not model #pragma %.*s",
                                package,(int)directive.len,directive.data);
        }
        line = newline == end ? end : newline+1;
    }
    return true;
}

static bool compute_abi_hash(CeArena *arena, const char *compiler,
                             const CePackageSpec *spec,
                             char abi_name[64], char abi_hex[65], CeError *error) {
    for (size_t i = 0; i < spec->nabi_constants; ++i)
        if (!abi_constant_name(spec->abi_constants[i]))
            return ce_error(error,0,"package %s: abi-constants requires C identifiers",spec->name);
    for (size_t i = 0; i < spec->nflags; ++i) {
        const char *flag = spec->flags[i];
        if (!strcmp(flag,"-fshort-enums") || !strcmp(flag,"-fpack-struct") ||
            !strncmp(flag,"-fpack-struct=",14))
            return ce_error(error,0,"package %s: ABI lock does not model %s",spec->name,flag);
    }
    char *src_buf = NULL; size_t src_len = 0;
    FILE *src_stream = open_memstream(&src_buf,&src_len);
    if (!src_stream) return ce_error(error,0,"out of memory");
    if (!spec->nheaders) {
        fputs("typedef int __cesta_pkg_probe;\n",src_stream);
    } else {
        for (size_t i = 0; i < spec->nheaders; ++i)
            fprintf(src_stream,"#include \"%s\"\n",spec->headers[i]);
    }
    for (size_t i = 0; i < spec->nabi_constants; ++i)
        fprintf(src_stream,"enum { __cesta_abi_constant_%zu = %s };\n",i,spec->abi_constants[i]);
    if (fclose(src_stream)) { free(src_buf); return ce_error(error,0,"cannot prepare package ABI probe"); }
    CeText source = ce_text(arena,src_buf,src_len);
    free(src_buf);

    size_t cap = 12 + spec->nincludes * 2 + spec->nflags;
    char **args = ce_alloc(arena,cap * sizeof(*args));
    size_t n = 0;
    args[n++] = "--cc"; args[n++] = (char *)compiler;
    args[n++] = "-I"; args[n++] = ".";
    for (size_t i = 0; i < spec->nincludes; ++i) {
        args[n++] = "-I"; args[n++] = spec->includes[i];
    }
    bool has_std = false;
    for (size_t i = 0; i < spec->nflags; ++i) {
        args[n++] = spec->flags[i];
        has_std |= !strncmp(spec->flags[i],"-std=",5);
    }
    if (!has_std) args[n++] = "-std=c11";
    args[n++] = "-x"; args[n++] = "c";
    char *identity = ce_format(arena,"%s.c",spec->name);
    args[n++] = identity;

    CePPResult pp = {0}; CeGrammar grammar = {0}; CeTokens tokens = {0};
    CeDFA dfa = {0}; CeLR lr = {0}; CeForest forest = {.root=-1};
    CeSema sema = {0}; bool sema_ready = false, ok = false; CeTree *tree = NULL;
    char *layout = NULL; size_t layout_len = 0;

    if (!ce_pp_run_source(ce_builtin_CPPGNUGrammar(),(int)n,args,source,false,&pp,error)) goto done;
    if (!abi_check_pragmas(pp.text,spec->name,error)) goto done;
    if (!ce_builtin_dialect(&grammar,true,pp.clang,error) ||
        !ce_dfa_prepare(&grammar,&dfa,error) ||
        !ce_lr_prepare(&grammar,grammar.entries[0],&lr,error) ||
        !ce_dfa_lex(&grammar,&dfa,pp.text,&tokens,error) ||
        !ce_lr_parse(&grammar,&lr,&tokens,&forest,error) ||
        !ce_tree_from_forest(&grammar,&forest,&tokens,arena,&tree,error) ||
        !ce_sema_init(&sema,&grammar,pp.text,error)) goto done;
    sema_ready = true; sema.clang = pp.clang;
    sema.abi = ce_abi_predefined((const char *)pp.predefined.data);
    if (!sema.abi) { ce_error(error,0,"package %s: no ABI model for compiler target",spec->name); goto done; }
    if (!ce_bind(&sema,tree,error) || !ce_elaborate(&sema,tree,error)) goto done;

    const CeEntity **constants = spec->nabi_constants
        ? ce_alloc(arena,spec->nabi_constants*sizeof(*constants)) : NULL;
    for (size_t i = 0; i < spec->nabi_constants; ++i) {
        const char *probe = ce_format(arena,"__cesta_abi_constant_%zu",i);
        for (size_t j = 0; j < sema.nentities; ++j) {
            const CeEntity *e = sema.entities[j];
            if (e->kind == CE_ENTITY_ENUMERATOR && e->scope == CE_SCOPE_FILE &&
                ce_is(e->name,probe) && e->value_known) {
                constants[i] = e;
                break;
            }
        }
        if (!constants[i]) {
            ce_error(error,0,"package %s: %s has no integer constant value",
                     spec->name,spec->abi_constants[i]);
            goto done;
        }
    }

    snprintf(abi_name,64,"%s",sema.abi->name);
    FILE *file = open_memstream(&layout,&layout_len);
    if (!file) { ce_error(error,0,"out of memory"); goto done; }
    fputs("(pkg-abi \"cesta-pkg-abi/1\" (target ",file);
    abi_text(file,ce_cstr(arena,sema.abi->name));
    bool unsigned_char = strstr((const char *)pp.predefined.data,"#define __CHAR_UNSIGNED__ 1\n") != NULL;
    fprintf(file,") (char-signed %u) (scalars",unsigned_char ? 0u : 1u);
    for (unsigned k = CE_T_BOOL; k <= CE_T_BFLOAT16; ++k)
        fprintf(file," (%u %u %u %u)",k,sema.abi->size[k],sema.abi->align[k],sema.abi->precision[k]);
    fputs(")\n",file);

    AbiRecords records = {
        .tags = ce_alloc(arena,(sema.nentities + 1) * sizeof(*records.tags)),
        .seen = ce_alloc(arena,(sema.nentities + 1) * sizeof(*records.seen)),
        .limit = sema.nentities
    };
    /* Seed from package typedefs, complete records and external declarations,
       then emit the transitive closure of every referenced complete record (including system
       records such as zlib's z_stream) in canonical structural form. */
    for (size_t i = 0; i < sema.nentities; ++i) {
        CeEntity *e = sema.entities[i];
        if (is_system_origin(&pp,e)) continue;
        if (e->kind == CE_ENTITY_TYPEDEF && e->scope == CE_SCOPE_FILE && e->type) {
            fputs(" (typedef ",file); abi_text(file,e->name); fputc(' ',file);
            abi_struct_type(&sema,file,e->type,false,&records,0);
            fputs(")\n",file);
        } else if ((e->kind == CE_ENTITY_STRUCT || e->kind == CE_ENTITY_UNION) &&
                   e->record && e->record->complete && e->name.len &&
                   e->id <= records.limit && !records.seen[e->id]) {
            records.seen[e->id] = true;
            records.tags[records.len++] = e;
        } else if (e->kind == CE_ENTITY_FUNCTION && e->scope == CE_SCOPE_FILE &&
                   e->linkage == CE_LINKAGE_EXTERNAL && e->type && e->type->kind == CE_T_FUNCTION) {
            fputs(" (fn ",file); abi_text(file,e->name); fputc(' ',file);
            abi_struct_type(&sema,file,e->type,false,&records,0);
            fputs(")\n",file);
        } else if (e->kind == CE_ENTITY_OBJECT && e->scope == CE_SCOPE_FILE &&
                   e->linkage == CE_LINKAGE_EXTERNAL && e->type) {
            fputs(" (object ",file); abi_text(file,e->name); fputc(' ',file);
            abi_struct_type(&sema,file,e->type,false,&records,0);
            fputs(")\n",file);
        } else if (e->kind == CE_ENTITY_ENUMERATOR && e->value_known) {
            fputs(" (enumerator ",file); abi_text(file,e->name);
            fprintf(file," %lld)\n",e->value);
        }
    }
    for (size_t i = 0; i < spec->nabi_constants; ++i) {
        fputs(" (constant ",file);
        abi_text(file,ce_cstr(arena,spec->abi_constants[i]));
        fprintf(file," %lld)\n",constants[i]->value);
    }
    for (size_t i = 0; i < records.len; ++i) {
        const CeEntity *tag = records.tags[i];
        fputs(tag->kind == CE_ENTITY_UNION ? " (union " : " (struct ",file);
        abi_text(file,tag->name); fputc(' ',file);
        abi_record_layout(&sema,file,tag,&records,0);
        fputs(")\n",file);
    }
    fputs(")\n",file);
    if (fclose(file)) { ce_error(error,0,"cannot finish package ABI layout"); goto done; }

    CeDigest d; ce_digest_init(&d);
    if (!digest_chunk(&d,"cesta-pkg-abi/1",layout,layout_len)) {
        ce_error(error,0,"package ABI digest overflow"); goto done;
    }
    ce_digest_finish(&d,abi_hex);
    ok = true;
done:
    free(layout);
    if (sema_ready) ce_sema_free(&sema);
    ce_forest_free(&forest); ce_tokens_free(&tokens); ce_lr_free(&lr); ce_dfa_free(&dfa);
    ce_grammar_free(&grammar); ce_pp_result_free(&pp);
    return ok;
}

static unsigned effective_pins(const CePackageSpec *spec) {
    if (spec->pin_mask) return spec->pin_mask;
    return CE_PIN_SOURCE | CE_PIN_INTERFACE | CE_PIN_ABI | (spec->receipt ? CE_PIN_RECEIPT : 0u);
}

bool ce_lock_compute_package(CeArena *arena, const char *compiler,
                             const CePackageSpec *spec, CePackageLock *out,
                             CeError *error) {
    *out = (CePackageLock){.name=spec->name};
    unsigned pins = effective_pins(spec);
    if (spec->nabi_constants && !(pins & CE_PIN_ABI))
        return ce_error(error,0,"package %s: abi-constants requires an ABI pin",spec->name);
    if (pins & CE_PIN_SOURCE) {
        size_t nsrc = spec->nheaders + spec->nsources;
        const char **src_paths = ce_alloc(arena,(nsrc ? nsrc : 1) * sizeof(*src_paths));
        size_t si = 0;
        for (size_t i = 0; i < spec->nheaders; ++i) src_paths[si++] = spec->headers[i];
        for (size_t i = 0; i < spec->nsources; ++i) src_paths[si++] = spec->sources[i];
        if (!digest_file_list(arena,"cesta-pkg-source/1",src_paths,si,out->source_sha256,error))
            return false;
        out->has_source = true;
    }

    if (pins & CE_PIN_INTERFACE) {
        size_t nif_cap = spec->ninterfaces + spec->nheaders;
        const char **if_paths = ce_alloc(arena,(nif_cap ? nif_cap : 1) * sizeof(*if_paths));
        size_t ii = 0;
        for (size_t i = 0; i < spec->ninterfaces; ++i) if_paths[ii++] = spec->interfaces[i];
        for (size_t i = 0; i < spec->nheaders; ++i) {
            char *beside = ce_format(arena,"%s.ownership",spec->headers[i]);
            if (is_reg_file(beside)) if_paths[ii++] = beside;
        }
        if (!digest_file_list(arena,"cesta-pkg-interface/1",if_paths,ii,out->interface_sha256,error))
            return false;
        out->has_interface = true;
    }

    if (pins & CE_PIN_ABI) {
        if (!compute_abi_hash(arena,compiler,spec,out->abi,out->abi_sha256,error))
            return false;
        out->has_abi = true;
    }

    if ((pins & CE_PIN_RECEIPT) || spec->receipt) {
        if (!spec->receipt)
            return ce_error(error,0,"package %s: (pin receipt) requires a (receipt \"PATH\") clause",spec->name);
        CeText bytes = {0};
        if (!ce_read_file(arena,spec->receipt,&bytes,error)) return false;
        CeDigest d; ce_digest_init(&d);
        if (!ce_digest_update(&d,bytes.data,bytes.len))
            return ce_error(error,0,"receipt digest overflow for %s",spec->receipt);
        ce_digest_finish(&d,out->receipt_sha256);
        out->has_receipt = true;
    }
    return true;
}

bool ce_lock_write(CeArena *arena, const char *lock_path,
                   const CePackageLock *locks, size_t nlocks,
                   CeError *error) {
    char *tmp = ce_format(arena,"%s.XXXXXX",lock_path);
    int fd = mkstemp(tmp);
    FILE *file = fd < 0 ? NULL : fdopen(fd,"w");
    if (!file) {
        if (fd >= 0) { close(fd); unlink(tmp); }
        return ce_error(error,0,"cannot write %s: %s",lock_path,strerror(errno));
    }
    fputs("(cesta lock/1\n",file);
    for (size_t i = 0; i < nlocks; ++i) {
        const CePackageLock *l = &locks[i];
        fprintf(file,"  (package %s\n",l->name);
        if (l->has_abi) fprintf(file,"    (abi \"%s\")\n",l->abi);
        if (l->has_source) fprintf(file,"    (source-sha256 \"%s\")\n",l->source_sha256);
        if (l->has_interface) fprintf(file,"    (interface-sha256 \"%s\")\n",l->interface_sha256);
        if (l->has_abi) fprintf(file,"    (abi-sha256 \"%s\")\n",l->abi_sha256);
        if (l->has_receipt) fprintf(file,"    (receipt-sha256 \"%s\")\n",l->receipt_sha256);
        fputs("  )\n",file);
    }
    fputs(")\n",file);
    bool ok = !ferror(file) && !fchmod(fd,0644);
    ok = fclose(file) == 0 && ok;
    if (ok && rename(tmp,lock_path)) ok = false;
    if (!ok) { unlink(tmp); return ce_error(error,0,"cannot write %s: %s",lock_path,strerror(errno)); }
    return true;
}

static void emit_lock_diag(FILE *json_diags, bool *diag_written, const char *kind,
                           const char *lock_path, const char *pkg,
                           const char *expected, const char *actual, const char *message) {
    if (json_diags) {
        if (*diag_written) fputc(',',json_diags);
        *diag_written = true;
        fputs("{\"severity\":\"error\",\"kind\":",json_diags); ce_json_cstr(json_diags,kind);
        fputs(",\"file\":",json_diags); ce_json_cstr(json_diags,lock_path);
        if (pkg) { fputs(",\"symbol\":",json_diags); ce_json_cstr(json_diags,pkg); }
        if (expected) { fputs(",\"expected\":",json_diags); ce_json_cstr(json_diags,expected); }
        if (actual) { fputs(",\"actual\":",json_diags); ce_json_cstr(json_diags,actual); }
        fputs(",\"message\":",json_diags); ce_json_cstr(json_diags,message);
        fputc('}',json_diags);
    } else {
        fprintf(stderr,"%s: error: %s%s%s\n",lock_path,pkg ? pkg : "",pkg ? ": " : "",message);
        if (expected && actual)
            fprintf(stderr,"  expected: %s\n  actual:   %s\n",expected,actual);
    }
}

static const char *atom_str(CeArena *arena, const CeAtom *entry, const char *key) {
    const CeAtom *p = part(entry,key);
    if (!p || p->len != 2 || p->items[1]->kind != CE_ATOM_TEXT) return NULL;
    char *s = ce_alloc(arena,p->items[1]->text.len + 1);
    memcpy(s,p->items[1]->text.data,p->items[1]->text.len);
    s[p->items[1]->text.len] = 0;
    return s;
}

bool ce_lock_verify(CeArena *arena, const char *lock_path, const char *compiler,
                    const CePackageSpec *specs, size_t nspecs,
                    FILE *json_diags, bool *diag_written,
                    CePackageLock *out_locks, CeError *error) {
    bool local_written = false;
    if (!diag_written) diag_written = &local_written;
    if (!nspecs) return true;
    CeText text = {0}; CeError local = {{0},0};
    if (!ce_read_file(arena,lock_path,&text,&local)) {
        emit_lock_diag(json_diags,diag_written,"lock-missing",lock_path,specs[0].name,NULL,NULL,
                       "missing lockfile; run 'cesta lock' to pin declared packages");
        return ce_error(error,0,"cannot read lockfile %s; run 'cesta lock'",lock_path);
    }
    CeAtom *doc = NULL;
    if (!ce_atom_read(arena,text,&doc,&local) || !head(doc,"cesta") || doc->len < 2 || !symbol(doc->items[1],"lock/1")) {
        emit_lock_diag(json_diags,diag_written,"lock-error",lock_path,NULL,NULL,NULL,
                       "malformed lockfile; expected (cesta lock/1 ...)");
        return ce_error(error,0,"%s: expected (cesta lock/1 ...)",lock_path);
    }
    size_t failures = 0;
    for (size_t i = 0; i < nspecs; ++i) {
        CePackageLock live = {0}; CeError comp_err = {{0},0};
        if (!ce_lock_compute_package(arena,compiler,&specs[i],&live,&comp_err)) {
            emit_lock_diag(json_diags,diag_written,"lock-error",lock_path,specs[i].name,NULL,NULL,comp_err.message);
            ++failures;
            continue;
        }
        if (out_locks) out_locks[i] = live;
        const CeAtom *entry = NULL;
        for (size_t k = 2; k < doc->len; ++k) {
            const CeAtom *item = doc->items[k];
            if (head(item,"package") && item->len >= 2 && item->items[1]->kind == CE_ATOM_SYMBOL &&
                ce_is(item->items[1]->text,specs[i].name)) { entry = item; break; }
        }
        if (!entry) {
            emit_lock_diag(json_diags,diag_written,"lock-missing",lock_path,specs[i].name,NULL,NULL,
                           "package is not pinned in lockfile; run 'cesta lock'");
            ++failures;
            continue;
        }
        const char *pin_abi = atom_str(arena,entry,"abi");
        const char *pin_src = atom_str(arena,entry,"source-sha256");
        const char *pin_if = atom_str(arena,entry,"interface-sha256");
        const char *pin_abi_sha = atom_str(arena,entry,"abi-sha256");
        const char *pin_rec = atom_str(arena,entry,"receipt-sha256");
        if (live.has_abi) {
            if (!pin_abi || strcmp(pin_abi,live.abi)) {
                emit_lock_diag(json_diags,diag_written,"lock-abi-drift",lock_path,specs[i].name,
                               pin_abi ? pin_abi : "(missing)",live.abi,
                               "package target ABI differs from lockfile pin");
                ++failures;
            }
            if (!pin_abi_sha || strcmp(pin_abi_sha,live.abi_sha256)) {
                emit_lock_diag(json_diags,diag_written,"lock-abi-drift",lock_path,specs[i].name,
                               pin_abi_sha ? pin_abi_sha : "(missing)",live.abi_sha256,
                               "package elaborated ABI layout differs from lockfile pin");
                ++failures;
            }
        }
        if (live.has_source && (!pin_src || strcmp(pin_src,live.source_sha256))) {
            emit_lock_diag(json_diags,diag_written,"lock-source-drift",lock_path,specs[i].name,
                           pin_src ? pin_src : "(missing)",live.source_sha256,
                           "package header or source bytes differ from lockfile pin");
            ++failures;
        }
        if (live.has_interface && (!pin_if || strcmp(pin_if,live.interface_sha256))) {
            emit_lock_diag(json_diags,diag_written,"lock-interface-drift",lock_path,specs[i].name,
                           pin_if ? pin_if : "(missing)",live.interface_sha256,
                           "package ownership interface differs from lockfile pin");
            ++failures;
        }
        if (live.has_receipt) {
            if (!pin_rec || strcmp(pin_rec,live.receipt_sha256)) {
                emit_lock_diag(json_diags,diag_written,"lock-receipt-drift",lock_path,specs[i].name,
                               pin_rec ? pin_rec : "(missing)",live.receipt_sha256,
                               "package proof receipt differs from lockfile pin");
                ++failures;
            }
        } else if (pin_rec) {
            emit_lock_diag(json_diags,diag_written,"lock-receipt-drift",lock_path,specs[i].name,
                           pin_rec,"(absent)",
                           "lockfile pins a proof receipt that is no longer declared");
            ++failures;
        }
    }
    if (failures)
        return ce_error(error,0,"%zu package lock check%s failed against %s",
                        failures,failures == 1 ? "" : "s",lock_path);
    return true;
}

void ce_lock_write_package_json(FILE *out, const CePackageLock *lock) {
    fputs("{\"name\":",out); ce_json_cstr(out,lock->name);
    if (lock->has_abi) { fputs(",\"abi\":",out); ce_json_cstr(out,lock->abi); }
    if (lock->has_source) { fputs(",\"source_sha256\":",out); ce_json_cstr(out,lock->source_sha256); }
    if (lock->has_interface) { fputs(",\"interface_sha256\":",out); ce_json_cstr(out,lock->interface_sha256); }
    if (lock->has_abi) { fputs(",\"abi_sha256\":",out); ce_json_cstr(out,lock->abi_sha256); }
    if (lock->has_receipt) { fputs(",\"receipt_sha256\":",out); ce_json_cstr(out,lock->receipt_sha256); }
    fputc('}',out);
}
