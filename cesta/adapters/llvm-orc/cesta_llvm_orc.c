/* Optional pure-C11 LLVM ORC (LLJIT) host for Cesta-admitted C11 units.
   Enforces cesta jit-check --target llvm-orc, SHA-256 identity, pure-only
   macro specialization, and explicit LLVMOrcAbsoluteSymbols isolation. */
#define _POSIX_C_SOURCE 200809L
#include "cesta_llvm_orc.h"
#include "cesta.h"
#include "digest.h"

#include <llvm-c/BitReader.h>
#include <llvm-c/Core.h>
#include <llvm-c/Error.h>
#include <llvm-c/LLJIT.h>
#include <llvm-c/Orc.h>
#include <llvm-c/Target.h>

#include <errno.h>
#include <limits.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

typedef struct {
    char *name;
    bool pure;
    void *addr;
} OrcExport;

struct CeOrcModule {
    LLVMOrcLLJITRef jit;
    OrcExport *exports;
    size_t nexports;
};

static double now_us(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC,&ts);
    return (double)ts.tv_sec * 1e6 + (double)ts.tv_nsec * 1e-3;
}

static void set_err(char *buf, size_t cap, const char *fmt, ...) {
    if (!buf || !cap) return;
    va_list ap;
    va_start(ap,fmt);
    vsnprintf(buf,cap,fmt,ap);
    va_end(ap);
}

static void sha256_bytes(const void *data, size_t len, char hex[65]) {
    CeDigest d;
    ce_digest_init(&d);
    ce_digest_update(&d,data,len);
    ce_digest_finish(&d,hex);
}

static bool is_sym(const CeAtom *a, const char *word) {
    return a && a->kind == CE_ATOM_SYMBOL && ce_is(a->text,word);
}

static bool is_form(const CeAtom *a, const char *word) {
    return a && a->kind == CE_ATOM_LIST && a->len && is_sym(a->items[0],word);
}

static const CeAtom *find_form(const CeAtom *list, const char *word) {
    for (size_t i = 1; list && list->kind == CE_ATOM_LIST && i < list->len; ++i)
        if (is_form(list->items[i],word)) return list->items[i];
    return NULL;
}

static bool valid_c_ident(const char *s) {
    if (!s || !*s) return false;
    for (size_t i = 0; s[i]; ++i) {
        char c = s[i];
        bool ok = (c == '_') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                  (i && c >= '0' && c <= '9');
        if (!ok) return false;
    }
    return true;
}

static void *find_host_symbol(const CeOrcOptions *opts, CeText name) {
    if (!opts) return NULL;
    for (size_t i = 0; i < opts->nsymbols; ++i)
        if (opts->symbols[i].name && ce_is(name,opts->symbols[i].name))
            return opts->symbols[i].addr;
    return NULL;
}

static pthread_once_t g_llvm_init_once = PTHREAD_ONCE_INIT;

static void llvm_init_impl(void) {
    LLVMInitializeNativeTarget();
    LLVMInitializeNativeAsmPrinter();
}

static bool llvm_init_once(void) {
    pthread_once(&g_llvm_init_once,llvm_init_impl);
    return true;
}

static bool parse_u64_atom(const CeAtom *a, unsigned long long *out) {
    if (!a || a->kind != CE_ATOM_SYMBOL || !a->text.len) return false;
    unsigned long long v = 0;
    for (size_t i = 0; i < a->text.len; ++i) {
        unsigned c = a->text.data[i];
        if (c < '0' || c > '9') return false;
        v = v * 10 + (c - '0');
    }
    *out = v;
    return true;
}

static int parse_mode_rank(const char *mode) {
    if (!mode || !strcmp(mode,"borrow-write")) return 1;
    if (!strcmp(mode,"pure")) return 0;
    if (!strcmp(mode,"host")) return 2;
    return -1;
}

static int effect_atom_rank(const CeAtom *sym) {
    if (is_sym(sym,"pure")) return 0;
    if (is_sym(sym,"borrow-write")) return 1;
    if (is_sym(sym,"host-effect")) return 2;
    return -1;
}

static bool foreign_in_allowlist(const CeOrcOptions *opts, CeText name) {
    if (!opts) return false;
    for (size_t i = 0; i < opts->nallow_foreign; ++i)
        if (opts->allow_foreign[i] && ce_is(name,opts->allow_foreign[i])) return true;
    return false;
}

static const char *host_abi_name(void) {
#if defined(__aarch64__)
    if (sizeof(void *) == 8 && sizeof(long) == 8) return "aarch64-aapcs64-lp64";
#elif defined(__x86_64__) || defined(_M_X64)
    if (sizeof(void *) == 8 && sizeof(long) == 8) return "x86_64-sysv-lp64";
    if (sizeof(void *) == 8 && sizeof(long) == 4) return "x86_64-windows-llp64";
#elif defined(__i386__)
    if (sizeof(void *) == 4) return "i386-sysv-ilp32";
#endif
    return NULL;
}

static bool has_pp_directive(const char *src, size_t len) {
    size_t i = 0;
    while (i < len) {
        size_t p = i;
        while (p < len && (src[p] == ' ' || src[p] == '\t' || src[p] == '\r')) ++p;
        if (p < len && src[p] == '#') return true;
        while (i < len && src[i] != '\n') ++i;
        if (i < len) ++i;
    }
    return false;
}

/* Compile already-admitted closed preprocessed C11 (.i) to LLVM bitcode via
   clang -x cpp-output -emit-llvm (NO preprocessing, NO -D, NO -I). */
static bool compile_c_to_bitcode(const char *c_source, size_t c_len,
                                 const CeOrcOptions *opts,
                                 unsigned char **out_bc, size_t *out_len,
                                 char *error, size_t error_cap) {
    const char *clang = (opts && opts->clang && *opts->clang) ? opts->clang : "clang";
    unsigned opt = (opts && opts->opt_level <= 3) ? opts->opt_level : 2u;
    char opt_flag[8];
    snprintf(opt_flag,sizeof(opt_flag),"-O%u",opt);

    const char *base_tmp = getenv("TMPDIR");
    if (!base_tmp || !*base_tmp) base_tmp = "/tmp";
    char tmpdir[256] = {0};
    snprintf(tmpdir,sizeof(tmpdir),"%s/cesta-orc-bc-XXXXXX",base_tmp);
    if (!mkdtemp(tmpdir)) {
        set_err(error,error_cap,"cannot create temp bitcode dir: %s",strerror(errno));
        return false;
    }
    char c_path[320], bc_path[320];
    snprintf(c_path,sizeof(c_path),"%s/unit.i",tmpdir);
    snprintf(bc_path,sizeof(bc_path),"%s/unit.bc",tmpdir);

    bool ok = false;
    const char *argv[16];

    FILE *cf = fopen(c_path,"wb");
    if (!cf || (c_len && fwrite(c_source,1,c_len,cf) != c_len) || fclose(cf) != 0) {
        set_err(error,error_cap,"cannot write temp closed C11 file for LLVM bitcode");
        goto done;
    }

    size_t k = 0;
    argv[k++] = clang;
    argv[k++] = "-x";
    argv[k++] = "cpp-output";
    argv[k++] = "-std=c11";
    argv[k++] = opt_flag;
    argv[k++] = "-emit-llvm";
    argv[k++] = "-c";
    argv[k++] = "-o"; argv[k++] = bc_path;
    argv[k++] = c_path;
    argv[k] = NULL;

    int pipefd[2];
    if (pipe(pipefd) != 0) { set_err(error,error_cap,"pipe failed"); goto done; }
    pid_t pid = fork();
    if (pid < 0) { close(pipefd[0]); close(pipefd[1]); set_err(error,error_cap,"fork failed"); goto done; }
    if (pid == 0) {
        close(pipefd[0]);
        dup2(pipefd[1],STDERR_FILENO);
        close(pipefd[1]);
        execvp(clang,(char *const *)argv);
        _exit(127);
    }
    close(pipefd[1]);
    char errbuf[512]; size_t errlen = 0;
    for (;;) {
        ssize_t n = read(pipefd[0],errbuf + errlen,sizeof(errbuf) - 1 - errlen);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) break;
        errlen += (size_t)n;
        if (errlen + 1 >= sizeof(errbuf)) break;
    }
    errbuf[errlen] = '\0';
    close(pipefd[0]);
    int status = 0;
    while (waitpid(pid,&status,0) < 0) {
        if (errno != EINTR) { set_err(error,error_cap,"waitpid failed"); goto done; }
    }
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        set_err(error,error_cap,"clang -emit-llvm failed: %s",errlen ? errbuf : "error");
        goto done;
    }

    FILE *bf = fopen(bc_path,"rb");
    if (!bf) { set_err(error,error_cap,"cannot open emitted LLVM bitcode"); goto done; }
    fseek(bf,0,SEEK_END);
    long sz = ftell(bf);
    fseek(bf,0,SEEK_SET);
    if (sz <= 0) { fclose(bf); set_err(error,error_cap,"empty LLVM bitcode"); goto done; }
    unsigned char *buf = malloc((size_t)sz);
    if (!buf || fread(buf,1,(size_t)sz,bf) != (size_t)sz) {
        free(buf); fclose(bf); set_err(error,error_cap,"cannot read LLVM bitcode"); goto done;
    }
    fclose(bf);
    *out_bc = buf;
    *out_len = (size_t)sz;
    ok = true;

done:
    unlink(c_path);
    unlink(bc_path);
    rmdir(tmpdir);
    return ok;
}

bool ce_orc_compile_admitted(const char *c_source, size_t c_len,
                             const char *manifest_text, size_t manifest_len,
                             const CeOrcOptions *opts,
                             CeOrcModule **out_module,
                             CeOrcStats *out_stats,
                             char *error, size_t error_cap) {
    if (!c_source || !manifest_text || !out_module) {
        set_err(error,error_cap,"invalid arguments to ce_orc_compile_admitted");
        return false;
    }
    *out_module = NULL;
    if (opts && opts->ndefines > 0) {
        set_err(error,error_cap,
                "ce_orc_compile_admitted refuses post-admission -D macros; specialize via ce_orc_load_cesta / fresh cesta jit-check");
        return false;
    }
    int req_mode = parse_mode_rank(opts ? opts->mode : NULL);
    if (req_mode < 0) {
        set_err(error,error_cap,"unknown requested JIT mode '%s'",opts->mode);
        return false;
    }
    llvm_init_once();

    CeOrcStats stats = {0};
    CeArena arena = {0};
    CeError ce_err = {{0},0};
    CeAtom *manifest = NULL;
    unsigned char *bc = NULL;
    size_t bc_len = 0;
    LLVMOrcLLJITRef jit = NULL;
    CeOrcModule *mod = NULL;
    bool ok = false;

    CeText mtext = ce_text(&arena,manifest_text,manifest_len);
    if (!ce_atom_read(&arena,mtext,&manifest,&ce_err) ||
        !is_form(manifest,"cesta") || manifest->len < 3 ||
        !is_sym(manifest->items[1],"jit-manifest/1")) {
        set_err(error,error_cap,"expected (cesta jit-manifest/1 ...): %s",ce_err.message);
        goto done;
    }

    const CeAtom *closed_atom = find_form(manifest,"closed-tu");
    const CeAtom *target_atom = find_form(manifest,"target");
    const CeAtom *abi_atom = find_form(manifest,"abi");
    const CeAtom *char_atom = find_form(manifest,"char-signed");
    const CeAtom *pp_lines_atom = find_form(manifest,"pp-lines");
    const CeAtom *hdr_inl_atom = find_form(manifest,"header-inlines");
    const CeAtom *globals_atom = find_form(manifest,"globals");
    const CeAtom *csha_atom = find_form(manifest,"c-sha256");
    const CeAtom *ssha_atom = find_form(manifest,"source-sha256");
    const CeAtom *exports_atom = find_form(manifest,"exports");
    const CeAtom *imports_atom = find_form(manifest,"imports");
    unsigned long long closed_flag = 0, m_pp_lines = 0, m_hdr_inlines = 0, m_globals = 0;
    if (!csha_atom || csha_atom->len != 2 || csha_atom->items[1]->kind != CE_ATOM_TEXT ||
        csha_atom->items[1]->text.len != 64 || !exports_atom || !imports_atom) {
        set_err(error,error_cap,"JIT manifest is missing required fields");
        goto done;
    }
    if (ssha_atom && ssha_atom->len == 2 && ssha_atom->items[1]->kind == CE_ATOM_TEXT &&
        ssha_atom->items[1]->text.len == 64) {
        memcpy(stats.source_sha256,ssha_atom->items[1]->text.data,64);
        stats.source_sha256[64] = '\0';
    }
    sha256_bytes(c_source,c_len,stats.c_sha256);
    if (memcmp(stats.c_sha256,csha_atom->items[1]->text.data,64) != 0) {
        set_err(error,error_cap,"admitted C11 source SHA-256 disagrees with JIT manifest (tampered or stale)");
        goto done;
    }

    if (!closed_atom || closed_atom->len != 2 || !parse_u64_atom(closed_atom->items[1],&closed_flag) ||
        closed_flag != 1) {
        set_err(error,error_cap,"JIT manifest is not a closed preprocessed translation unit ((closed-tu 1) required)");
        goto done;
    }
    if (!target_atom || target_atom->len != 2 || target_atom->items[1]->kind != CE_ATOM_TEXT ||
        !ce_is(target_atom->items[1]->text,"llvm-orc")) {
        set_err(error,error_cap,"LLVM ORC backend refuses manifest admitted for target '%.*s' (expected 'llvm-orc')",
                target_atom && target_atom->len == 2 ? (int)target_atom->items[1]->text.len : 7,
                target_atom && target_atom->len == 2 ? (const char *)target_atom->items[1]->text.data : "missing");
        goto done;
    }
    const char *expected_abi = host_abi_name();
    unsigned long long m_char_signed = 0, expected_char_signed = (CHAR_MIN < 0) ? 1ULL : 0ULL;
    if (!expected_abi || !abi_atom || abi_atom->len != 2 || abi_atom->items[1]->kind != CE_ATOM_TEXT ||
        !ce_is(abi_atom->items[1]->text,expected_abi)) {
        set_err(error,error_cap,"LLVM ORC backend refuses manifest ABI '%.*s' (host ABI is '%s')",
                abi_atom && abi_atom->len == 2 ? (int)abi_atom->items[1]->text.len : 7,
                abi_atom && abi_atom->len == 2 ? (const char *)abi_atom->items[1]->text.data : "missing",
                expected_abi ? expected_abi : "unsupported");
        goto done;
    }
    if (!char_atom || char_atom->len != 2 || !parse_u64_atom(char_atom->items[1],&m_char_signed) ||
        m_char_signed != expected_char_signed) {
        set_err(error,error_cap,"LLVM ORC backend refuses manifest char-signed %llu (host is %llu)",
                m_char_signed,expected_char_signed);
        goto done;
    }
    if (!pp_lines_atom || pp_lines_atom->len != 2 || !parse_u64_atom(pp_lines_atom->items[1],&m_pp_lines) ||
        !hdr_inl_atom || hdr_inl_atom->len != 2 || !parse_u64_atom(hdr_inl_atom->items[1],&m_hdr_inlines) ||
        !globals_atom || globals_atom->len != 2 || !parse_u64_atom(globals_atom->items[1],&m_globals)) {
        set_err(error,error_cap,"JIT manifest is missing budget/globals metadata");
        goto done;
    }
    if (opts && opts->max_pp_lines && m_pp_lines > opts->max_pp_lines) {
        set_err(error,error_cap,"manifest pp-lines %llu exceeds requested max_pp_lines %zu",
                m_pp_lines,opts->max_pp_lines);
        goto done;
    }
    if (opts && opts->max_header_inlines && m_hdr_inlines > opts->max_header_inlines) {
        set_err(error,error_cap,"manifest header-inlines %llu exceeds requested max_header_inlines %zu",
                m_hdr_inlines,opts->max_header_inlines);
        goto done;
    }
    if (m_globals != 0 && ((opts && opts->no_globals) || req_mode < 2)) {
        set_err(error,error_cap,"manifest globals %llu forbidden under requested mode/policy",m_globals);
        goto done;
    }
    if (has_pp_directive(c_source,c_len)) {
        set_err(error,error_cap,"admitted closed C11 snapshot unexpectedly contains a preprocessing directive");
        goto done;
    }

    size_t nexports = exports_atom->len > 1 ? exports_atom->len - 1 : 0;
    size_t nimports = imports_atom->len > 1 ? imports_atom->len - 1 : 0;
    if (!nexports) { set_err(error,error_cap,"JIT manifest contains no verified exports"); goto done; }

    for (size_t i = 0; i < nexports; ++i) {
        const CeAtom *exp = exports_atom->items[i + 1];
        if (!is_form(exp,"export") || exp->len < 3 || exp->items[1]->kind != CE_ATOM_SYMBOL) {
            set_err(error,error_cap,"malformed export entry in JIT manifest"); goto done;
        }
        const CeAtom *eff = find_form(exp,"effect");
        int erank = (eff && eff->len == 2) ? effect_atom_rank(eff->items[1]) : -1;
        if (erank < 0 || erank > req_mode) {
            set_err(error,error_cap,"manifest export '%.*s' effect '%.*s' exceeds requested mode '%s'",
                    (int)exp->items[1]->text.len,exp->items[1]->text.data,
                    eff && eff->len == 2 ? (int)eff->items[1]->text.len : 7,
                    eff && eff->len == 2 ? (const char *)eff->items[1]->text.data : "unknown",
                    opts && opts->mode ? opts->mode : "borrow-write");
            goto done;
        }
    }
    for (size_t i = 0; i < nimports; ++i) {
        const CeAtom *imp = imports_atom->items[i + 1];
        if (!is_form(imp,"import") || imp->len < 2 || imp->items[1]->kind != CE_ATOM_SYMBOL) {
            set_err(error,error_cap,"malformed import entry in JIT manifest"); goto done;
        }
        const CeAtom *kind = find_form(imp,"kind");
        bool is_trap = kind && kind->len == 2 && is_sym(kind->items[1],"trap");
        if (!is_trap) {
            if (opts && opts->nallow_foreign > 0) {
                if (!foreign_in_allowlist(opts,imp->items[1]->text)) {
                    set_err(error,error_cap,"manifest foreign symbol '%.*s' is not in requested allow_foreign list",
                            (int)imp->items[1]->text.len,imp->items[1]->text.data);
                    goto done;
                }
            } else if (req_mode < 2) {
                set_err(error,error_cap,"manifest foreign symbol '%.*s' forbidden under requested mode",
                        (int)imp->items[1]->text.len,imp->items[1]->text.data);
                goto done;
            }
        }
        if (!find_host_symbol(opts,imp->items[1]->text)) {
            set_err(error,error_cap,"required external symbol '%.*s' is not bound in host capability table",
                    (int)imp->items[1]->text.len,imp->items[1]->text.data);
            goto done;
        }
    }

    double t0 = now_us();
    if (!compile_c_to_bitcode(c_source,c_len,opts,&bc,&bc_len,error,error_cap)) goto done;
    stats.bitcode_us = now_us() - t0;

    double t1 = now_us();
    LLVMErrorRef lerr = LLVMOrcCreateLLJIT(&jit,NULL);
    if (lerr) {
        char *msg = LLVMGetErrorMessage(lerr);
        set_err(error,error_cap,"LLVMOrcCreateLLJIT failed: %s",msg);
        LLVMDisposeErrorMessage(msg);
        goto done;
    }

    /* Bind ONLY freestanding intrinsics + manifest-validated host symbols.
       No dynamic library search generator is installed (zero ambient dlsym). */
    LLVMOrcJITDylibRef jd = LLVMOrcLLJITGetMainJITDylib(jit);
    size_t npairs = 4 + nimports;
    LLVMOrcCSymbolMapPair *pairs = calloc(npairs,sizeof(*pairs));
    if (!pairs) { set_err(error,error_cap,"out of memory"); goto done; }
    LLVMJITSymbolFlags flags = {LLVMJITSymbolGenericFlagsExported,0};
    pairs[0] = (LLVMOrcCSymbolMapPair){LLVMOrcLLJITMangleAndIntern(jit,"memcpy"),
        {(LLVMOrcExecutorAddress)(uintptr_t)memcpy,flags}};
    pairs[1] = (LLVMOrcCSymbolMapPair){LLVMOrcLLJITMangleAndIntern(jit,"memmove"),
        {(LLVMOrcExecutorAddress)(uintptr_t)memmove,flags}};
    pairs[2] = (LLVMOrcCSymbolMapPair){LLVMOrcLLJITMangleAndIntern(jit,"memset"),
        {(LLVMOrcExecutorAddress)(uintptr_t)memset,flags}};
    pairs[3] = (LLVMOrcCSymbolMapPair){LLVMOrcLLJITMangleAndIntern(jit,"memcmp"),
        {(LLVMOrcExecutorAddress)(uintptr_t)memcmp,flags}};
    for (size_t i = 0; i < nimports; ++i) {
        CeText sym = imports_atom->items[i + 1]->items[1]->text;
        char *cname = malloc(sym.len + 1);
        if (!cname) { free(pairs); set_err(error,error_cap,"out of memory"); goto done; }
        memcpy(cname,sym.data,sym.len);
        cname[sym.len] = '\0';
        void *addr = find_host_symbol(opts,sym);
        pairs[4 + i] = (LLVMOrcCSymbolMapPair){LLVMOrcLLJITMangleAndIntern(jit,cname),
            {(LLVMOrcExecutorAddress)(uintptr_t)addr,flags}};
        free(cname);
    }
    LLVMOrcMaterializationUnitRef mu = LLVMOrcAbsoluteSymbols(pairs,npairs);
    free(pairs);
    lerr = LLVMOrcJITDylibDefine(jd,mu);
    if (lerr) {
        LLVMOrcDisposeMaterializationUnit(mu);
        char *msg = LLVMGetErrorMessage(lerr);
        set_err(error,error_cap,"LLVMOrcJITDylibDefine failed: %s",msg);
        LLVMDisposeErrorMessage(msg);
        goto done;
    }

    LLVMContextRef lctx = LLVMContextCreate();
    LLVMMemoryBufferRef mb = LLVMCreateMemoryBufferWithMemoryRangeCopy((const char *)bc,bc_len,"cesta-unit.bc");
    LLVMModuleRef lmod = NULL;
    if (LLVMParseBitcodeInContext2(lctx,mb,&lmod)) {
        LLVMDisposeMemoryBuffer(mb);
        LLVMContextDispose(lctx);
        set_err(error,error_cap,"LLVMParseBitcodeInContext2 failed");
        goto done;
    }
    LLVMDisposeMemoryBuffer(mb);
    LLVMOrcThreadSafeContextRef tsctx = LLVMOrcCreateNewThreadSafeContextFromLLVMContext(lctx);
    LLVMOrcThreadSafeModuleRef tsm = LLVMOrcCreateNewThreadSafeModule(lmod,tsctx);
    LLVMOrcDisposeThreadSafeContext(tsctx);
    lerr = LLVMOrcLLJITAddLLVMIRModule(jit,jd,tsm);
    if (lerr) {
        LLVMOrcDisposeThreadSafeModule(tsm);
        char *msg = LLVMGetErrorMessage(lerr);
        set_err(error,error_cap,"LLVMOrcLLJITAddLLVMIRModule failed: %s",msg);
        LLVMDisposeErrorMessage(msg);
        goto done;
    }

    mod = calloc(1,sizeof(*mod));
    if (!mod) { set_err(error,error_cap,"out of memory"); goto done; }
    mod->jit = jit;
    mod->exports = calloc(nexports,sizeof(*mod->exports));
    if (!mod->exports) { set_err(error,error_cap,"out of memory"); goto done; }
    mod->nexports = nexports;

    for (size_t i = 0; i < nexports; ++i) {
        const CeAtom *exp = exports_atom->items[i + 1];
        CeText fname = exp->items[1]->text;
        const CeAtom *spec = find_form(exp,"specializable");
        char *cname = malloc(fname.len + 1);
        if (!cname) { set_err(error,error_cap,"out of memory"); goto done; }
        memcpy(cname,fname.data,fname.len);
        cname[fname.len] = '\0';
        LLVMOrcExecutorAddress addr = 0;
        lerr = LLVMOrcLLJITLookup(jit,&addr,cname);
        if (lerr || !addr) {
            if (lerr) {
                char *msg = LLVMGetErrorMessage(lerr);
                set_err(error,error_cap,"LLVMOrcLLJITLookup('%s') failed: %s",cname,msg);
                LLVMDisposeErrorMessage(msg);
            } else {
                set_err(error,error_cap,"LLVMOrcLLJITLookup('%s') returned null",cname);
            }
            free(cname);
            goto done;
        }
        mod->exports[i].name = cname;
        mod->exports[i].pure = spec && spec->len == 2 && is_sym(spec->items[1],"1");
        mod->exports[i].addr = (void *)(uintptr_t)addr;
    }

    stats.orc_link_us = now_us() - t1;
    stats.nexports = nexports;
    stats.nimports = nimports;
    *out_module = mod;
    mod = NULL;
    jit = NULL;
    if (out_stats) *out_stats = stats;
    ok = true;

done:
    free(bc);
    if (mod) {
        if (mod->exports) {
            for (size_t i = 0; i < mod->nexports; ++i) free(mod->exports[i].name);
            free(mod->exports);
        }
        free(mod);
    }
    if (jit) {
        LLVMErrorRef e = LLVMOrcDisposeLLJIT(jit);
        if (e) LLVMConsumeError(e);
    }
    ce_arena_free(&arena);
    return ok;
}

static bool run_jit_check_orc(const char *cesta_bin, const char *cesta_path,
                              const CeOrcOptions *opts,
                              const char *emit_c_path, const char *manifest_path,
                              char *error, size_t error_cap) {
    size_t ndefs = opts ? opts->ndefines : 0;
    size_t max_args = 42 + (opts ? (opts->nallow_foreign + opts->ninclude_dirs + ndefs) * 2 : 0);
    const char **argv = calloc(max_args,sizeof(*argv));
    char **owned_defs = ndefs ? calloc(ndefs,sizeof(*owned_defs)) : NULL;
    if (!argv || (ndefs && !owned_defs)) {
        free(argv); free(owned_defs);
        set_err(error,error_cap,"out of memory");
        return false;
    }
    char max_pp_buf[32] = {0}, max_inl_buf[32] = {0}, opt_flag[8] = {0};
    unsigned opt = (opts && opts->opt_level <= 3) ? opts->opt_level : 2u;
    snprintf(opt_flag,sizeof(opt_flag),"-O%u",opt);
    const char *clang = (opts && opts->clang && *opts->clang) ? opts->clang : "clang";
    size_t k = 0;
    argv[k++] = cesta_bin;
    argv[k++] = "jit-check";
    argv[k++] = "--target"; argv[k++] = "llvm-orc";
    argv[k++] = "--cc"; argv[k++] = clang;
    if (opts && opts->mode) { argv[k++] = "--mode"; argv[k++] = opts->mode; }
    if (opts && opts->no_globals) argv[k++] = "--no-globals";
    if (opts && opts->max_pp_lines) {
        snprintf(max_pp_buf,sizeof(max_pp_buf),"%zu",opts->max_pp_lines);
        argv[k++] = "--max-pp-lines"; argv[k++] = max_pp_buf;
    }
    if (opts && opts->max_header_inlines) {
        snprintf(max_inl_buf,sizeof(max_inl_buf),"%zu",opts->max_header_inlines);
        argv[k++] = "--max-header-inlines"; argv[k++] = max_inl_buf;
    }
    if (opts) {
        for (size_t i = 0; i < opts->nallow_foreign; ++i) {
            argv[k++] = "--allow-foreign";
            argv[k++] = opts->allow_foreign[i];
        }
    }
    argv[k++] = "--emit-c"; argv[k++] = emit_c_path;
    argv[k++] = "-o"; argv[k++] = manifest_path;
    argv[k++] = cesta_path;
    /* Forward exact -O<level> (so __OPTIMIZE__ matches bitcode gen), all -I,
       and all -D specialization defines into cesta jit-check! */
    argv[k++] = "--";
    argv[k++] = opt_flag;
    if (opts && opts->ninclude_dirs && opts->include_dirs) {
        for (size_t i = 0; i < opts->ninclude_dirs; ++i) {
            argv[k++] = "-I";
            argv[k++] = opts->include_dirs[i];
        }
    }
    for (size_t i = 0; i < ndefs; ++i) {
        const char *val = opts->defines[i].value ? opts->defines[i].value : "1";
        size_t need = strlen(opts->defines[i].name) + strlen(val) + 4;
        owned_defs[i] = malloc(need);
        if (!owned_defs[i]) {
            for (size_t j = 0; j < i; ++j) free(owned_defs[j]);
            free(owned_defs); free(argv);
            set_err(error,error_cap,"out of memory");
            return false;
        }
        snprintf(owned_defs[i],need,"-D%s=%s",opts->defines[i].name,val);
        argv[k++] = owned_defs[i];
    }
    argv[k] = NULL;

    int pipefd[2];
    if (pipe(pipefd) != 0) {
        for (size_t i = 0; i < ndefs; ++i) free(owned_defs[i]);
        free(owned_defs); free(argv);
        set_err(error,error_cap,"pipe failed");
        return false;
    }
    pid_t pid = fork();
    if (pid < 0) {
        close(pipefd[0]); close(pipefd[1]);
        for (size_t i = 0; i < ndefs; ++i) free(owned_defs[i]);
        free(owned_defs); free(argv);
        set_err(error,error_cap,"fork failed");
        return false;
    }
    if (pid == 0) {
        close(pipefd[0]);
        dup2(pipefd[1],STDERR_FILENO);
        close(pipefd[1]);
        execvp(cesta_bin,(char *const *)argv);
        _exit(127);
    }
    close(pipefd[1]);
    char errbuf[512]; size_t errlen = 0;
    for (;;) {
        ssize_t n = read(pipefd[0],errbuf + errlen,sizeof(errbuf) - 1 - errlen);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) break;
        errlen += (size_t)n;
        if (errlen + 1 >= sizeof(errbuf)) break;
    }
    errbuf[errlen] = '\0';
    close(pipefd[0]);
    int status = 0;
    while (waitpid(pid,&status,0) < 0) {
        if (errno != EINTR) {
            for (size_t i = 0; i < ndefs; ++i) free(owned_defs[i]);
            free(owned_defs); free(argv);
            set_err(error,error_cap,"waitpid failed");
            return false;
        }
    }
    for (size_t i = 0; i < ndefs; ++i) free(owned_defs[i]);
    free(owned_defs);
    free(argv);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        while (errlen && (errbuf[errlen - 1] == '\n' || errbuf[errlen - 1] == '\r')) errbuf[--errlen] = '\0';
        set_err(error,error_cap,"Cesta JIT admission failed: %s",errlen ? errbuf : "rejected");
        return false;
    }
    return true;
}

bool ce_orc_load_cesta(const char *cesta_bin, const char *cesta_path,
                       const CeOrcOptions *opts,
                       CeOrcModule **out_module,
                       CeOrcStats *out_stats,
                       char *error, size_t error_cap) {
    if (!cesta_bin || !cesta_path || !out_module) {
        set_err(error,error_cap,"invalid arguments to ce_orc_load_cesta");
        return false;
    }
    if (opts && opts->ndefines > 0) {
        for (size_t i = 0; i < opts->ndefines; ++i) {
            if (!valid_c_ident(opts->defines[i].name)) {
                set_err(error,error_cap,"invalid specialization macro name '%s'",
                        opts->defines[i].name ? opts->defines[i].name : "");
                return false;
            }
        }
    }
    CeArena arena = {0};
    CeError ce_err = {{0},0};
    CeText before = {0}, after = {0}, c_text = {0}, m_text = {0};
    const char *base_tmp = getenv("TMPDIR");
    if (!base_tmp || !*base_tmp) base_tmp = "/tmp";
    char tmpdir[256] = {0};
    snprintf(tmpdir,sizeof(tmpdir),"%s/cesta-orc-XXXXXX",base_tmp);
    char c_path[320] = {0}, m_path[320] = {0};
    bool made_dir = false, ok = false;

    double t0 = now_us();
    if (!ce_read_file(&arena,cesta_path,&before,&ce_err)) {
        set_err(error,error_cap,"cannot read %s: %s",cesta_path,ce_err.message); goto done;
    }
    char before_sha[65], after_sha[65];
    sha256_bytes(before.data,before.len,before_sha);

    if (!mkdtemp(tmpdir)) { set_err(error,error_cap,"cannot create temp dir"); goto done; }
    made_dir = true;
    snprintf(c_path,sizeof(c_path),"%s/admitted.i",tmpdir);
    snprintf(m_path,sizeof(m_path),"%s/admitted.manifest",tmpdir);

    if (!run_jit_check_orc(cesta_bin,cesta_path,opts,c_path,m_path,error,error_cap)) goto done;

    if (!ce_read_file(&arena,cesta_path,&after,&ce_err)) {
        set_err(error,error_cap,"cannot re-read %s after admission",cesta_path); goto done;
    }
    sha256_bytes(after.data,after.len,after_sha);
    if (memcmp(before_sha,after_sha,64) != 0) {
        set_err(error,error_cap,"source file changed during JIT admission (TOCTOU refused)"); goto done;
    }
    if (!ce_read_file(&arena,c_path,&c_text,&ce_err) ||
        !ce_read_file(&arena,m_path,&m_text,&ce_err)) {
        set_err(error,error_cap,"cannot read admitted JIT artifacts"); goto done;
    }
    double admit_us = now_us() - t0;

    if (opts && opts->ndefines > 0) {
        CeAtom *m_atom = NULL;
        if (!ce_atom_read(&arena,m_text,&m_atom,&ce_err)) {
            set_err(error,error_cap,"malformed JIT manifest: %s",ce_err.message);
            goto done;
        }
        const CeAtom *exps = find_form(m_atom,"exports");
        for (size_t i = 1; exps && i < exps->len; ++i) {
            const CeAtom *exp = exps->items[i];
            const CeAtom *spec = find_form(exp,"specializable");
            if (!spec || spec->len != 2 || !is_sym(spec->items[1],"1")) {
                set_err(error,error_cap,"cannot specialize non-pure export '%.*s' with compile-time macros",
                        exp->len > 1 ? (int)exp->items[1]->text.len : 0,
                        exp->len > 1 ? (const char *)exp->items[1]->text.data : "");
                goto done;
            }
        }
    }

    CeOrcOptions compile_opts = opts ? *opts : (CeOrcOptions){0};
    compile_opts.defines = NULL;
    compile_opts.ndefines = 0;
    compile_opts.include_dirs = NULL;
    compile_opts.ninclude_dirs = 0;

    CeOrcStats stats = {0};
    if (!ce_orc_compile_admitted((const char *)c_text.data,c_text.len,
                                 (const char *)m_text.data,m_text.len,
                                 &compile_opts,out_module,&stats,error,error_cap))
        goto done;
    if (memcmp(stats.source_sha256,before_sha,64) != 0) {
        ce_orc_unload(*out_module);
        *out_module = NULL;
        set_err(error,error_cap,"manifest source-sha256 disagrees with input document");
        goto done;
    }
    stats.admit_us = admit_us;
    if (out_stats) *out_stats = stats;
    ok = true;

done:
    if (made_dir) {
        if (c_path[0]) unlink(c_path);
        if (m_path[0]) unlink(m_path);
        rmdir(tmpdir);
    }
    ce_arena_free(&arena);
    return ok;
}

void *ce_orc_lookup(const CeOrcModule *module, const char *symbol) {
    if (!module || !symbol) return NULL;
    for (size_t i = 0; i < module->nexports; ++i)
        if (!strcmp(module->exports[i].name,symbol)) return module->exports[i].addr;
    return NULL;
}

bool ce_orc_is_pure(const CeOrcModule *module, const char *symbol) {
    if (!module || !symbol) return false;
    for (size_t i = 0; i < module->nexports; ++i)
        if (!strcmp(module->exports[i].name,symbol)) return module->exports[i].pure;
    return false;
}

void ce_orc_unload(CeOrcModule *module) {
    if (!module) return;
    if (module->exports) {
        for (size_t i = 0; i < module->nexports; ++i) free(module->exports[i].name);
        free(module->exports);
    }
    if (module->jit) {
        LLVMErrorRef e = LLVMOrcDisposeLLJIT(module->jit);
        if (e) LLVMConsumeError(e);
    }
    free(module);
}

#ifndef CESTA_ORC_LIB_ONLY

static void host_trap_abort(void) { abort(); }
static int host_mix_impl(int a, int b) { return (a * 31) ^ (b + 17); }

typedef struct { const uint32_t *data; size_t len; } CheckedReadU32;
typedef struct { uint32_t *data; size_t len; } CheckedWriteU32;
typedef struct { int x; int y; int acc; } StepRecord;

static int parse_define(const char *arg, CeOrcDefine *out) {
    const char *eq = strchr(arg,'=');
    if (!eq) { out->name = arg; out->value = "1"; return 1; }
    size_t n = (size_t)(eq - arg);
    char *name = malloc(n + 1);
    if (!name) return 0;
    memcpy(name,arg,n); name[n] = '\0';
    out->name = name; out->value = eq + 1;
    return 1;
}

int main(int argc, char **argv) {
    const char *cesta_bin = "./build/cesta";
    const char *harness = NULL, *source = NULL, *func = NULL;
    const char *allow_foreign[32], *include_dirs[16];
    size_t nallow = 0, nincludes = 0, ndefines = 0;
    CeOrcDefine defines[32];
    bool bind_host_mix = false, bind_trap = false;
    const char *trap_name = "abort";
    CeOrcOptions opts = {.mode="borrow-write",.clang="clang",.opt_level=2};
    int arg_start = argc;

    for (int i = 1; i < argc; ++i) {
        if (!strcmp(argv[i],"--cesta") && i + 1 < argc) cesta_bin = argv[++i];
        else if (!strcmp(argv[i],"--clang") && i + 1 < argc) opts.clang = argv[++i];
        else if (!strcmp(argv[i],"--mode") && i + 1 < argc) opts.mode = argv[++i];
        else if (!strcmp(argv[i],"--opt") && i + 1 < argc) opts.opt_level = (unsigned)strtoul(argv[++i],NULL,10);
        else if (!strcmp(argv[i],"--no-globals")) opts.no_globals = true;
        else if (!strcmp(argv[i],"--max-pp-lines") && i + 1 < argc)
            opts.max_pp_lines = (size_t)strtoull(argv[++i],NULL,10);
        else if (!strcmp(argv[i],"--max-header-inlines") && i + 1 < argc)
            opts.max_header_inlines = (size_t)strtoull(argv[++i],NULL,10);
        else if (!strcmp(argv[i],"-I") && i + 1 < argc && nincludes < 16)
            include_dirs[nincludes++] = argv[++i];
        else if (!strcmp(argv[i],"--bind-host-mix")) bind_host_mix = true;
        else if (!strcmp(argv[i],"--bind-trap") && i + 1 < argc) { bind_trap = true; trap_name = argv[++i]; }
        else if (!strcmp(argv[i],"--allow-foreign") && i + 1 < argc && nallow < 32)
            allow_foreign[nallow++] = argv[++i];
        else if (!strcmp(argv[i],"-D") && i + 1 < argc && ndefines < 32) {
            if (!parse_define(argv[++i],&defines[ndefines++])) return 2;
        } else if (!strcmp(argv[i],"--exec") && i + 3 < argc) {
            harness = argv[++i]; source = argv[++i]; func = argv[++i];
            arg_start = i + 1; break;
        } else {
            fputs("usage: cesta-llvm-orc [--cesta BIN] [--mode ...] [--opt N] [-D K=V]... --exec HARNESS FILE FUNC [ARGS...]\n",stderr);
            return 2;
        }
    }
    if (!harness || !source || !func) return 2;

    CeOrcSymbol symbols[4]; size_t nsymbols = 0;
    if (bind_trap) symbols[nsymbols++] = (CeOrcSymbol){trap_name,(void *)(uintptr_t)host_trap_abort};
    if (bind_host_mix) symbols[nsymbols++] = (CeOrcSymbol){"host_mix",(void *)(uintptr_t)host_mix_impl};
    opts.allow_foreign = allow_foreign; opts.nallow_foreign = nallow;
    opts.include_dirs = include_dirs; opts.ninclude_dirs = nincludes;
    opts.symbols = symbols; opts.nsymbols = nsymbols;
    opts.defines = defines; opts.ndefines = ndefines;

    CeOrcModule *mod = NULL; CeOrcStats stats = {0}; char err[512] = {0};
    if (!ce_orc_load_cesta(cesta_bin,source,&opts,&mod,&stats,err,sizeof(err))) {
        fprintf(stderr,"cesta-llvm-orc: %s\n",err); return 1;
    }
    void *addr = ce_orc_lookup(mod,func);
    if (!addr) { fprintf(stderr,"cesta-llvm-orc: export '%s' not found\n",func); ce_orc_unload(mod); return 1; }

    if (!strcmp(harness,"u64-2")) {
        uint64_t a = strtoull(argv[arg_start],NULL,10), b = strtoull(argv[arg_start + 1],NULL,10);
        uint64_t (*fn)(uint64_t, uint64_t); memcpy(&fn,&addr,sizeof(fn));
        printf("result=%llu admit_us=%.1f bitcode_us=%.1f orc_link_us=%.1f pure=%d\n",
               (unsigned long long)fn(a,b),stats.admit_us,stats.bitcode_us,stats.orc_link_us,
               ce_orc_is_pure(mod,func) ? 1 : 0);
    } else if (!strcmp(harness,"i32-2")) {
        int a = (int)strtol(argv[arg_start],NULL,10), b = (int)strtol(argv[arg_start + 1],NULL,10);
        int (*fn)(int, int); memcpy(&fn,&addr,sizeof(fn));
        printf("result=%d admit_us=%.1f bitcode_us=%.1f orc_link_us=%.1f pure=%d\n",
               fn(a,b),stats.admit_us,stats.bitcode_us,stats.orc_link_us,ce_orc_is_pure(mod,func) ? 1 : 0);
    } else if (!strcmp(harness,"span-u32-sum")) {
        size_t n = (size_t)(argc - arg_start);
        uint32_t *arr = calloc(n ? n : 1,sizeof(*arr));
        for (size_t i = 0; i < n; ++i) arr[i] = (uint32_t)strtoul(argv[arg_start + (int)i],NULL,10);
        uint64_t (*fn)(CheckedReadU32); memcpy(&fn,&addr,sizeof(fn));
        uint64_t res = fn((CheckedReadU32){arr,n}); free(arr);
        printf("result=%llu admit_us=%.1f bitcode_us=%.1f orc_link_us=%.1f pure=%d\n",
               (unsigned long long)res,stats.admit_us,stats.bitcode_us,stats.orc_link_us,
               ce_orc_is_pure(mod,func) ? 1 : 0);
    } else if (!strcmp(harness,"span-u32-copy")) {
        size_t n = (size_t)(argc - arg_start);
        uint32_t *sa = calloc(n ? n : 1,sizeof(*sa)), *da = calloc(n ? n : 1,sizeof(*da));
        for (size_t i = 0; i < n; ++i) sa[i] = (uint32_t)strtoul(argv[arg_start + (int)i],NULL,10);
        void (*fn)(CheckedReadU32, CheckedWriteU32); memcpy(&fn,&addr,sizeof(fn));
        fn((CheckedReadU32){sa,n},(CheckedWriteU32){da,n});
        printf("result="); for (size_t i = 0; i < n; ++i) printf("%s%u",i ? "," : "",da[i]);
        printf(" admit_us=%.1f bitcode_us=%.1f orc_link_us=%.1f pure=%d\n",
               stats.admit_us,stats.bitcode_us,stats.orc_link_us,ce_orc_is_pure(mod,func) ? 1 : 0);
        free(sa); free(da);
    } else if (!strcmp(harness,"native-record")) {
        StepRecord r = {(int)strtol(argv[arg_start],NULL,10),(int)strtol(argv[arg_start + 1],NULL,10),
                        (int)strtol(argv[arg_start + 2],NULL,10)};
        int k = (int)strtol(argv[arg_start + 3],NULL,10);
        int (*fn)(StepRecord *, int); memcpy(&fn,&addr,sizeof(fn));
        int res = fn(&r,k);
        printf("result=%d,%d,%d,%d admit_us=%.1f bitcode_us=%.1f orc_link_us=%.1f pure=%d\n",
               res,r.x,r.y,r.acc,stats.admit_us,stats.bitcode_us,stats.orc_link_us,
               ce_orc_is_pure(mod,func) ? 1 : 0);
    } else if (!strcmp(harness,"bench-u64-2")) {
        uint64_t iters = strtoull(argv[arg_start],NULL,10);
        uint64_t a = strtoull(argv[arg_start + 1],NULL,10), b = strtoull(argv[arg_start + 2],NULL,10);
        uint64_t (*fn)(uint64_t, uint64_t); memcpy(&fn,&addr,sizeof(fn));
        uint64_t acc = 0;
        double t0 = now_us();
        for (uint64_t i = 0; i < iters; ++i) acc += fn(a + (i & 255u),b + ((i >> 4) & 255u));
        double elapsed_us = now_us() - t0;
        printf("result=%llu iters=%llu admit_us=%.1f bitcode_us=%.1f orc_link_us=%.1f exec_us=%.1f ns_per_call=%.2f\n",
               (unsigned long long)acc,(unsigned long long)iters,stats.admit_us,stats.bitcode_us,
               stats.orc_link_us,elapsed_us,iters ? (elapsed_us * 1000.0) / (double)iters : 0.0);
    } else { ce_orc_unload(mod); return 2; }
    ce_orc_unload(mod);
    return 0;
}
#endif
