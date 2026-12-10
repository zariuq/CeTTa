/* Standalone development/test spawn wrapper & CLI for Cesta + MIR.
   Separated from cesta_mir.c so host runtimes (e.g. CeTTa opt) linking
   cesta_mir.c + jit_params.c have zero fork/execvp/system/popen dependencies. */
#define _POSIX_C_SOURCE 200809L
#include "cesta_mir.h"
#include "cesta.h"
#include "digest.h"

#include <errno.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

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

static bool run_jit_check(const char *cesta_bin, const char *cesta_path,
                          const CeMirOptions *opts, const char *mir_inc_dir,
                          const char *emit_c_path, const char *manifest_path,
                          char *error, size_t error_cap) {
    size_t ndefs = opts ? opts->ndefines : 0;
    size_t nparams = opts ? opts->nparams : 0;
    size_t max_args = 42 + (opts ? (opts->nallow_foreign + opts->ninclude_dirs + ndefs + nparams) * 2 : 0);
    const char **argv = calloc(max_args,sizeof(*argv));
    char **owned_defs = ndefs ? calloc(ndefs,sizeof(*owned_defs)) : NULL;
    char **owned_params = nparams ? calloc(nparams,sizeof(*owned_params)) : NULL;
    if (!argv || (ndefs && !owned_defs) || (nparams && !owned_params)) {
        free(argv); free(owned_defs); free(owned_params);
        set_err(error,error_cap,"out of memory");
        return false;
    }
    char max_pp_buf[32] = {0}, max_inl_buf[32] = {0};
    size_t k = 0;
    argv[k++] = cesta_bin;
    argv[k++] = "jit-check";
    argv[k++] = "--target"; argv[k++] = "mir";
    if (opts && opts->cc) { argv[k++] = "--cc"; argv[k++] = opts->cc; }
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
        for (size_t i = 0; i < nparams; ++i) {
            const char *pname = opts->params[i].name ? opts->params[i].name : "";
            const char *pval = opts->params[i].value ? opts->params[i].value : "";
            size_t need = strlen(pname) + strlen(pval) + 2;
            owned_params[i] = malloc(need);
            if (!owned_params[i]) {
                for (size_t j = 0; j < i; ++j) free(owned_params[j]);
                free(owned_params); free(owned_defs); free(argv);
                set_err(error,error_cap,"out of memory");
                return false;
            }
            snprintf(owned_params[i],need,"%s=%s",pname,pval);
            argv[k++] = "--param";
            argv[k++] = owned_params[i];
        }
    }
    argv[k++] = "--emit-c"; argv[k++] = emit_c_path;
    argv[k++] = "-o"; argv[k++] = manifest_path;
    argv[k++] = cesta_path;
    argv[k++] = "--";
    if (mir_inc_dir) {
        argv[k++] = "-isystem";
        argv[k++] = mir_inc_dir;
    }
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
            for (size_t j = 0; j < nparams; ++j) free(owned_params[j]);
            free(owned_params); free(owned_defs); free(argv);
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
        for (size_t i = 0; i < nparams; ++i) free(owned_params[i]);
        free(owned_params); free(owned_defs); free(argv);
        set_err(error,error_cap,"pipe failed: %s",strerror(errno));
        return false;
    }
    pid_t pid = fork();
    if (pid < 0) {
        close(pipefd[0]); close(pipefd[1]);
        for (size_t i = 0; i < ndefs; ++i) free(owned_defs[i]);
        for (size_t i = 0; i < nparams; ++i) free(owned_params[i]);
        free(owned_params); free(owned_defs); free(argv);
        set_err(error,error_cap,"fork failed: %s",strerror(errno));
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
    char errbuf[512];
    size_t errlen = 0;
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
            for (size_t i = 0; i < nparams; ++i) free(owned_params[i]);
            free(owned_params); free(owned_defs); free(argv);
            set_err(error,error_cap,"waitpid failed");
            return false;
        }
    }
    for (size_t i = 0; i < ndefs; ++i) free(owned_defs[i]);
    for (size_t i = 0; i < nparams; ++i) free(owned_params[i]);
    free(owned_params);
    free(owned_defs);
    free(argv);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        while (errlen && (errbuf[errlen - 1] == '\n' || errbuf[errlen - 1] == '\r'))
            errbuf[--errlen] = '\0';
        set_err(error,error_cap,"Cesta JIT admission failed: %s",errlen ? errbuf : "rejected");
        return false;
    }
    return true;
}

static bool write_mir_stddef(const char *inc_dir, const char *stddef_path, char *error, size_t error_cap) {
    if (mkdir(inc_dir,0700) != 0) {
        set_err(error,error_cap,"cannot create MIR stddef dir: %s",strerror(errno));
        return false;
    }
    static const char body[] =
        "#ifndef _CESTA_MIR_STDDEF_H\n"
        "#define _CESTA_MIR_STDDEF_H\n"
        "typedef __PTRDIFF_TYPE__ ptrdiff_t;\n"
        "typedef __SIZE_TYPE__ size_t;\n"
        "typedef __WCHAR_TYPE__ wchar_t;\n"
        "typedef struct { long long __max_align_ll; long double __max_align_ld; } max_align_t;\n"
        "#define NULL ((void *)0)\n"
        "#define offsetof(type, member) ((size_t)&(((type *)0)->member))\n"
        "#endif\n";
    FILE *f = fopen(stddef_path,"wb");
    if (!f || fwrite(body,1,sizeof(body) - 1,f) != sizeof(body) - 1 || fclose(f) != 0) {
        set_err(error,error_cap,"cannot write MIR stddef header");
        return false;
    }
    return true;
}

bool ce_mir_load_cesta(const char *cesta_bin, const char *cesta_path,
                       const CeMirOptions *opts,
                       CeMirModule **out_module,
                       CeMirStats *out_stats,
                       char *error, size_t error_cap) {
    if (!cesta_bin || !cesta_path || !out_module) {
        set_err(error,error_cap,"invalid arguments to ce_mir_load_cesta");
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
    snprintf(tmpdir,sizeof(tmpdir),"%s/cesta-mir-XXXXXX",base_tmp);
    char c_path[320] = {0}, m_path[320] = {0}, inc_dir[320] = {0}, stddef_path[352] = {0};
    bool made_dir = false, made_inc = false, ok = false;

    double t0 = now_us();
    if (!ce_read_file(&arena,cesta_path,&before,&ce_err)) {
        set_err(error,error_cap,"cannot read %s: %s",cesta_path,ce_err.message);
        goto done;
    }
    char before_sha[65], after_sha[65];
    sha256_bytes(before.data,before.len,before_sha);

    if (!mkdtemp(tmpdir)) {
        set_err(error,error_cap,"cannot create temp admission directory: %s",strerror(errno));
        goto done;
    }
    made_dir = true;
    snprintf(c_path,sizeof(c_path),"%s/admitted.i",tmpdir);
    snprintf(m_path,sizeof(m_path),"%s/admitted.manifest",tmpdir);
    snprintf(inc_dir,sizeof(inc_dir),"%s/inc",tmpdir);
    snprintf(stddef_path,sizeof(stddef_path),"%s/stddef.h",inc_dir);
    if (!write_mir_stddef(inc_dir,stddef_path,error,error_cap)) goto done;
    made_inc = true;

    if (!run_jit_check(cesta_bin,cesta_path,opts,inc_dir,c_path,m_path,error,error_cap)) goto done;

    /* TOCTOU check: input must be byte-identical before and after admission. */
    if (!ce_read_file(&arena,cesta_path,&after,&ce_err)) {
        set_err(error,error_cap,"cannot re-read %s after admission: %s",cesta_path,ce_err.message);
        goto done;
    }
    sha256_bytes(after.data,after.len,after_sha);
    if (memcmp(before_sha,after_sha,64) != 0) {
        set_err(error,error_cap,"source file changed during JIT admission (TOCTOU refused)");
        goto done;
    }
    if (!ce_read_file(&arena,c_path,&c_text,&ce_err) ||
        !ce_read_file(&arena,m_path,&m_text,&ce_err)) {
        set_err(error,error_cap,"cannot read admitted JIT artifacts: %s",ce_err.message);
        goto done;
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

    CeMirOptions compile_opts = opts ? *opts : (CeMirOptions){0};
    compile_opts.defines = NULL;
    compile_opts.ndefines = 0;
    compile_opts.params = NULL;
    compile_opts.nparams = 0;
    compile_opts.include_dirs = NULL;
    compile_opts.ninclude_dirs = 0;

    CeMirStats stats = {0};
    if (!ce_mir_compile_admitted((const char *)c_text.data,c_text.len,
                                 (const char *)m_text.data,m_text.len,
                                 cesta_path,&compile_opts,out_module,&stats,error,error_cap))
        goto done;
    if (memcmp(stats.source_sha256,before_sha,64) != 0) {
        ce_mir_unload(*out_module);
        *out_module = NULL;
        set_err(error,error_cap,"manifest source-sha256 disagrees with input document");
        goto done;
    }
    stats.admit_us = admit_us;
    if (out_stats) *out_stats = stats;
    ok = true;

done:
    if (made_inc) {
        unlink(stddef_path);
        rmdir(inc_dir);
    }
    if (made_dir) {
        if (c_path[0]) unlink(c_path);
        if (m_path[0]) unlink(m_path);
        rmdir(tmpdir);
    }
    ce_arena_free(&arena);
    return ok;
}

#ifndef CESTA_MIR_LIB_ONLY

static void host_trap_abort(void) { abort(); }
static int host_mix_impl(int a, int b) { return (a * 31) ^ (b + 17); }

typedef struct { const uint32_t *data; size_t len; } CheckedReadU32;
typedef struct { uint32_t *data; size_t len; } CheckedWriteU32;
typedef struct { int x; int y; int acc; } StepRecord;

static int parse_define(const char *arg, CeMirDefine *out) {
    const char *eq = strchr(arg,'=');
    if (!eq) {
        out->name = arg;
        out->value = "1";
        return 1;
    }
    size_t n = (size_t)(eq - arg);
    char *name = malloc(n + 1);
    if (!name) return 0;
    memcpy(name,arg,n);
    name[n] = '\0';
    out->name = name;
    out->value = eq + 1;
    return 1;
}

int main(int argc, char **argv) {
    const char *cesta_bin = "./build/cesta";
    const char *harness = NULL;
    const char *source = NULL;
    const char *func = NULL;
    const char *allow_foreign[32];
    size_t nallow = 0;
    const char *include_dirs[16];
    size_t nincludes = 0;
    CeMirDefine defines[32];
    size_t ndefines = 0;
    CeMirParam params[32];
    size_t nparams = 0;
    bool bind_host_mix = false;
    bool bind_trap = false;
    const char *trap_name = "abort";
    CeMirOptions opts = {.mode="borrow-write",.opt_level=2};
    int arg_start = argc;

    for (int i = 1; i < argc; ++i) {
        if (!strcmp(argv[i],"--cesta") && i + 1 < argc) cesta_bin = argv[++i];
        else if (!strcmp(argv[i],"--cc") && i + 1 < argc) opts.cc = argv[++i];
        else if (!strcmp(argv[i],"--mode") && i + 1 < argc) opts.mode = argv[++i];
        else if (!strcmp(argv[i],"--opt") && i + 1 < argc) opts.opt_level = (unsigned)strtoul(argv[++i],NULL,10);
        else if (!strcmp(argv[i],"--interp")) opts.interpret = true;
        else if (!strcmp(argv[i],"--lazy")) opts.lazy = true;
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
        } else if (!strcmp(argv[i],"--param") && i + 1 < argc && nparams < 32) {
            CeMirDefine tmp = {0};
            if (!parse_define(argv[++i],&tmp)) return 2;
            params[nparams++] = (CeMirParam){.name=tmp.name,.value=tmp.value};
        } else if (!strcmp(argv[i],"--exec") && i + 3 < argc) {
            harness = argv[++i];
            source = argv[++i];
            func = argv[++i];
            arg_start = i + 1;
            break;
        } else {
            fprintf(stderr,"usage: cesta-mir [--cesta BIN] [--mode pure|borrow-write|host] [--interp] [--opt N] "
                           "[-D NAME=VAL]... [--param NAME=VAL]... [--allow-foreign SYM]... [--bind-trap SYM] [--bind-host-mix] "
                           "--exec HARNESS SOURCE.cesta FUNC [ARGS...]\n");
            return 2;
        }
    }
    if (!harness || !source || !func) {
        fputs("cesta-mir: --exec HARNESS SOURCE.cesta FUNC is required\n",stderr);
        return 2;
    }

    CeMirSymbol symbols[4];
    size_t nsymbols = 0;
    if (bind_trap) symbols[nsymbols++] = (CeMirSymbol){trap_name,(void *)(uintptr_t)host_trap_abort};
    if (bind_host_mix) symbols[nsymbols++] = (CeMirSymbol){"host_mix",(void *)(uintptr_t)host_mix_impl};
    opts.allow_foreign = allow_foreign;
    opts.nallow_foreign = nallow;
    opts.include_dirs = include_dirs;
    opts.ninclude_dirs = nincludes;
    opts.symbols = symbols;
    opts.nsymbols = nsymbols;
    opts.defines = defines;
    opts.ndefines = ndefines;
    opts.params = params;
    opts.nparams = nparams;

    CeMirModule *mod = NULL;
    CeMirStats stats = {0};
    char err[512] = {0};
    if (!ce_mir_load_cesta(cesta_bin,source,&opts,&mod,&stats,err,sizeof(err))) {
        fprintf(stderr,"cesta-mir: %s\n",err);
        return 1;
    }

    void *addr = ce_mir_lookup(mod,func);
    if (!addr) {
        fprintf(stderr,"cesta-mir: export '%s' not found\n",func);
        ce_mir_unload(mod);
        return 1;
    }

    if (!strcmp(harness,"u64-2")) {
        if (argc - arg_start != 2) { ce_mir_unload(mod); return 2; }
        uint64_t a = strtoull(argv[arg_start],NULL,10);
        uint64_t b = strtoull(argv[arg_start + 1],NULL,10);
        uint64_t (*fn)(uint64_t, uint64_t);
        memcpy(&fn,&addr,sizeof(fn));
        uint64_t res = fn(a,b);
        printf("result=%llu admit_us=%.1f c2mir_us=%.1f link_gen_us=%.1f pure=%d heap_bytes=%zu code_bytes=%zu\n",
               (unsigned long long)res,stats.admit_us,stats.c2mir_us,stats.link_gen_us,
               ce_mir_is_pure(mod,func) ? 1 : 0,stats.heap_bytes,stats.code_bytes);
    } else if (!strcmp(harness,"i32-2")) {
        if (argc - arg_start != 2) { ce_mir_unload(mod); return 2; }
        int a = (int)strtol(argv[arg_start],NULL,10);
        int b = (int)strtol(argv[arg_start + 1],NULL,10);
        int (*fn)(int, int);
        memcpy(&fn,&addr,sizeof(fn));
        int res = fn(a,b);
        printf("result=%d admit_us=%.1f c2mir_us=%.1f link_gen_us=%.1f pure=%d heap_bytes=%zu code_bytes=%zu\n",
               res,stats.admit_us,stats.c2mir_us,stats.link_gen_us,
               ce_mir_is_pure(mod,func) ? 1 : 0,stats.heap_bytes,stats.code_bytes);
    } else if (!strcmp(harness,"span-u32-sum")) {
        size_t n = (size_t)(argc - arg_start);
        uint32_t *arr = calloc(n ? n : 1,sizeof(*arr));
        for (size_t i = 0; i < n; ++i) arr[i] = (uint32_t)strtoul(argv[arg_start + (int)i],NULL,10);
        CheckedReadU32 span = {arr,n};
        uint64_t (*fn)(CheckedReadU32);
        memcpy(&fn,&addr,sizeof(fn));
        uint64_t res = fn(span);
        free(arr);
        printf("result=%llu admit_us=%.1f c2mir_us=%.1f link_gen_us=%.1f pure=%d heap_bytes=%zu code_bytes=%zu\n",
               (unsigned long long)res,stats.admit_us,stats.c2mir_us,stats.link_gen_us,
               ce_mir_is_pure(mod,func) ? 1 : 0,stats.heap_bytes,stats.code_bytes);
    } else if (!strcmp(harness,"span-u32-copy")) {
        size_t n = (size_t)(argc - arg_start);
        uint32_t *src_arr = calloc(n ? n : 1,sizeof(*src_arr));
        uint32_t *dst_arr = calloc(n ? n : 1,sizeof(*dst_arr));
        for (size_t i = 0; i < n; ++i) src_arr[i] = (uint32_t)strtoul(argv[arg_start + (int)i],NULL,10);
        CheckedReadU32 src = {src_arr,n};
        CheckedWriteU32 dst = {dst_arr,n};
        void (*fn)(CheckedReadU32, CheckedWriteU32);
        memcpy(&fn,&addr,sizeof(fn));
        fn(src,dst);
        printf("result=");
        for (size_t i = 0; i < n; ++i) printf("%s%u",i ? "," : "",dst_arr[i]);
        printf(" admit_us=%.1f c2mir_us=%.1f link_gen_us=%.1f pure=%d heap_bytes=%zu code_bytes=%zu\n",
               stats.admit_us,stats.c2mir_us,stats.link_gen_us,
               ce_mir_is_pure(mod,func) ? 1 : 0,stats.heap_bytes,stats.code_bytes);
        free(src_arr); free(dst_arr);
    } else if (!strcmp(harness,"native-record")) {
        if (argc - arg_start != 4) { ce_mir_unload(mod); return 2; }
        StepRecord r = {
            (int)strtol(argv[arg_start],NULL,10),
            (int)strtol(argv[arg_start + 1],NULL,10),
            (int)strtol(argv[arg_start + 2],NULL,10)
        };
        int k = (int)strtol(argv[arg_start + 3],NULL,10);
        int (*fn)(StepRecord *, int);
        memcpy(&fn,&addr,sizeof(fn));
        int res = fn(&r,k);
        printf("result=%d,%d,%d,%d admit_us=%.1f c2mir_us=%.1f link_gen_us=%.1f pure=%d heap_bytes=%zu code_bytes=%zu\n",
               res,r.x,r.y,r.acc,stats.admit_us,stats.c2mir_us,stats.link_gen_us,
               ce_mir_is_pure(mod,func) ? 1 : 0,stats.heap_bytes,stats.code_bytes);
    } else if (!strcmp(harness,"bench-u64-2")) {
        if (argc - arg_start != 3) { ce_mir_unload(mod); return 2; }
        uint64_t iters = strtoull(argv[arg_start],NULL,10);
        uint64_t a = strtoull(argv[arg_start + 1],NULL,10);
        uint64_t b = strtoull(argv[arg_start + 2],NULL,10);
        uint64_t (*fn)(uint64_t, uint64_t);
        memcpy(&fn,&addr,sizeof(fn));
        uint64_t acc = 0;
        double t0 = now_us();
        for (uint64_t i = 0; i < iters; ++i) acc += fn(a + (i & 255u),b + ((i >> 4) & 255u));
        double elapsed_us = now_us() - t0;
        printf("result=%llu iters=%llu admit_us=%.1f c2mir_us=%.1f link_gen_us=%.1f exec_us=%.1f ns_per_call=%.2f heap_bytes=%zu code_bytes=%zu\n",
               (unsigned long long)acc,(unsigned long long)iters,stats.admit_us,
               stats.c2mir_us,stats.link_gen_us,elapsed_us,
               iters ? (elapsed_us * 1000.0) / (double)iters : 0.0,
               stats.heap_bytes,stats.code_bytes);
    } else {
        fprintf(stderr,"cesta-mir: unknown harness '%s'\n",harness);
        ce_mir_unload(mod);
        return 2;
    }

    ce_mir_unload(mod);
    return 0;
}
#endif
