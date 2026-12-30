/* The program `lean` with another kernel. Its command line and all that follows from it are Lean's own: this
 * file does what the main function of Lean does, and takes the place of the two functions that ask the kernel. */
#include <getopt.h>
#include <lean/lean.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern char **lean_setup_args(int, char **);
extern lean_obj_res lean_init_search_path(void);
extern lean_obj_res lean_enable_initializer_execution(void);
extern lean_obj_res lean_shell_options_mk(lean_obj_arg);
extern lean_obj_res lean_shell_options_process(lean_obj_arg options, uint32_t option, lean_obj_arg value);
extern uint8_t lean_shell_options_get_run(lean_obj_arg);
extern uint32_t lean_shell_options_get_num_threads(lean_obj_arg);
extern lean_obj_res lean_shell_main(lean_obj_arg arguments, lean_obj_arg options);

extern lean_obj_res initialize_CettaKernel(uint8_t builtin);
extern lean_obj_res cetta_kernel_setup(lean_obj_arg path);
extern lean_obj_res cetta_kernel_report(void);
extern lean_obj_res cetta_kernel_add_decl(lean_obj_arg env, size_t beats, size_t depth, lean_obj_arg decl, lean_obj_arg cancel);
extern uint8_t cetta_kernel_is_cancelled(lean_obj_arg token);
extern _Bool lean_facts_open(const char *path);
extern const char *cetta_lean_judge(_Bool quick, b_lean_obj_arg blocks, _Bool (*stop)(void), size_t *accepted, size_t *recalled, _Bool *decided);
extern void cetta_lean_forget(_Bool quick);
extern const char *cetta_lean_compare(b_lean_obj_arg blocks, const char *text, size_t length);

/* Lean lends the declaration and the last argument. An exported Lean function takes its arguments for its own. */
LEAN_EXPORT lean_obj_res lean_elab_add_decl(lean_obj_arg env, size_t beats, size_t depth, b_lean_obj_arg decl, b_lean_obj_arg cancel) {
    lean_inc(decl);
    lean_inc(cancel);
    return cetta_kernel_add_decl(env, beats, depth, decl, cancel);
}

/* One question at a time. In an editor a text changes while its last version is still being checked. Then the answer is
 * not wanted any more, and neither who asked nor who waits holds up the others. */
static pthread_mutex_t gate = PTHREAD_MUTEX_INITIALIZER;
static lean_object *token; /* of the question at hand, if it can be cancelled */

static _Bool is_cancelled(b_lean_obj_arg t) {
    if (!t) return 0;
    lean_inc(t);
    return cetta_kernel_is_cancelled(t);
}
static _Bool is_given_up(void) { return is_cancelled(token); }

/* The caller holds CANCEL until it leaves. */
LEAN_EXPORT uint8_t cetta_kernel_enter(b_lean_obj_arg cancel) {
    lean_object *t = lean_is_scalar(cancel) ? NULL : lean_ctor_get(cancel, 0);
    while (!is_cancelled(t)) {
        struct timespec until;
        clock_gettime(CLOCK_REALTIME, &until);
        if ((until.tv_nsec += 5000000) >= 1000000000) {
            until.tv_nsec -= 1000000000;
            ++until.tv_sec;
        }
        if (pthread_mutex_timedlock(&gate, &until)) continue;
        token = t;
        return 1;
    }
    return 0;
}
LEAN_EXPORT lean_obj_res cetta_kernel_leave(void) {
    token = NULL;
    pthread_mutex_unlock(&gate);
    return lean_box(0);
}
LEAN_EXPORT lean_obj_res cetta_kernel_forget(uint8_t quick) {
    cetta_lean_forget(quick);
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res cetta_kernel_judge(uint8_t quick, b_lean_obj_arg blocks, uint64_t turn) {
    size_t accepted, recalled;
    _Bool decided;
    (void)turn;
    const char *why = cetta_lean_judge(quick, blocks, is_given_up, &accepted, &recalled, &decided);
    const _Bool is_verdict = why && strcmp(why, "not on record") && strcmp(why, "interrupted");
    const char *verdict = !why ? "" : !is_verdict ? " " : decided ? " refused: " : " could not decide: ";
    if (!why) why = "";
    size_t room = 48 + strlen(verdict) + strlen(why);
    char *text = malloc(room);
    if (!text) return lean_mk_string("0 0 could not decide: memory");
    snprintf(text, room, "%zu %zu%s%s", accepted, recalled, verdict, why);
    lean_obj_res said = lean_mk_string(text);
    free(text);
    return said;
}

LEAN_EXPORT lean_obj_res cetta_kernel_compare(b_lean_obj_arg blocks, b_lean_obj_arg text, uint64_t turn) {
    (void)turn;
    const char *what = cetta_lean_compare(blocks, lean_string_cstr(text), lean_string_size(text) - 1);
    return lean_mk_string(what ? what : "");
}

/* KERNEL_VERSION is the digest of our kernel's object file. */
LEAN_EXPORT lean_obj_res cetta_kernel_version(b_lean_obj_arg unit) {
    (void)unit;
    return lean_mk_string(KERNEL_VERSION);
}

LEAN_EXPORT uint8_t cetta_record_open(b_lean_obj_arg path) { return lean_facts_open(lean_string_cstr(path)); }

static void report(void) {
    lean_object *text = cetta_kernel_report();
    fprintf(stderr, "%s\n", lean_string_cstr(text));
    lean_dec(text);
}

static const struct option words[] = {
    {"version", no_argument, 0, 'v'}, {"help", no_argument, 0, 'h'}, {"githash", no_argument, 0, 'g'},
    {"short-version", no_argument, 0, 'V'}, {"run", no_argument, 0, 'r'}, {"o", optional_argument, 0, 'o'},
    {"i", optional_argument, 0, 'i'}, {"stdin", no_argument, 0, 'I'}, {"root", required_argument, 0, 'R'},
    {"memory", required_argument, 0, 'M'}, {"trust", required_argument, 0, 't'}, {"profile", no_argument, 0, 'P'},
    {"stats", no_argument, 0, 'a'}, {"quiet", no_argument, 0, 'q'}, {"deps", no_argument, 0, 'd'},
    {"src-deps", no_argument, 0, 'O'}, {"deps-json", no_argument, 0, 'N'}, {"timeout", optional_argument, 0, 'T'},
    {"c", optional_argument, 0, 'c'}, {"bc", optional_argument, 0, 'b'}, {"features", no_argument, 0, 'f'},
    {"exitOnPanic", no_argument, 0, 'e'}, {"threads", required_argument, 0, 'j'}, {"tstack", required_argument, 0, 's'},
    {"server", no_argument, 0, 'S'}, {"worker", no_argument, 0, 'W'}, {"plugin", required_argument, 0, 'p'},
    {"load-dynlib", required_argument, 0, 'l'}, {"setup", required_argument, 0, 'u'}, {"error", required_argument, 0, 'E'},
    {"json", no_argument, 0, 'J'}, {"print-prefix", no_argument, 0, 'x'}, {"print-libdir", no_argument, 0, 'L'},
    {"incr-save", required_argument, 0, 'Y'}, {"incr-load", required_argument, 0, 'Z'},
    {"incr-header-save", required_argument, 0, 'H'}, {0, 0, 0, 0}
};
static const char letters[] = "PdD:o:i:b:c:C:qgvVht:j:rR:M:T:ap:eE:Y:Z:H:s:";

static lean_object *options;

static lean_object *run(int argc, char **argv) {
    lean_object *arguments = lean_box(0);
    for (int i = argc; i-- > 0;) {
        lean_object *cell = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(cell, 0, lean_mk_string(argv[i]));
        lean_ctor_set(cell, 1, arguments);
        arguments = cell;
    }
    return lean_shell_main(arguments, options);
}

static int failed(lean_object *result) {
    lean_io_result_show_error(result);
    lean_dec_ref(result);
    return 1;
}

int main(int argc, char **argv) {
    argv = lean_setup_args(argc, argv);
    lean_object *result = initialize_CettaKernel(1);
    if (!lean_io_result_is_ok(result)) return failed(result);
    lean_dec_ref(result);
    if (!lean_io_result_is_ok(result = lean_init_search_path())) return failed(result);
    lean_dec_ref(result);
    lean_dec(lean_enable_initializer_execution());
    options = lean_shell_options_mk(lean_box(0));
    for (int c; (c = getopt_long(argc, argv, letters, words, NULL)) != -1;) {
        lean_object *value = lean_box(0);
        if (optarg) {
            value = lean_alloc_ctor(1, 1, 0);
            lean_ctor_set(value, 0, lean_mk_string(optarg));
        }
        if (c == 'u') {
            if (!lean_io_result_is_ok(result = cetta_kernel_setup(lean_mk_string(optarg)))) return failed(result);
            lean_dec_ref(result);
        }
        result = lean_shell_options_process(options, (uint32_t)c, value);
        if (!lean_io_result_is_ok(result)) return (int)lean_unbox_uint32(lean_io_result_get_error(result));
        options = lean_io_result_get_value(result);
        lean_inc(options);
        lean_dec_ref(result);
        lean_inc(options);
        if (lean_shell_options_get_run(options)) break; /* the rest belongs to the program that is run */
    }
    lean_io_mark_end_initialization();
    lean_inc(options);
    lean_init_task_manager_using(lean_shell_options_get_num_threads(options));
    if (getenv("CETTA_KERNEL_REPORT")) atexit(report);
    result = lean_run_main(run, argc - optind, argv + optind);
    if (!lean_io_result_is_ok(result)) return failed(result);
    return (int)lean_unbox_uint32(lean_io_result_get_value(result));
}
