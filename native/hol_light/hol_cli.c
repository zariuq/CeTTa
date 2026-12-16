#include "hol_cli.h"
#include "hol_compiled_kernel.h"
#include "eval.h"

#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

static bool interrupted(void *unused) {
    (void)unused;
    return eval_native_interrupted();
}

HolReplay *cetta_hol_read_stream(HolKernel *kernel, FILE *file,
                                HolAxiomPolicy policy, HolStatus *status) {
    *status = HOL_OK;
    HolReplay *replay = hol_replay_new(kernel, NULL, policy);
    if (!replay) { *status = HOL_NOMEM; return NULL; }
    HolReplayState state = HOL_REPLAY_NEED_INPUT;
    unsigned char bytes[65536];
    while (state == HOL_REPLAY_NEED_INPUT || state == HOL_REPLAY_RUNNING) {
        if (interrupted(NULL)) { *status = HOL_INTERRUPTED; break; }
        if (state == HOL_REPLAY_NEED_INPUT) {
            size_t n = fread(bytes, 1, sizeof bytes, file);
            if (ferror(file)) { *status = HOL_MALFORMED; break; }
            state = hol_replay_feed(replay, bytes, n, feof(file) != 0);
        }
        if (state == HOL_REPLAY_RUNNING || state == HOL_REPLAY_NEED_INPUT)
            state = hol_replay_resume(replay, 256);
    }
    return replay;
}

HolKernel *cetta_hol_open(const HolConfig *config, CettaProofEngines engines, HolStatus *status) {
    *status = HOL_NOMEM;
    HolKernel *kernel = engines.primary == CETTA_ENGINE_AUTO ? hol_kernel_new(config) :
        hk_kernel_new_mode(config, RC_KERNEL_NATIVE_ORACLE);
    if (!kernel) return NULL;
    CettaProofPrograms *programs = &kernel->programs;
    if (!cetta_proof_programs_open(programs, CETTA_CHECK_KERNEL_HOL, engines, &hol_inferences)) {
        hol_kernel_free(kernel);
        *status = HOL_DISAGREEMENT;
        return NULL;
    }
    kernel->procedure = programs->primary.terms ? &programs->primary : NULL;
    kernel->peer = programs->peer.terms ? &programs->peer : NULL;
    kernel->compare_proofs = engines.compare != CETTA_ENGINE_AUTO;
    *status = HOL_OK;
    return kernel;
}

int cetta_hol_run_file(const char *path, HolAxiomPolicy policy, uint64_t fuel, uint32_t max_depth,
                       bool count_only, bool no_results, bool statistics, CettaProofEngines engines) {
    FILE *file = !strcmp(path, "-") ? stdin : fopen(path, "rb");
    if (!file) { perror(path); return 4; }
    HolConfig config = {.max_depth = max_depth};
    HolStatus status;
    HolKernel *kernel = cetta_hol_open(&config, engines, &status);
    if (!kernel) {
        if (file != stdin) fclose(file);
        fputs(status == HOL_NOMEM ? "(hol:resource \"kernel allocation\")\n" :
              "(hol:error \"proof procedure\")\n", stderr);
        return status == HOL_NOMEM ? 3 : 4;
    }
    hol_set_fuel(kernel, fuel);
    hol_set_interrupt_poll(kernel, interrupted, NULL);
    HolReplay *replay = cetta_hol_read_stream(kernel, file, policy, &status);
    if (file != stdin) fclose(file);
    int result = 0;
    HolReplayInfo info = {0};
    if (replay) hol_replay_info(replay, &info);
    if (kernel->disagreement) {
        fputs("(hol:error \"theorem disagreement\")\n", stderr);
        result = 4;
    } else if (status != HOL_OK || !replay || hol_replay_state(replay) != HOL_REPLAY_ACCEPTED) {
        if (status == HOL_OK) status = hol_replay_status(replay);
        fprintf(stderr, "(hol:%s \"%s\" \"%s\" %" PRIu64 ")\n",
                status == HOL_REFUSED || status == HOL_POLICY ? "refused" :
                status == HOL_NOMEM || status == HOL_LIMIT || status == HOL_INTERRUPTED ? "resource" : "error",
                hol_status_name(status), replay ? hol_reason_name(hol_replay_reason(replay)) : "allocation",
                info.records);
        result = status == HOL_REFUSED || status == HOL_POLICY ? 1 :
            status == HOL_NOMEM || status == HOL_LIMIT || status == HOL_INTERRUPTED ? 3 : 2;
    } else if (info.failed) {
        fputs("(hol:refused \"probe stream contains refused records\")\n", stderr);
        result = 1;
    } else if (count_only) {
        if (!no_results) printf("%" PRIu64 "\n", info.emitted);
    } else if (!no_results) {
        for (uint64_t i = 0; i < info.emitted; ++i) {
            HolRef theorem = HOL_NULL;
            uint64_t ordinal;
            size_t length;
            status = hol_replay_next(replay, &theorem, &ordinal);
            if (status == HOL_OK) status = hol_print(kernel, theorem, NULL, 0, &length);
            char *text = status == HOL_OK && length < SIZE_MAX ? malloc(length + 1) : NULL;
            if (status == HOL_OK && !text) status = HOL_NOMEM;
            if (status == HOL_OK) status = hol_print(kernel, theorem, text, length + 1, &length);
            if (status == HOL_OK) printf("%s\n", text);
            free(text);
            if (theorem) hol_ref_release(kernel, theorem);
            if (status != HOL_OK) { fprintf(stderr, "hol:error output %s\n", hol_status_name(status)); result = 3; break; }
        }
        if (!result) printf("(hol:accepted %" PRIu64 " %" PRIu64 ")\n", info.records, info.emitted);
    }
    if (statistics) {
        HolStats stats;
        if (replay) hol_replay_info(replay, &info);
        hol_stats(kernel, &stats);
        fprintf(stderr, "(HolKernelStats records=%" PRIu64 " delivered=%" PRIu64
                " live-bytes=%zu peak-bytes=%zu journal-bytes=%zu journal-events=%zu)\n",
                info.records, info.delivered, stats.bytes_live, stats.bytes_peak,
                stats.journal_bytes, stats.journal_events);
    }
    if (getenv("HOL_KERNEL_PROFILE")) {
        RcKernelStats ck = hol_ck_stats_for_kernel(kernel);
        double total_ms = (double)(ck.sync_ns + ck.encode_ns + ck.module_ns + ck.decode_ns) / 1e6;
        fprintf(stderr,
                "hol-kernel-stats: calls=%llu rule_apps=%llu sync=%.2fms encode=%.2fms "
                "module=%.2fms decode=%.2fms total=%.2fms\n",
                (unsigned long long)ck.calls, (unsigned long long)ck.rule_apps,
                (double)ck.sync_ns / 1e6, (double)ck.encode_ns / 1e6,
                (double)ck.module_ns / 1e6, (double)ck.decode_ns / 1e6, total_ms);
        hol_ck_dump_profile(stderr);
    }
    if (fflush(stdout) || ferror(stdout)) result = 4;
    hol_replay_free(replay);
    hol_kernel_free(kernel);
    return result;
}
