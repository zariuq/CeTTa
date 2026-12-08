/* Exercise the same borrowed observation entry against a held native store. */
#include "native/megalodon/mg_comparison_view_v1.h"

static MgStatus megalodon_compare(MgEnv env, const MgTm *left, const MgTm *right, uint64_t work,
                                  bool *equal, size_t *probes, FILE *report) {
    if (probes) *probes = 0;
    if (!env.theory || !left || !right || !equal) return MG_MALFORMED;
    if (env.theory->closed || env.rev > env.theory->rev) return MG_UNFINISHED;
    MgComparisonView source = {.env = env, .probes = probes};
    CettaRankedViewV1 view = mg_comparison_view(&source);
    CettaRankedObservationV1 result = {0};
    const CettaRankedComparisonProviderV1 *provider = cetta_ranked_comparison_v1();
    MgStatus status = mg_comparison_status(provider->observe(&view, "Tm",
        (CettaRankedTermV1){left, MG_VIEW_TM}, (CettaRankedTermV1){right, MG_VIEW_TM}, work, &result));
    if (status == MG_OK) {
        if (report && fwrite(result.trace, 1, result.length, report) != result.length)
            status = MG_NOMEM;
        else
            *equal = result.equal;
    }
    provider->release(result.trace);
    return status;
}
