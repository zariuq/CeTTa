#include "tc_guest.h"
#include <dlfcn.h>
#include <pthread.h>
#include <string.h>

/* For independently installed CeTTa builds. The dynamic loader selects the
   versioned Tcalc library once; its code must outlive every issued handle. */
static pthread_once_t providers_once = PTHREAD_ONCE_INIT;
static const TcGuestProvider *dedukti, *megalodon;

static const TcGuestProvider *provider(void *library, const char *entry) {
    void *symbol = dlsym(library, entry);
    const TcGuestProvider *(*get)(void);
    _Static_assert(sizeof get == sizeof symbol, "POSIX function pointer size");
    memcpy(&get, &symbol, sizeof get);
    return get ? get() : NULL;
}

static void load_providers(void) {
    void *library = dlopen("libtcalc_guests.so.1", RTLD_NOW | RTLD_LOCAL);
    if (library) {
        dedukti = provider(library, "tcg_dk_provider_v1");
        megalodon = provider(library, "tcg_mg_provider_v1");
    }
}

const TcGuestProvider *tcg_dk_provider_v1(void) {
    pthread_once(&providers_once, load_providers);
    return dedukti;
}

const TcGuestProvider *tcg_mg_provider_v1(void) {
    pthread_once(&providers_once, load_providers);
    return megalodon;
}
