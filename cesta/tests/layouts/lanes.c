#include "lanes.h"
#include <pthread.h>
#include <stdio.h>

#ifdef PLAIN
static uint32_t word;
#define SET(f, v) (word = Lanes_set_##f(word, v))
#define LOAD() (word)
#else
static _Atomic uint32_t word;
#define SET(f, v) Lanes_atomic_set_##f(&word, v)
#define LOAD() Lanes_atomic_load(&word)
#endif

#define LANE(f, last) static void *lane_##f(void *arg) { (void)arg; for (unsigned i = 0; i < 20000; ++i) { SET(f, i % 200); } SET(f, last); return NULL; }
LANE(a, 201) LANE(b, 202) LANE(c, 203) LANE(d, 204)

int main(void) {
    pthread_t t[4];
    pthread_create(&t[0], NULL, lane_a, NULL); pthread_create(&t[1], NULL, lane_b, NULL);
    pthread_create(&t[2], NULL, lane_c, NULL); pthread_create(&t[3], NULL, lane_d, NULL);
    unsigned long seen = 0;
    for (int i = 0; i < 20000; ++i) seen += Lanes_a(LOAD());
    for (int i = 0; i < 4; ++i) pthread_join(t[i], NULL);
    uint32_t w = LOAD();
    if (Lanes_a(w) != 201 || Lanes_b(w) != 202 || Lanes_c(w) != 203 || Lanes_d(w) != 204) {
        fprintf(stderr, "lost update: %08x (%lu)\n", (unsigned)w, seen); return 1;
    }
    return 0;
}
