/* Signals. The system tells of one at any time, and then it is only noted. Between
 * two goals the machine looks at what was noted, and runs the predicate that the
 * program has chosen for it like any other goal. An operation that waits for input,
 * for a process or for time gives up what it has begun, and its call is made again
 * after that. So no handler ever sees an operation that is half done. */
#define _GNU_SOURCE
#include "activation.h"
#include <errno.h>
#include <math.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <time.h>

#ifdef __APPLE__
/* Here a signal that comes just before the wait is seen a little later. */
static int ppoll(struct pollfd *wanted, nfds_t n, const struct timespec *time, const sigset_t *mask) {
    if (mask)
        pthread_sigmask(SIG_SETMASK, mask, NULL);
    double ms = ceil((double)time->tv_sec * 1e3 + (double)time->tv_nsec / 1e6);
    return poll(wanted, n, (int)fmin(ms, mask ? 100 : INT_MAX));
}
#endif

/* A bit for each signal, from the first one on. */
_Atomic uint64_t pl_arrived;
enum { SIGNALS = 64 };
static uint64_t bit(int number) {
    return UINT64_C(1) << (number - 1);
}
static const struct {
    const char *name;
    int number;
} names[] = {
    {"hup", SIGHUP},   {"int", SIGINT},   {"quit", SIGQUIT},     {"ill", SIGILL},   {"trap", SIGTRAP},
    {"abrt", SIGABRT}, {"bus", SIGBUS},   {"fpe", SIGFPE},       {"kill", SIGKILL}, {"usr1", SIGUSR1},
    {"segv", SIGSEGV}, {"usr2", SIGUSR2}, {"pipe", SIGPIPE},     {"alrm", SIGALRM}, {"term", SIGTERM},
#ifdef SIGSTKFLT
    {"stkflt", SIGSTKFLT},
#endif
    {"chld", SIGCHLD}, {"cont", SIGCONT}, {"stop", SIGSTOP},     {"tstp", SIGTSTP}, {"ttin", SIGTTIN},
    {"ttou", SIGTTOU}, {"urg", SIGURG},   {"xcpu", SIGXCPU},     {"xfsz", SIGXFSZ}, {"vtalrm", SIGVTALRM},
    {"prof", SIGPROF}, {"winch", SIGWINCH},
#ifdef SIGIO
    {"io", SIGIO},
#endif
#ifdef SIGPWR
    {"pwr", SIGPWR},
#endif
    {"sys", SIGSYS}};
enum { NAMES = sizeof(names) / sizeof(*names) };

/* The number of a signal, given by that or by its name, usr1 or 'SIGUSR1', or 0. */
int pl_signal_number(const Atom *v) {
    if (pl_is_int64(v))
        return v->ground.ival > 0 && v->ground.ival <= SIGNALS ? (int)v->ground.ival : 0;
    for (size_t i = 0; v->kind == ATOM_SYMBOL && i < NAMES; i++) {
        char full[16] = "SIG";
        for (size_t k = 0; (full[k + 3] = names[i].name[k]); k++)
            full[k + 3] = (char)(full[k + 3] - (full[k + 3] >= 'a' ? 'a' - 'A' : 0));
        if (pl_has(v, names[i].name, 0) || pl_has(v, full, 0))
            return names[i].number;
    }
    return 0;
}
static Atom *name_of(Pl *p, int number) {
    for (size_t i = 0; i < NAMES; i++)
        if (names[i].number == number)
            return pl_symbol_atom(p, names[i].name);
    return pl_integer_atom(p, number);
}

/* What becomes of a signal. A predicate called NAME gets it. */
typedef struct {
    enum { UNCHANGED, DEFAULT, IGNORED, RAISED, DEBUGGED, CALLED } how;
    Name module, name;
} Reaction;
struct PlReactions {
    Reaction to[SIGNALS + 1];
    int alert;
};
static const struct {
    const char *name;
    int how;
} special[] = {{"default", DEFAULT}, {"ignore", IGNORED}, {"throw", RAISED}, {"debug", DEBUGGED}};

/* The process has one reaction to a signal, whichever session chose it. The one
 * from BEFORE comes back when no session is concerned with it any more. */
static struct {
    pthread_mutex_t lock;
    unsigned users[SIGNALS + 1];
    struct sigaction before[SIGNALS + 1];
} host = {.lock = PTHREAD_MUTEX_INITIALIZER};

static void note(int number, siginfo_t *info, void *context) {
    (void)context;
    bool fault = number == SIGSEGV || number == SIGBUS || number == SIGILL || number == SIGFPE;
    /* The system made this one, and would do so again for ever. */
    if (fault && info->si_code > 0)
        sigaction(number, &host.before[number], NULL);
    else
        atomic_fetch_or(&pl_arrived, bit(number));
}
static void react(int number, int how, bool first) {
    struct sigaction to = {.sa_flags = SA_SIGINFO | SA_RESTART | SA_ONSTACK, .sa_sigaction = note};
    sigemptyset(&to.sa_mask);
    pthread_mutex_lock(&host.lock);
    if (first && !host.users[number]++)
        sigaction(number, NULL, &host.before[number]);
    if (how == DEFAULT && host.before[number].sa_handler != SIG_IGN)
        to = host.before[number];
    else if (how == DEFAULT || how == IGNORED)
        to = (struct sigaction){.sa_handler = how == IGNORED ? SIG_IGN : SIG_DFL};
    if (how == DEFAULT || how == IGNORED)
        atomic_fetch_and(&pl_arrived, ~bit(number));
    /* The system refuses this for some, kill among them. */
    (void)sigaction(number, &to, NULL);
    pthread_mutex_unlock(&host.lock);
}
void pl_free_reactions(Pl *p) {
    struct PlReactions *all = p->reactions;
    p->heeded = 0;
    if (!all)
        return;
    pthread_mutex_lock(&host.lock);
    for (int n = 1; n <= SIGNALS; n++)
        if (all->to[n].how != UNCHANGED && !--host.users[n])
            (void)sigaction(n, &host.before[n], NULL);
    pthread_mutex_unlock(&host.lock);
    p->reactions = NULL;
}
static struct PlReactions *reactions(Pl *p) {
    if (!p->reactions)
        p->reactions = pl_alloc(&p->db, sizeof(*p->reactions));
    return p->reactions;
}
/* The standalone interpreter reports a closed pipe as a write error.
 * A library session must leave its host's signal disposition alone. */
void pl_cli_signals(Pl *p) {
    Reaction *pipe = &reactions(p)->to[SIGPIPE];
    react(SIGPIPE, IGNORED, pipe->how == UNCHANGED);
    pipe->how = IGNORED;
}
/* As a module sees it. */
static Atom *shown(Pl *p, int number, Name module) {
    Reaction to = p->reactions ? p->reactions->to[number] : (Reaction){0};
    if (to.how == CALLED) {
        Atom *name = pl_symbol_atom(p, to.name);
        return to.module == module ? name : pl_term(p, ":", pl_module_atom(p, to.module), name);
    }
    for (size_t i = 0; to.how != UNCHANGED && i < sizeof(special) / sizeof(*special); i++)
        if (special[i].how == (int)to.how)
            return pl_symbol_atom(p, special[i].name);
    struct sigaction now;
    bool ignored = !sigaction(number, NULL, &now) && now.sa_handler == SIG_IGN;
    return pl_symbol_atom(p, ignored ? "ignore" : "default");
}

static void choose(Pl *p, int number, Reaction to) {
    Reaction *now = &reactions(p)->to[number];
    bool heeds = to.how >= RAISED;
    p->heeded = heeds ? p->heeded | bit(number) : p->heeded & ~bit(number);
    if (!heeds)
        p->run.injected &= ~bit(number);
    react(number, to.how, now->how == UNCHANGED);
    *now = to;
}
bool pl_debugs_interrupt(const Pl *p) {
    return p->reactions && p->reactions->to[SIGINT].how == DEBUGGED;
}
void pl_debug_interrupt(Pl *p, bool on) {
    if (on != pl_debugs_interrupt(p))
        choose(p, SIGINT, (Reaction){.how = on ? DEBUGGED : DEFAULT});
}
/* on_signal(+Signal, -Old, :New) */
static bool on_signal(Pl *p, const PlCall *call) {
    Atom *x = call->args[0];
    const Atom *v = pl_value(p, x);
    int number = pl_signal_number(v);
    if (!number)
        return v->kind == ATOM_SYMBOL ? pl_atom_domain(p, "signal", x)
                                      : pl_atom_type(p, pl_is_int64(v) ? "signal" : "signal_name", x);
    if (!meet(p, call->args[1], shown(p, number, call->module)))
        return false;
    Reaction to = {.how = CALLED, .module = call->module};
    Atom *name = pl_unqualified(p, call->args[2], "module", &to.module);
    if (!name)
        return false;
    if (name->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "signal_handler", name);
    to.name = pl_symbol_spelling(p, atom_symbol_current_id(name));
    for (size_t i = 0; i < sizeof(special) / sizeof(*special); i++)
        if (!strcmp(to.name, special[i].name))
            to.how = special[i].how;
    const Reaction *now = p->reactions ? &p->reactions->to[number] : NULL;
    bool same = now ? now->how == to.how && now->module == to.module && now->name == to.name
                    : to.how == DEFAULT;
    if (!same && !pl_may_change_process(p, "on_signal", "signal", x))
        return false;
    choose(p, number, to);
    return true;
}

/* current_signal(?Name, ?Number, ?Handler) */
static bool current_signal(Pl *p, const PlCall *call) {
    const Atom *name = pl_value(p, call->args[0]), *number = pl_value(p, call->args[1]);
    if (number->kind != ATOM_VAR && !pl_is_int64(number) && !pl_is_bigint(number))
        return pl_atom_type(p, "integer", call->args[1]);
    int only = number->kind != ATOM_VAR ? pl_signal_number(number)
               : name->kind != ATOM_VAR ? pl_signal_number(name) : 0;
    bool open = number->kind == ATOM_VAR && name->kind == ATOM_VAR;
    PlAnswers found = {0};
    for (int n = open ? 1 : only; n && n <= (open ? SIGNALS : only); n++) {
        Atom *called = name_of(p, n);
        if (called->kind == ATOM_SYMBOL)
            pl_answer(p, call, &found, called, pl_integer_atom(p, n), shown(p, n, call->module));
    }
    return pl_answers(p, call, &found);
}
/* prolog_alert_signal(-Old, +New): SWI-Prolog sends itself this signal to wake up
 * what waits in the system. Here nothing needs that, and it is only remembered. */
static bool alert_signal(Pl *p, const PlCall *call) {
    int old = p->reactions ? p->reactions->alert : 0;
    if (!meet(p, call->args[0], old ? name_of(p, old) : pl_integer_atom(p, 0)))
        return false;
    const Atom *to = pl_value(p, call->args[1]);
    int number = pl_signal_number(to);
    if (!number && !(pl_is_int64(to) && !to->ground.ival))
        return to->kind == ATOM_VAR ? pl_instantiation(p) : pl_atom_domain(p, "signal", call->args[1]);
    reactions(p)->alert = number;
    return true;
}

/* Inside a signal handler the interrupt is the debugger request itself.
 * Queueing a second signal would re-enter the handler or miss the stop
 * until after the posted goal returned. Outside it, use the execution's
 * normal reaction and respect atomic sections without raising an OS signal. */
static bool interrupt(Pl *p, const PlCall *call) {
    if (p->run.nesting.handling) {
        Atom *ask = pl_term(p, "$interrupted", name_of(p, SIGINT));
        Atom *goal = pl_term(p, ":", pl_module_atom(p, p->system), ask);
        return pl_replace_call(p, call, goal);
    }
    p->run.injected |= p->heeded & bit(SIGINT);
    return true;
}

static bool sig_atomic(Pl *p, const PlCall *call) {
    const Goal *g = call->goal;
    if (pl_is_open(p, call->args[0]))
        return pl_instantiation(p);
    Goal *end = pl_goal(p, LEAVE_ATOMIC, g->next, g->handler, g->cut);
    Goal *once = pl_syntax_goal(p, pl_term(p, "once", call->args[0]), end, p->run.depth);
    p->run.asked = pl_goal(p, SUCCEED, once, g->handler, g->cut);
    ++p->run.nesting.atomic;
    return true;
}
/* Entering sig_atomic/1 through the implicit call of a catcher
 * already protects the recovery. The explicit call/1 in a recovery
 * is itself interruptible. The continuation following sig_atomic/1
 * is outside its extent. */
static bool entering_atomic(Pl *p, const Goal *g) {
    if (g && g->op == META)
        g = g->target;
    while (g && g->op == SUCCEED && g->inside)
        g = g->next;
    if (!g || (g->op != ENTER_ATOMS && g->op != BOTH))
        return false;
    const Code *code = g->compiled.code;
    Name module = NULL, name;
    if (code) {
        while (code->op == BOTH && code->left->op == SUCCEED)
            code = code->right;
        if (code->op != CALL || !pl_names_procedure(code) ||
            !has(pl_plain_goal(code), "sig_atomic", 1))
            return false;
        module = code->declaration->module;
        name = code->declaration->name;
    } else {
        /* The parts of a call that the program has put together can be variables. */
        Atom *call = pl_value(p, g->compiled.syntax);
        if (g->inside && pl_has(call, "call", 1))
            call = pl_value(p, call->expr.elems[1]);
        for (Atom *context; pl_has(call, ":", 2) &&
                            (context = pl_value(p, call->expr.elems[1]))->kind == ATOM_SYMBOL;) {
            module = pl_module_name(p, context);
            call = pl_value(p, call->expr.elems[2]);
        }
        while (pl_has(call, ",", 2) && pl_has(pl_value(p, call->expr.elems[1]), "true", 0))
            call = pl_value(p, call->expr.elems[2]);
        if (!pl_has(call, "sig_atomic", 1))
            return false;
        name = pl_symbol_spelling(p, atom_symbol_current_id(call->expr.elems[0]));
    }
    const Pred *actual = pl_lookup_procedure(p, module, name, 1);
    return !actual || (!actual->defined && !actual->local_name);
}

/* While goals wait for variables, the pattern of a catcher is unified by a goal of its own.
 * As otherwise, nothing comes between the ball and the recovery. */
static bool testing_catcher(const Goal *g) {
    const Goal *end = g->op == COMMIT ? g : g->next;
    return end && end->op == COMMIT && end->handler && end->handler->finalizer == CHECK_CATCHER;
}

/* A signal has come. What the program does about the one with the highest number
 * goes before the goal G. The others wait till that is done, or fails with a ball. */
Goal *pl_look_at_signals(Pl *p, Goal *g) {
    uint64_t waiting = pl_waiting_signals(p);
    if (testing_catcher(g) || pl_signals_wait(&p->run))
        return g;
    if (pl_alarm_due(p)) {
        p->run.step_handler = g->handler;
        Atom *ball = pl_expired_alarm(p);
        Goal *send = pl_goal(p, PROPAGATE, NULL, g->handler, 0);
        send->propagation.ball = ball;
        send->propagation.notice = NULL;
        send->propagation.explicit_ball = true;
        send->propagation.selected = send->propagation.condition_threw = false;
        return p->run.todo = send;
    }
    if (!waiting && entering_atomic(p, g))
        return g;
    if (!waiting)
        return p->posted && pl_pending_post(p) ? pl_deliver_post(p, g) : g;
    int number = SIGNALS;
    while (!(waiting & bit(number)))
        number--;
    p->run.step_handler = g->handler;
    const Reaction *to = &p->reactions->to[number];
    Atom *signal = name_of(p, number), *goal;
    if (to->how == RAISED) {
        PlMade made = {0};
        Atom *formal = pl_term(p, "signal", signal, pl_integer_atom(p, number));
        goal = pl_term(p, "throw",
                       pl_term(p, "error", formal, pl_new_variable(p, &p->run.scan->terms, &made)));
    } else {
        bool called = to->how == CALLED;
        goal = pl_term_of(p, called ? to->name : "$interrupted", &signal, 1);
        goal = pl_term(p, ":", pl_module_atom(p, called ? to->module : p->system), goal);
        goal = pl_term(p, "ignore", goal);
    }
    Goal *first = pl_syntax_goal(p, goal, pl_goal(p, LOOK_AGAIN, g, g->handler, g->cut), p->run.depth);
    ++p->run.nesting.handling;
    if (p->run.injected & bit(number))
        p->run.injected &= ~bit(number);
    else
        atomic_fetch_and(&pl_arrived, ~bit(number));
    p->run.postponed |= waiting & ~bit(number);
    return p->run.todo = first;
}

double pl_seconds(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec + (double)t.tv_nsec / 1e9;
}
static bool comes_first(Pl *p) {
    return p && pl_waiting_event(p) && !pl_signals_wait(&p->run);
}
/* Wait until one of the N descriptors has something, but no longer than SECONDS. The
 * result is how many have. It is -1 if a signal that P wants to look at comes first or
 * at the same time, or was there already. */
int pl_wait(Pl *p, struct pollfd *wanted, size_t n, double seconds) {
    double end = pl_seconds() + seconds;
    double alarm = p ? pl_wake_deadline(p) : 0;
    if (alarm && alarm < end && !pl_signals_wait(&p->run))
        end = alarm;
    bool heeds = p && p->heeded;
    for (;;) {
        double left = fmin(fmax(end - pl_seconds(), 0), 1e9);
        struct timespec time = {(time_t)left, (long)((left - floor(left)) * 1e9)};
        sigset_t all, usual;
        if (heeds) {
            /* None can come between the look and the wait. */
            sigfillset(&all);
            pthread_sigmask(SIG_BLOCK, &all, &usual);
        }
        int ready = comes_first(p) ? 0 : ppoll(wanted, (nfds_t)n, &time, heeds ? &usual : NULL);
        if (heeds)
            pthread_sigmask(SIG_SETMASK, &usual, NULL);
        if (comes_first(p))
            return -1;
        if (ready > 0 || pl_seconds() >= end)
            return ready > 0 ? ready : 0;
    }
}

const PlSignature pl_signal_operations[] = {
    {"prolog_interrupt", 0, PL_PAUSES, .holds = interrupt},
    {"on_signal", 3, PL_COMMAND, .holds = on_signal, .caller = true},
    {"current_signal", 3, PL_ANSWERS, .holds = current_signal, .caller = true},
    {"prolog_alert_signal", 2, PL_COMMAND, .holds = alert_signal},
    {"sig_atomic", 1, PL_PAUSES, .holds = sig_atomic, .named = 1},
    {0}};
