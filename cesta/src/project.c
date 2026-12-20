#define _XOPEN_SOURCE 700
#include "native.h"
#include "project.h"
#include "cesta.h"
#include "diagnose.h"
#include "digest.h"
#include "link.h"
#include "lock.h"
#include "checked.h"

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <glob.h>
#include <limits.h>
#include <spawn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

extern char **environ;

/* A project document:
     (cesta project/1
       (compiler gcc) (out "build/cesta")
       (profile NAME (flags "…" …) (link "…" …))
       (target NAME (profile NAME) (sources "glob" …) (include "dir" …)
                    (define "NAME=VALUE" …) (flags "…" …) (link "…" …)
                    (kind executable|archive) (output "path")))
   Paths are relative to the project directory. Each source compiles through
   `cesta cc`, so .cesta units report authored positions and plain C and
   assembly reach the compiler unchanged. */

typedef struct { char **items; size_t len, capacity; } Words;

typedef struct {
    const char *name;
    Words flags, link, inputs;
} Profile;

typedef struct {
    const char *path;
    Words flags, includes, defines;
} Source;

typedef struct {
    const char *name, *receipt;
    unsigned pin_mask;
    Words includes, headers, sources, interfaces, flags, link, abi_constants;
    const CeAtom *atom;
} Package;

typedef struct {
    const char *name, *profile, *output, *kind, *artifact_cache;
    Words sources, includes, defines, flags, link, depends, uses, inputs, command, outputs, compile_requires;
    Source *source_options; size_t nsource_options;
    const CeAtom *atom;
} Target;

typedef struct {
    CeArena *arena;
    const char *path;
    CeText text;
    const char *compiler, *out, *artifact_cache, *lock_file;
    Profile *profiles; size_t nprofiles;
    Package *packages; size_t npackages;
    Target *targets; size_t ntargets;
    Words *inputs, *compile_inputs;
    bool *edges, *selected;
    size_t *order;
    bool checked_hints, read_warnings;
} Project;

static void push(Words *w, char *word) {
    if (w->len+1 >= w->capacity) {
        w->capacity = w->capacity ? w->capacity*2 : 16;
        w->items = ce_resize(w->items,w->capacity,sizeof(*w->items));
    }
    w->items[w->len++] = word; w->items[w->len] = NULL;
}

static void words_free(Words *w) { free(w->items); *w = (Words){0}; }

static bool head(const CeAtom *a, const char *name) {
    return a->kind == CE_ATOM_LIST && a->len && a->items[0]->kind == CE_ATOM_SYMBOL && ce_is(a->items[0]->text,name);
}

static char *word(Project *p, const CeAtom *a) {
    char *s = ce_alloc(p->arena,a->text.len+1);
    memcpy(s,a->text.data,a->text.len); s[a->text.len] = 0; return s;
}

static bool fail(Project *p, const CeAtom *a, const char *message) {
    CeRouteStyle style = {.color=ce_route_color(STDERR_FILENO,0,NULL)};
    ce_report_error(stderr,p->path,p->text,a ? a->offset : 0,message,&style);
    return false;
}

/* (NAME "s" …): every operand a string. */
static bool strings(Project *p, const CeAtom *a, Words *out) {
    for (size_t i = 1; i < a->len; ++i) {
        if (a->items[i]->kind != CE_ATOM_TEXT) return fail(p,a->items[i],"expected a string");
        if (memchr(a->items[i]->text.data,0,a->items[i]->text.len))
            return fail(p,a->items[i],"project operands cannot contain NUL");
        push(out,word(p,a->items[i]));
    }
    return true;
}

static bool names(Project *p, const CeAtom *a, Words *out) {
    for (size_t i = 1; i < a->len; ++i) {
        if (a->items[i]->kind == CE_ATOM_LIST ||
            memchr(a->items[i]->text.data,0,a->items[i]->text.len))
            return fail(p,a->items[i],"expected a target name");
        push(out,word(p,a->items[i]));
    }
    return true;
}

/* (NAME symbol) or (NAME "string"): one operand. */
static bool single(Project *p, const CeAtom *a, const char **out) {
    if (a->len != 2 || a->items[1]->kind == CE_ATOM_LIST) return fail(p,a,"expected exactly one name or string");
    if (memchr(a->items[1]->text.data,0,a->items[1]->text.len))
        return fail(p,a->items[1],"project operands cannot contain NUL");
    *out = word(p,a->items[1]); return true;
}

static bool source_option(Project *p, Target *t, const CeAtom *a) {
    if (a->len < 2 || a->items[1]->kind != CE_ATOM_TEXT)
        return fail(p,a,"a source needs a literal path");
    if (memchr(a->items[1]->text.data,0,a->items[1]->text.len))
        return fail(p,a,"source paths cannot contain NUL");
    Source *s = &t->source_options[t->nsource_options++];
    s->path = word(p,a->items[1]);
    for (size_t i = 0; i+1 < t->nsource_options; ++i)
        if (!strcmp(s->path,t->source_options[i].path)) return fail(p,a,"duplicate source options");
    push(&t->sources,(char *)s->path);
    for (size_t i = 2; i < a->len; ++i) {
        const CeAtom *f = a->items[i];
        if (head(f,"flags")) { if (!strings(p,f,&s->flags)) return false; }
        else if (head(f,"include")) { if (!strings(p,f,&s->includes)) return false; }
        else if (head(f,"define")) { if (!strings(p,f,&s->defines)) return false; }
        else return fail(p,f,"a source has flags, include and define");
    }
    return true;
}

static bool read_project(Project *p) {
    CeAtom *doc; CeError error = {{0},0};
    if (!ce_atom_read(p->arena,p->text,&doc,&error)) return fail(p,NULL,error.message);
    if (!head(doc,"cesta") || doc->len < 2 || doc->items[1]->kind != CE_ATOM_SYMBOL || !ce_is(doc->items[1]->text,"project/1"))
        return fail(p,doc,"a project is (cesta project/1 …)");
    p->compiler = "cc"; p->out = "build/cesta";
    p->profiles = ce_alloc(p->arena,doc->len*sizeof(*p->profiles));
    p->packages = ce_alloc(p->arena,doc->len*sizeof(*p->packages));
    p->targets = ce_alloc(p->arena,doc->len*sizeof(*p->targets));
    for (size_t i = 2; i < doc->len; ++i) {
        const CeAtom *a = doc->items[i];
        if (head(a,"compiler")) { if (!single(p,a,&p->compiler)) return false; }
        else if (head(a,"out")) { if (!single(p,a,&p->out)) return false; }
        else if (head(a,"lock")) {
            if (!single(p,a,&p->lock_file)) return false;
            if (!p->lock_file[0]) return fail(p,a,"lock path cannot be empty");
        }
        else if (head(a,"artifact-cache")) {
            if (!single(p,a,&p->artifact_cache)) return false;
            if (!p->artifact_cache[0]) return fail(p,a,"artifact-cache cannot be empty");
        }
        else if (head(a,"package")) {
            if (a->len < 2 || a->items[1]->kind != CE_ATOM_SYMBOL) return fail(p,a,"a package needs a name");
            const char *name = word(p,a->items[1]);
            for (size_t k = 0; k < p->npackages; ++k)
                if (!strcmp(p->packages[k].name,name)) return fail(p,a,"duplicate package");
            Package *pkg = &p->packages[p->npackages++]; *pkg = (Package){.name=name,.atom=a};
            for (size_t k = 2; k < a->len; ++k) {
                const CeAtom *f = a->items[k];
                if (head(f,"pin")) {
                    if (f->len < 2) return fail(p,f,"pin expects one or more of source, interface, abi, receipt");
                    for (size_t m = 1; m < f->len; ++m) {
                        const CeAtom *item = f->items[m];
                        if (item->kind != CE_ATOM_SYMBOL) return fail(p,item,"pin expects symbol names");
                        if (ce_is(item->text,"source")) pkg->pin_mask |= CE_PIN_SOURCE;
                        else if (ce_is(item->text,"interface")) pkg->pin_mask |= CE_PIN_INTERFACE;
                        else if (ce_is(item->text,"abi")) pkg->pin_mask |= CE_PIN_ABI;
                        else if (ce_is(item->text,"receipt")) pkg->pin_mask |= CE_PIN_RECEIPT;
                        else return fail(p,item,"pin supports source, interface, abi and receipt");
                    }
                    continue;
                }
                bool ok = head(f,"include") ? strings(p,f,&pkg->includes) :
                          head(f,"headers") ? strings(p,f,&pkg->headers) :
                          head(f,"sources") ? strings(p,f,&pkg->sources) :
                          head(f,"interfaces") ? strings(p,f,&pkg->interfaces) :
                          head(f,"abi-constants") ? strings(p,f,&pkg->abi_constants) :
                          head(f,"flags") ? strings(p,f,&pkg->flags) :
                          head(f,"link") ? strings(p,f,&pkg->link) :
                          head(f,"receipt") ? single(p,f,&pkg->receipt) :
                          fail(p,f,"a package has include, headers, sources, interfaces, flags, link, receipt, pin and abi-constants");
                if (!ok) return false;
            }
            if (pkg->receipt && !pkg->receipt[0]) return fail(p,a,"package receipt path cannot be empty");
        }
        else if (head(a,"profile") || head(a,"target")) {
            bool profile = head(a,"profile");
            if (a->len < 2 || a->items[1]->kind != CE_ATOM_SYMBOL) return fail(p,a,"a profile or target needs a name");
            const char *name = word(p,a->items[1]);
            if (profile) {
                for (size_t k = 0; k < p->nprofiles; ++k)
                    if (!strcmp(p->profiles[k].name,name)) return fail(p,a,"duplicate profile");
                Profile *pr = &p->profiles[p->nprofiles++]; *pr = (Profile){.name=name};
                for (size_t k = 2; k < a->len; ++k) {
                    const CeAtom *f = a->items[k];
                    if (head(f,"flags")) { if (!strings(p,f,&pr->flags)) return false; }
                    else if (head(f,"link")) { if (!strings(p,f,&pr->link)) return false; }
                    else if (head(f,"link-inputs")) { if (!strings(p,f,&pr->inputs)) return false; }
                    else return fail(p,f,"a profile has flags, link and link-inputs");
                }
            } else {
                for (size_t k = 0; k < p->ntargets; ++k)
                    if (!strcmp(p->targets[k].name,name)) return fail(p,a,"duplicate target");
                Target *t = &p->targets[p->ntargets++]; *t = (Target){.name=name,.kind="executable",.atom=a};
                t->source_options = ce_alloc(p->arena,a->len*sizeof(*t->source_options));
                for (size_t k = 2; k < a->len; ++k) {
                    const CeAtom *f = a->items[k];
                    bool ok = head(f,"profile") ? single(p,f,&t->profile) :
                              head(f,"output") ? single(p,f,&t->output) :
                              head(f,"kind") ? single(p,f,&t->kind) :
                              head(f,"sources") ? strings(p,f,&t->sources) :
                              head(f,"source") ? source_option(p,t,f) :
                              head(f,"include") ? strings(p,f,&t->includes) :
                              head(f,"define") ? strings(p,f,&t->defines) :
                              head(f,"flags") ? strings(p,f,&t->flags) :
                              head(f,"link") ? strings(p,f,&t->link) :
                              head(f,"depends") ? names(p,f,&t->depends) :
                              head(f,"use") ? names(p,f,&t->uses) :
                              head(f,"link-inputs") ? strings(p,f,&t->inputs) :
                              head(f,"compile-inputs") ? strings(p,f,&t->compile_requires) :
                              head(f,"inputs") ? strings(p,f,&t->inputs) :
                              head(f,"outputs") ? strings(p,f,&t->outputs) :
                              head(f,"command") ? strings(p,f,&t->command) :
                              head(f,"artifact-cache") ? single(p,f,&t->artifact_cache) :
                              fail(p,f,"unknown target field");
                    if (!ok) return false;
                }
                if (t->artifact_cache && !t->artifact_cache[0])
                    return fail(p,a,"artifact-cache cannot be empty");
                if (!strcmp(t->kind,"generator")) {
                    if (t->output) push(&t->outputs,(char *)t->output);
                    if (!t->command.len || !t->outputs.len || t->sources.len || t->profile ||
                        t->flags.len || t->includes.len || t->defines.len || t->link.len ||
                        t->compile_requires.len || t->uses.len)
                        return fail(p,a,"a generator needs command and outputs, with inputs, depends and artifact-cache only");
                    t->output = t->outputs.items[0];
                } else {
                    if (strcmp(t->kind,"executable") && strcmp(t->kind,"archive"))
                        return fail(p,a,"a target's kind is executable, archive or generator");
                    if (!t->sources.len) return fail(p,a,"a target needs sources");
                    if (t->outputs.len || t->command.len) return fail(p,a,"command and outputs belong to generators");
                    if (t->artifact_cache) return fail(p,a,"artifact-cache belongs to generators");
                }
            }
        } else return fail(p,a,"a project has compiler, out, lock, artifact-cache, package, profile and target");
    }
    for (size_t i = 0; i < p->ntargets; ++i) {
        Target *t = &p->targets[i];
        if (t->profile) {
            bool found = false;
            for (size_t k = 0; k < p->nprofiles; ++k) found |= !strcmp(p->profiles[k].name,t->profile);
            if (!found) return fail(p,t->atom,"the target names an undeclared profile");
        }
        for (size_t u = 0; u < t->uses.len; ++u) {
            bool found = false;
            for (size_t k = 0; k < p->npackages; ++k) found |= !strcmp(p->packages[k].name,t->uses.items[u]);
            if (!found) return fail(p,t->atom,"the target uses an undeclared package");
        }
    }
    return true;
}

static const Package *package_of(const Project *p, const char *name) {
    for (size_t k = 0; name && k < p->npackages; ++k)
        if (!strcmp(p->packages[k].name,name)) return &p->packages[k];
    return NULL;
}

static CePackageSpec package_spec(const Package *pkg) {
    return (CePackageSpec){
        .name = pkg->name,
        .includes = pkg->includes.items, .nincludes = pkg->includes.len,
        .headers = pkg->headers.items, .nheaders = pkg->headers.len,
        .sources = pkg->sources.items, .nsources = pkg->sources.len,
        .interfaces = pkg->interfaces.items, .ninterfaces = pkg->interfaces.len,
        .abi_constants = pkg->abi_constants.items, .nabi_constants = pkg->abi_constants.len,
        .flags = pkg->flags.items, .nflags = pkg->flags.len,
        .link = pkg->link.items, .nlink = pkg->link.len,
        .receipt = pkg->receipt,
        .pin_mask = pkg->pin_mask
    };
}

static const Profile *profile_of(const Project *p, const Target *t) {
    for (size_t k = 0; t->profile && k < p->nprofiles; ++k)
        if (!strcmp(p->profiles[k].name,t->profile)) return &p->profiles[k];
    return NULL;
}

static char *join(CeArena *arena, const char *a, const char *b, const char *c) {
    size_t n = strlen(a)+strlen(b)+strlen(c)+1;
    char *s = ce_alloc(arena,n); snprintf(s,n,"%s%s%s",a,b,c); return s;
}

static bool make_directories(const char *path) {
    char *copy = strdup(path); bool ok = copy != NULL;
    for (char *s = copy ? copy+1 : NULL; ok && s && *s; ++s) if (*s == '/') {
        *s = 0;
        if (mkdir(copy,0777) && errno != EEXIST) ok = false;
        *s = '/';
    }
    if (ok && mkdir(copy,0777) && errno != EEXIST) ok = false;
    free(copy); return ok;
}

static char *parent(CeArena *arena, const char *path) {
    const char *slash = strrchr(path,'/');
    if (!slash) return ".";
    char *s = ce_alloc(arena,(size_t)(slash-path)+1);
    memcpy(s,path,(size_t)(slash-path)); s[slash-path] = 0; return s;
}

static uint64_t command_hash(char *const *argv) {
    uint64_t h = UINT64_C(14695981039346656037);
    for (; *argv; ++argv) {
        for (const unsigned char *c = (const unsigned char *)*argv; *c; ++c) h = (h ^ *c)*UINT64_C(1099511628211);
        h = (h ^ 0xff)*UINT64_C(1099511628211);
    }
    return h;
}

static bool mtime(const char *path, struct timespec *out) {
    struct stat st;
    if (stat(path,&st)) return false;
    *out = st.st_mtim; return true;
}

static bool newer(struct timespec a, struct timespec b) {
    return a.tv_sec > b.tv_sec || (a.tv_sec == b.tv_sec && a.tv_nsec > b.tv_nsec);
}

/* The recorded command for `output` equals `argv`. */
static bool same_command(CeArena *arena, const char *output, char *const *argv) {
    CeText text; CeError ignored = {{0},0};
    if (!ce_read_file(arena,join(arena,output,".cmd",""),&text,&ignored)) return false;
    char expected[32]; snprintf(expected,sizeof expected,"%016llx\n",(unsigned long long)command_hash(argv));
    return text.len == strlen(expected) && !memcmp(text.data,expected,text.len);
}

static void record_command(CeArena *arena, const char *output, char *const *argv) {
    FILE *f = fopen(join(arena,output,".cmd",""),"wb");
    if (!f) return;
    fprintf(f,"%016llx\n",(unsigned long long)command_hash(argv)); fclose(f);
}

/* Every prerequisite in the first rule of a make dependency file is no newer
   than `object`. A missing file or prerequisite means out of date. */
static bool read_dependencies(CeArena *arena, const char *depfile, Words *names) {
    CeText text; CeError ignored = {{0},0};
    if (!ce_read_file(arena,depfile,&text,&ignored)) return false;
    size_t i = 0;
    while (i < text.len && !(text.data[i] == ':' && (i+1 == text.len || text.data[i+1] == ' ' || text.data[i+1] == '\n'))) {
        if (text.data[i] == '\\') ++i;
        ++i;
    }
    if (i >= text.len) return false;
    ++i;
    char *name = ce_alloc(arena,text.len+1); size_t n = 0;
    for (; i <= text.len; ++i) {
        unsigned char c = i < text.len ? text.data[i] : '\n';
        if (c == '\\' && i+1 < text.len && text.data[i+1] == '\n') { ++i; c = ' '; }
        else if (c == '\\' && i+1 < text.len) { name[n++] = (char)text.data[++i]; continue; }
        else if (c == '$' && i+1 < text.len && text.data[i+1] == '$') { name[n++] = '$'; ++i; continue; }
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') {
            if (n) {
                name[n] = 0;
                char *copy = ce_alloc(arena,n+1); memcpy(copy,name,n+1); push(names,copy);
                n = 0;
            }
            if (c == '\n') break;
        } else name[n++] = (char)c;
    }
    return true;
}

static bool suffix_is(const char *path, const char *suffix);

/* A unit checked for ownership (its object has a contracts record) is also
   checked with the contracts kept beside each header it reads, NAME.ownership.
   The dependency file lists those the last check read. One beside a listed
   header that is not itself listed has appeared since, whatever its
   timestamp says, so the unit is checked again. */
static bool dependencies_current(CeArena *arena, const char *depfile, const char *source,
                                 struct timespec object, bool interfaces) {
    Words names = {0}; bool current = read_dependencies(arena,depfile,&names) && names.len != 0;
    for (size_t i = 0; current && i < names.len; ++i) {
        struct timespec t;
        current = mtime(names.items[i],&t) && !newer(t,object);
        if (!current || !interfaces || suffix_is(names.items[i],".ownership") || ce_same_file(names.items[i],source))
            continue;
        const char *companion = join(arena,names.items[i],".ownership","");
        if (!mtime(companion,&t)) continue;
        bool listed = false;
        for (size_t k = 0; !listed && k < names.len; ++k)
            listed = suffix_is(names.items[k],".ownership") && ce_same_file(names.items[k],companion);
        current = listed;
    }
    words_free(&names); return current;
}

typedef struct { pid_t pid; const char *output, *target; char **identity; } Job;

static pid_t start(char **argv) {
    pid_t pid;
    int status = posix_spawnp(&pid,argv[0],NULL,NULL,argv,environ);
    if (status) { fprintf(stderr,"cesta build: cannot start %s: %s\n",argv[0],strerror(status)); return -1; }
    return pid;
}

static int run_with_input(char **argv, const char *path) {
    int fd = open(path,O_RDONLY|O_CLOEXEC);
    if (fd < 0) return 1;
    posix_spawn_file_actions_t actions;
    int error = posix_spawn_file_actions_init(&actions);
    bool initialized = error == 0;
    if (!error) error = posix_spawn_file_actions_adddup2(&actions,fd,STDIN_FILENO);
    if (!error && fd != STDIN_FILENO) error = posix_spawn_file_actions_addclose(&actions,fd);
    pid_t pid = -1;
    if (!error) error = posix_spawnp(&pid,argv[0],&actions,NULL,argv,environ);
    if (initialized) posix_spawn_file_actions_destroy(&actions);
    close(fd);
    if (error) { fprintf(stderr,"cesta build: cannot start %s: %s\n",argv[0],strerror(error)); return 1; }
    int status = 0;
    pid_t waited;
    do waited = waitpid(pid,&status,0); while (waited < 0 && errno == EINTR);
    return waited == pid && WIFEXITED(status) && !WEXITSTATUS(status) ? 0 : 1;
}

static void echo(char *const *argv) {
    for (char *const *a = argv; *a; ++a) fprintf(stderr,"%s%s",a == argv ? "" : " ",*a);
    fputc('\n',stderr);
}

typedef struct {
    const char *self, *self_identity, *compiler, *compiler_identity;
    const char *artifact_cache, *env_artifact_cache;
    size_t jobs;
    bool verbose;
} Options;

static const char *tool_identity(CeArena *arena, const char *tool) {
    char resolved[PATH_MAX] = {0};
    if (strchr(tool,'/')) {
        if (!realpath(tool,resolved)) snprintf(resolved,sizeof resolved,"%s",tool);
    } else {
        const char *path = getenv("PATH"); char *copy = path ? strdup(path) : NULL, *state = NULL;
        for (char *directory = copy ? strtok_r(copy,":",&state) : NULL;
             directory; directory = strtok_r(NULL,":",&state)) {
            const char *candidate = join(arena,*directory ? directory : ".","/",tool);
            if (!access(candidate,X_OK)) {
                if (!realpath(candidate,resolved)) snprintf(resolved,sizeof resolved,"%s",candidate);
                break;
            }
        }
        free(copy);
        if (!resolved[0]) snprintf(resolved,sizeof resolved,"%s",tool);
    }
    struct stat st; bool known = !stat(resolved,&st);
    size_t capacity = strlen(resolved)+128; char *identity = ce_alloc(arena,capacity);
    if (known) snprintf(identity,capacity,"%s:%llu:%llu:%lld:%ld",resolved,
        (unsigned long long)st.st_dev,(unsigned long long)st.st_ino,
        (long long)st.st_mtim.tv_sec,st.st_mtim.tv_nsec);
    else snprintf(identity,capacity,"%s:unresolved",resolved);
    return identity;
}

/* The target's sources: its patterns expanded in order, without repeats. */
static bool target_sources(Project *p, const Target *t, Words *sources) {
    for (size_t i = 0; i < t->sources.len; ++i) {
        glob_t g; int status = glob(t->sources.items[i],0,NULL,&g);
        if (status == GLOB_NOMATCH) {
            fprintf(stderr,"%s: target %s: no source matches %s\n",p->path,t->name,t->sources.items[i]);
            words_free(sources); return false;
        }
        if (status) { fprintf(stderr,"cesta build: cannot expand %s\n",t->sources.items[i]); words_free(sources); return false; }
        for (size_t k = 0; k < g.gl_pathc; ++k) {
            bool seen = false;
            for (size_t m = 0; m < sources->len; ++m) seen |= !strcmp(sources->items[m],g.gl_pathv[k]);
            if (!seen) push(sources,strcpy(ce_alloc(p->arena,strlen(g.gl_pathv[k])+1),g.gl_pathv[k]));
        }
        globfree(&g);
    }
    return true;
}

/* Compile flags common to every source of the target. */
static void compile_flags(Project *p, const Target *t, Words *out) {
    const Profile *profile = profile_of(p,t);
    for (size_t k = 0; profile && k < profile->flags.len; ++k) push(out,profile->flags.items[k]);
    for (size_t u = 0; u < t->uses.len; ++u) {
        const Package *pkg = package_of(p,t->uses.items[u]);
        for (size_t k = 0; pkg && k < pkg->flags.len; ++k) push(out,pkg->flags.items[k]);
        for (size_t k = 0; pkg && k < pkg->includes.len; ++k) push(out,join(p->arena,"-I",pkg->includes.items[k],""));
    }
    for (size_t k = 0; k < t->flags.len; ++k) push(out,t->flags.items[k]);
    for (size_t k = 0; k < t->includes.len; ++k) push(out,join(p->arena,"-I",t->includes.items[k],""));
    for (size_t k = 0; k < t->defines.len; ++k) push(out,join(p->arena,"-D",t->defines.items[k],""));
    if (p->checked_hints) {
        push(out,"-UCESTA_CHECKED_OPTIMIZE");
        push(out,"-DCESTA_CHECKED_OPTIMIZE=1");
    }
}

static void source_flags(Project *p, const Target *t, const char *path, Words *out) {
    compile_flags(p,t,out);
    for (size_t i = 0; i < t->nsource_options; ++i) {
        const Source *s = &t->source_options[i];
        if (strcmp(path,s->path)) continue;
        for (size_t k = 0; k < s->flags.len; ++k) push(out,s->flags.items[k]);
        for (size_t k = 0; k < s->includes.len; ++k) push(out,join(p->arena,"-I",s->includes.items[k],""));
        for (size_t k = 0; k < s->defines.len; ++k) push(out,join(p->arena,"-D",s->defines.items[k],""));
    }
}

static bool is_file(const char *path);
static bool has_sidecar_ownership(CeArena *arena, const char *source);

/* Compilation identity is independent of the consuming target. The shared
   object keeps the source basename below a content-addressed directory so
   archive member names and final artifact bytes remain unchanged. An
   exported project compiles plain C without Cesta, on another machine: its
   object names follow the source, its flags and the compiler's name, not
   the tools installed here. */
static const char *shared_object_path(Project *p, const Target *t, const Options *o,
                                      const char *source, const Words *flags, bool exported) {
    Words identity = {0};
    bool sidecar = !exported && has_sidecar_ownership(p->arena,source);
    bool uses_cesta = p->read_warnings || suffix_is(source,".cesta") || suffix_is(source,".csexp") || sidecar;
    if (exported) push(&identity,(char *)o->compiler);
    else {
        if (uses_cesta) push(&identity,(char *)o->self_identity);
        push(&identity,(char *)o->compiler_identity);
        push(&identity,p->read_warnings ? "read-warnings" : "no-read-warnings");
        push(&identity,sidecar ? "sidecar-ownership" : "no-sidecar-ownership");
    }
    push(&identity,(char *)source);
    for (size_t i = 0; i < flags->len; ++i) push(&identity,flags->items[i]);
    const Words *inputs = &p->compile_inputs[t-p->targets];
    for (size_t i = 0; i < inputs->len; ++i) push(&identity,inputs->items[i]);
    uint64_t hash = command_hash(identity.items); words_free(&identity);
    char *key = ce_alloc(p->arena,17); snprintf(key,17,"%016llx",(unsigned long long)hash);
    return join(p->arena,p->out,"/.objects/",join(p->arena,key,"/",join(p->arena,source,".o","")));
}

static bool same_inode(const char *left, const char *right) {
    struct stat a, b;
    return !stat(left,&a) && !stat(right,&b) && a.st_dev == b.st_dev && a.st_ino == b.st_ino;
}

static bool link_one(CeArena *arena, const char *source, const char *target) {
    if (same_inode(source,target)) return true;
    if (!make_directories(parent(arena,target))) return false;
    if (unlink(target) && errno != ENOENT) return false;
    return !link(source,target);
}

static bool materialize_object(CeArena *arena, const char *shared, const char *target) {
    if (!link_one(arena,shared,target)) return false;
    const char *suffixes[] = {".d",".cmd"};
    for (size_t i = 0; i < sizeof suffixes/sizeof *suffixes; ++i)
        if (!link_one(arena,join(arena,shared,suffixes[i],""),join(arena,target,suffixes[i],""))) return false;
    /* Only a unit checked for ownership has a contracts record; an object
       that no longer has one must not keep an earlier one beside it. */
    const char *record = join(arena,shared,".contracts",""), *beside = join(arena,target,".contracts","");
    struct stat st;
    if (!stat(record,&st)) return link_one(arena,record,beside);
    return !unlink(beside) || errno == ENOENT;
}

static const char *target_output(Project *p, const Target *t) {
    const char *directory = join(p->arena,p->out,"/",t->name);
    return t->output ? t->output :
        join(p->arena,directory,"/",!strcmp(t->kind,"archive") ? join(p->arena,"lib",t->name,".a") : t->name);
}

static size_t output_count(const Target *t) { return t->outputs.len ? t->outputs.len : 1; }

static const char *output_at(Project *p, const Target *t, size_t i) {
    return t->outputs.len ? t->outputs.items[i] : target_output(p,t);
}

/* Lexical project paths also work before a generated prerequisite exists. */
static char *normal_path(CeArena *arena, const char *path) {
    size_t length = strlen(path), count = 0;
    char *copy = join(arena,path,"","");
    char **parts = ce_alloc(arena,(length+1)*sizeof(*parts));
    bool absolute = path[0] == '/';
    char *state = NULL;
    for (char *part = strtok_r(copy,"/",&state); part; part = strtok_r(NULL,"/",&state)) {
        if (!strcmp(part,".")) continue;
        if (!strcmp(part,"..")) {
            if (count && strcmp(parts[count-1],"..")) { --count; continue; }
            if (absolute) continue;
        }
        parts[count++] = part;
    }
    char *out = ce_alloc(arena,length+2); size_t used = 0;
    if (absolute) out[used++] = '/';
    for (size_t i = 0; i < count; ++i) {
        if (i) out[used++] = '/';
        size_t n = strlen(parts[i]); memcpy(out+used,parts[i],n); used += n;
    }
    if (!used) out[used++] = '.';
    out[used] = 0;
    return out;
}

static void unique_path(Project *p, Words *words, const char *path) {
    char *normalized = normal_path(p->arena,path);
    for (size_t i = 0; i < words->len; ++i)
        if (!strcmp(words->items[i],normalized)) return;
    push(words,normalized);
}

/* Compiler and linker command files share the cc response reader. Inputs
   hidden by an unrecognised linker option can still be declared explicitly. */
static bool command_inputs(Project *p, const Target *t, const Words *flags, Words *out, CeNativeArguments *expanded) {
    CeError error = {{0},0};
    if (!ce_native_arguments(p->arena,flags->len,flags->items,expanded,&error)) return fail(p,t->atom,error.message);
    for (size_t i = 0; i < expanded->nfiles; ++i) unique_path(p,out,(const char *)expanded->files[i].data);
    return true;
}

static bool link_inputs(Project *p, const Target *t, const Words *flags, Words *out) {
    CeNativeArguments driver = {0}, linker = {0};
    if (!command_inputs(p,t,flags,out,&driver)) return false;
    Words tokens = {0};
    for (size_t i = 0; i < driver.nwords; ++i) {
        const char *arg = driver.words[i];
        if (!strcmp(arg,"-Xlinker")) {
            if (++i == driver.nwords) { words_free(&tokens); return fail(p,t->atom,"-Xlinker needs an operand"); }
            push(&tokens,driver.words[i]);
        } else if (!strncmp(arg,"-Wl,",4)) {
            char *copy = join(p->arena,arg+4,"",""); char *state = NULL;
            for (char *part = strtok_r(copy,",",&state); part; part = strtok_r(NULL,",",&state))
                push(&tokens,part);
        } else push(&tokens,driver.words[i]);
    }
    if (!command_inputs(p,t,&tokens,out,&linker)) { words_free(&tokens); return false; }
    words_free(&tokens);
    tokens.items = linker.words; tokens.len = linker.nwords;
    const char *file_options[] = {"-T","--script","--version-script","--dynamic-list",
                                  "--retain-symbols-file","--just-symbols","-R","-plugin","--plugin"};
    const char *value_options[] = {"-L","-l","-e","--entry","-u","--undefined",
        "-z","-m","--emulation","--defsym","-framework","-rpath","--rpath",
        "-rpath-link","--rpath-link","-soname","--soname","-h","-Map","--Map",
        "-o","--output","-O","--hash-style","--dynamic-linker","-I","-b",
        "--format","--oformat","--section-start","--pack-dyn-relocs",
        "-plugin-opt","--plugin-opt","--dependency-file","--wrap"};
    for (size_t i = 0; i < tokens.len; ++i) {
        const char *arg = tokens.items[i]; bool consumed = false;
        for (size_t k = 0; k < sizeof(file_options)/sizeof(*file_options); ++k) {
            size_t n = strlen(file_options[k]);
            if (!strcmp(arg,file_options[k])) {
                if (i+1 == tokens.len) return fail(p,t->atom,"a linker file option needs an operand");
                unique_path(p,out,tokens.items[++i]); consumed = true; break;
            }
            if (!strncmp(arg,file_options[k],n) && arg[n] == '=') {
                unique_path(p,out,arg+n+1); consumed = true; break;
            }
        }
        if (consumed) continue;
        if (!strncmp(arg,"-T",2) && arg[2]) { unique_path(p,out,arg+2); continue; }
        for (size_t k = 0; k < sizeof(value_options)/sizeof(*value_options); ++k)
            if (!strcmp(arg,value_options[k])) {
                if (i+1 < tokens.len) ++i;
                consumed = true; break;
            }
        if (consumed) continue;
        if (arg[0] == '@') unique_path(p,out,arg+1);
        else if (arg[0] != '-') unique_path(p,out,arg);
    }
    return true;
}

static void compile_flags(Project *p, const Target *t, Words *args);

/* One graph supplies prerequisite closure, deterministic build order, link
   currentness, and the rules emitted for an exported C project. */
static bool project_graph(Project *p) {
    size_t n = p->ntargets;
    if (n && n > SIZE_MAX/n) return fail(p,NULL,"too many target dependencies");
    p->inputs = ce_alloc(p->arena,n*sizeof(*p->inputs));
    p->compile_inputs = ce_alloc(p->arena,n*sizeof(*p->compile_inputs));
    p->edges = ce_alloc(p->arena,n*n*sizeof(*p->edges));
    p->selected = ce_alloc(p->arena,n*sizeof(*p->selected));
    p->order = ce_alloc(p->arena,n*sizeof(*p->order));
    for (size_t i = 0; i < n; ++i) {
        Target *t = &p->targets[i]; const Profile *profile = profile_of(p,t);
        Words flags = {0}; CeNativeArguments expanded = {0};
        compile_flags(p,t,&flags);
        bool flags_ok = command_inputs(p,t,&flags,&p->compile_inputs[i],&expanded);
        words_free(&flags);
        if (!flags_ok) return false;
        for (size_t k = 0; k < t->compile_requires.len; ++k)
            unique_path(p,&p->compile_inputs[i],t->compile_requires.items[k]);
        for (size_t s = 0; s < t->nsource_options; ++s) {
            source_flags(p,t,t->source_options[s].path,&flags);
            flags_ok = command_inputs(p,t,&flags,&p->compile_inputs[i],&expanded);
            words_free(&flags);
            if (!flags_ok) return false;
        }
        for (size_t oi = 0; oi < output_count(t); ++oi) {
        const char *output = normal_path(p->arena,output_at(p,t,oi));
        for (size_t j = 0; j <= i; ++j)
            for (size_t oj = 0; oj < output_count(&p->targets[j]); ++oj) {
                if (j == i && oj >= oi) break;
                if (!strcmp(output,normal_path(p->arena,output_at(p,&p->targets[j],oj))))
                    return fail(p,t->atom,"targets must have distinct output paths");
            }
        /* Each target's directory holds its objects, dependency and command
           records; an output there would replace or be replaced by them. */
        for (size_t j = 0; j < n; ++j) {
            const char *directory = normal_path(p->arena,join(p->arena,p->out,"/",p->targets[j].name));
            const char *objects = normal_path(p->arena,join(p->arena,directory,"/","obj"));
            size_t length = strlen(objects);
            if (!strcmp(output,directory) ||
                (!strncmp(output,objects,length) && (!output[length] || output[length] == '/')))
                return fail(p,t->atom,"a target's output cannot be a target's build directory or lie within its object directory");
        }
        const char *shared = normal_path(p->arena,join(p->arena,p->out,"/.objects",""));
        size_t shared_length = strlen(shared);
        if (!strcmp(output,shared) ||
            (!strncmp(output,shared,shared_length) && output[shared_length] == '/'))
            return fail(p,t->atom,"a target's output cannot replace the shared object directory");
        }
        for (size_t j = 0; j < t->depends.len; ++j) {
            size_t k;
            for (k = 0; k < n; ++k) if (!strcmp(t->depends.items[j],p->targets[k].name)) break;
            if (k == n) return fail(p,t->atom,"target depends on an undeclared target");
            p->edges[i*n+k] = true;
            unique_path(p,&p->inputs[i],target_output(p,&p->targets[k]));
        }
        if (profile) {
            if (strcmp(t->kind,"archive") && !link_inputs(p,t,&profile->link,&p->inputs[i])) return false;
            for (size_t k = 0; k < profile->inputs.len; ++k) unique_path(p,&p->inputs[i],profile->inputs.items[k]);
        }
        if (strcmp(t->kind,"archive") && !link_inputs(p,t,&t->link,&p->inputs[i])) return false;
        if (strcmp(t->kind,"archive")) {
            for (size_t u = 0; u < t->uses.len; ++u) {
                const Package *pkg = package_of(p,t->uses.items[u]);
                if (pkg && !link_inputs(p,t,&pkg->link,&p->inputs[i])) return false;
            }
        }
        for (size_t k = 0; k < t->inputs.len; ++k) unique_path(p,&p->inputs[i],t->inputs.items[k]);
        const Words *dependencies[] = {&p->inputs[i], &p->compile_inputs[i]};
        for (size_t group = 0; group < sizeof dependencies/sizeof *dependencies; ++group)
        for (size_t k = 0; k < dependencies[group]->len; ++k)
            for (size_t j = 0; j < n; ++j)
                for (size_t oj = 0; oj < output_count(&p->targets[j]); ++oj)
                    if (!strcmp(dependencies[group]->items[k],normal_path(p->arena,output_at(p,&p->targets[j],oj))))
                        p->edges[i*n+j] = true;
        /* Literal generated sources imply their producer. Generated headers
           and globs name the generator explicitly with depends. */
        for (size_t k = 0; k < t->sources.len; ++k)
            for (size_t j = 0; j < n; ++j)
                for (size_t oj = 0; oj < output_count(&p->targets[j]); ++oj)
                    if (!strcmp(normal_path(p->arena,t->sources.items[k]),
                                normal_path(p->arena,output_at(p,&p->targets[j],oj))))
                        p->edges[i*n+j] = true;
    }
    bool *done = ce_alloc(p->arena,n*sizeof(*done));
    for (size_t position = 0; position < n; ++position) {
        size_t ready = n;
        for (size_t i = 0; i < n && ready == n; ++i) if (!done[i]) {
            bool blocked = false;
            for (size_t j = 0; j < n; ++j) blocked |= p->edges[i*n+j] && !done[j];
            if (!blocked) ready = i;
        }
        if (ready == n) return fail(p,NULL,"target dependency cycle");
        done[ready] = true; p->order[position] = ready;
    }
    return true;
}

static bool select_targets(Project *p, char **wanted, size_t count) {
    for (size_t i = 0; i < p->ntargets; ++i) p->selected[i] = !count;
    for (size_t k = 0; k < count; ++k) {
        size_t i;
        for (i = 0; i < p->ntargets; ++i) if (!strcmp(p->targets[i].name,wanted[k])) break;
        if (i == p->ntargets) {
            fprintf(stderr,"cesta build: %s declares no target %s\n",p->path,wanted[k]); return false;
        }
        p->selected[i] = true;
    }
    for (size_t k = p->ntargets; k > 0; --k) {
        size_t i = p->order[k-1];
        if (p->selected[i]) for (size_t j = 0; j < p->ntargets; ++j)
            if (p->edges[i*p->ntargets+j]) p->selected[j] = true;
    }
    return true;
}

static int compare_strings(const void *a, const void *b) {
    const char *left = *(const char *const *)a;
    const char *right = *(const char *const *)b;
    return strcmp(left,right);
}

static bool is_lower_hex(const unsigned char *data, size_t len) {
    for (size_t i = 0; i < len; ++i) {
        unsigned char c = data[i];
        if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))) return false;
    }
    return true;
}

static bool safe_cache_relpath(const char *normalized) {
    return normalized[0] && normalized[0] != '/' &&
           strcmp(normalized,".") && strcmp(normalized,"..") && strncmp(normalized,"../",3) &&
           !strchr(normalized,'\n') && !strchr(normalized,'\r');
}

static bool write_all(int fd, const void *buf, size_t len) {
    const unsigned char *p = buf;
    while (len) {
        ssize_t n = write(fd,p,len);
        if (n < 0) { if (errno == EINTR) continue; return false; }
        p += (size_t)n; len -= (size_t)n;
    }
    return true;
}

static bool hash_file(const char *path, char hex[65], bool no_symlink) {
    int flags = O_RDONLY | O_CLOEXEC | (no_symlink ? O_NOFOLLOW : 0);
    int fd = open(path,flags);
    if (fd < 0) return false;
    struct stat st;
    if (fstat(fd,&st) || !S_ISREG(st.st_mode)) { close(fd); return false; }
    CeDigest d; ce_digest_init(&d);
    unsigned char buffer[65536];
    for (;;) {
        ssize_t n = read(fd,buffer,sizeof buffer);
        if (n < 0) { if (errno == EINTR) continue; close(fd); return false; }
        if (!n) break;
        if (!ce_digest_update(&d,buffer,(size_t)n)) { close(fd); return false; }
    }
    close(fd);
    ce_digest_finish(&d,hex);
    return true;
}

static bool copy_file_atomic(CeArena *arena, const char *from, const char *to, bool no_symlink,
                             mode_t mode_mask, char sha_out[65]) {
    const char *dir = parent(arena,to);
    if (!make_directories(dir)) return false;
    int flags = O_RDONLY | O_CLOEXEC | (no_symlink ? O_NOFOLLOW : 0);
    int in_fd = open(from,flags);
    if (in_fd < 0) return false;
    struct stat st;
    if (fstat(in_fd,&st) || !S_ISREG(st.st_mode)) { close(in_fd); return false; }
    char *tmpl = join(arena,dir,"/.cesta-artifact-XXXXXX","");
    int out_fd = mkstemp(tmpl);
    if (out_fd < 0) { close(in_fd); return false; }
    CeDigest d; if (sha_out) ce_digest_init(&d);
    unsigned char buffer[65536];
    bool ok = true;
    for (;;) {
        ssize_t n = read(in_fd,buffer,sizeof buffer);
        if (n < 0) { if (errno == EINTR) continue; ok = false; break; }
        if (!n) break;
        if (sha_out && !ce_digest_update(&d,buffer,(size_t)n)) { ok = false; break; }
        if (!write_all(out_fd,buffer,(size_t)n)) { ok = false; break; }
    }
    if (ok && fchmod(out_fd,st.st_mode & mode_mask)) ok = false;
    close(in_fd);
    if (close(out_fd)) ok = false;
    if (!ok || rename(tmpl,to)) { unlink(tmpl); return false; }
    if (sha_out) ce_digest_finish(&d,sha_out);
    return true;
}

static bool remove_tree(const char *path) {
    struct stat st;
    if (lstat(path,&st)) return errno == ENOENT;
    if (!S_ISDIR(st.st_mode)) return !unlink(path) || errno == ENOENT;
    (void)chmod(path,0700);
    DIR *dir = opendir(path);
    if (!dir) return false;
    bool ok = true;
    for (struct dirent *entry = readdir(dir); ok && entry; entry = readdir(dir)) {
        if (!strcmp(entry->d_name,".") || !strcmp(entry->d_name,"..")) continue;
        size_t len = strlen(path)+1+strlen(entry->d_name)+1;
        char *child = malloc(len);
        if (!child) { ok = false; break; }
        snprintf(child,len,"%s/%s",path,entry->d_name);
        ok = remove_tree(child);
        free(child);
    }
    closedir(dir);
    return ok && (!rmdir(path) || errno == ENOENT);
}

static bool resolve_executable_path(CeArena *arena, const char *tool, char resolved[PATH_MAX],
                                    bool *from_relative_path) {
    resolved[0] = 0;
    if (from_relative_path) *from_relative_path = false;
    if (strchr(tool,'/')) {
        struct stat st;
        if (!stat(tool,&st) && S_ISREG(st.st_mode)) {
            if (!realpath(tool,resolved)) snprintf(resolved,PATH_MAX,"%s",tool);
            return true;
        }
        return false;
    }
    const char *path = getenv("PATH");
    if (!path) return false;
    const char *cursor = path;
    for (;;) {
        const char *colon = strchr(cursor,':');
        size_t len = colon ? (size_t)(colon-cursor) : strlen(cursor);
        bool relative = (len == 0 || cursor[0] != '/');
        char *dir = ce_alloc(arena,len ? len+1 : 2);
        if (len) { memcpy(dir,cursor,len); dir[len] = 0; }
        else { dir[0] = '.'; dir[1] = 0; }
        const char *candidate = join(arena,dir,"/",tool);
        struct stat st;
        if (!access(candidate,X_OK) && !stat(candidate,&st) && S_ISREG(st.st_mode)) {
            if (!realpath(candidate,resolved)) snprintf(resolved,PATH_MAX,"%s",candidate);
            if (from_relative_path) *from_relative_path = relative;
            return true;
        }
        if (!colon) break;
        cursor = colon+1;
    }
    return false;
}

static bool resolve_executable(CeArena *arena, const char *tool, char resolved[PATH_MAX]) {
    return resolve_executable_path(arena,tool,resolved,NULL);
}

static bool digest_field(CeDigest *d, const char *tag, const char *s) {
    char header[64];
    size_t len = strlen(s);
    int n = snprintf(header,sizeof header,"%s:%zu:",tag,len);
    return n > 0 && (size_t)n < sizeof header &&
           ce_digest_update(d,header,(size_t)n) &&
           ce_digest_update(d,s,len) &&
           ce_digest_update(d,"\n",1);
}

typedef struct {
    const char *path;
    char sha[65];
} ExternalCheck;

static bool record_external(CeArena *arena, ExternalCheck **list, size_t *len, size_t *cap,
                            const char *path, const char sha[65]) {
    if (!list || !len || !cap) return true;
    for (size_t i = 0; i < *len; ++i)
        if (!strcmp((*list)[i].path,path)) return !memcmp((*list)[i].sha,sha,64);
    if (*len >= *cap) {
        *cap = *cap ? (*cap)*2 : 8;
        *list = ce_resize(*list,*cap,sizeof(**list));
    }
    char *copy = join(arena,path,"","");
    (*list)[*len].path = copy;
    memcpy((*list)[*len].sha,sha,65);
    ++(*len);
    return true;
}

static bool external_checks_unchanged(const ExternalCheck *list, size_t len) {
    for (size_t i = 0; i < len; ++i) {
        char actual[65];
        if (!hash_file(list[i].path,actual,false) || memcmp(actual,list[i].sha,64)) return false;
    }
    return true;
}

/* Compute the canonical content key (cesta-artifact/2) for a cached generator
   under the declared-input workspace snapshot contract. When `snapshot` is
   non-NULL, every project-relative declared input (and project-relative argv[0])
   is copied read-only into `snapshot` while hashing the exact copied bytes.
   Declared inputs outside the project tree and executables resolved through
   relative PATH entries are refused fail-closed; external system executables
   from absolute PATH/paths are pinned via execv and checked before/after.
   Note: chdir into the snapshot isolates relative workspace inputs, not
   ambient environment variables or external filesystem paths. */
static bool generator_key_and_snapshot(Project *p, const Target *t, const Words *inputs,
                                       const Words *outputs, const char *snapshot,
                                       char key[65], const char **exec_path_out,
                                       ExternalCheck **ext_out, size_t *next_out,
                                       bool report_errors) {
    CeDigest d; ce_digest_init(&d);
    if (!ce_digest_update(&d,"cesta-artifact/2\n",17)) return false;
    ExternalCheck *ext = NULL; size_t next = 0, cap = 0;
    const char *cmd0 = t->command.items[0];
    const char *snap_cmd0 = NULL;
    const char *pinned_exec = NULL;
    char exe_sha[65] = {0};
    if (strchr(cmd0,'/')) {
        const char *norm0 = normal_path(p->arena,cmd0);
        if (safe_cache_relpath(norm0)) {
            bool ok = snapshot
                ? copy_file_atomic(p->arena,norm0,join(p->arena,snapshot,"/",norm0),false,0555,exe_sha)
                : hash_file(norm0,exe_sha,false);
            if (!ok) {
                if (report_errors) fprintf(stderr,"cesta build: %s: cannot read generator executable %s\n",t->name,cmd0);
                free(ext); return false;
            }
            snap_cmd0 = norm0;
            pinned_exec = norm0;
            if (!digest_field(&d,"exe-sha256",exe_sha)) { free(ext); return false; }
        } else if (norm0[0] == '/') {
            char exe_path[PATH_MAX];
            if (!resolve_executable_path(p->arena,norm0,exe_path,NULL) ||
                !hash_file(exe_path,exe_sha,false) ||
                !record_external(p->arena,&ext,&next,&cap,exe_path,exe_sha) ||
                !digest_field(&d,"exe-sha256",exe_sha)) {
                if (report_errors) fprintf(stderr,"cesta build: %s: cannot hash generator executable %s\n",t->name,cmd0);
                free(ext); return false;
            }
            pinned_exec = join(p->arena,exe_path,"","");
        } else {
            if (report_errors)
                fprintf(stderr,"cesta build: %s: cached generator executable cannot escape project tree: %s\n",t->name,cmd0);
            free(ext); return false;
        }
    } else {
        char exe_path[PATH_MAX];
        bool rel_path = false;
        if (!resolve_executable_path(p->arena,cmd0,exe_path,&rel_path)) {
            if (report_errors) fprintf(stderr,"cesta build: %s: cannot resolve generator executable %s\n",t->name,cmd0);
            free(ext); return false;
        }
        if (rel_path) {
            if (report_errors)
                fprintf(stderr,"cesta build: %s: cached generator executable '%s' resolved via relative PATH entry; "
                               "use a project-relative command path or absolute PATH entries\n",t->name,cmd0);
            free(ext); return false;
        }
        if (!hash_file(exe_path,exe_sha,false) ||
            !record_external(p->arena,&ext,&next,&cap,exe_path,exe_sha) ||
            !digest_field(&d,"exe-sha256",exe_sha)) {
            if (report_errors) fprintf(stderr,"cesta build: %s: cannot hash generator executable %s\n",t->name,cmd0);
            free(ext); return false;
        }
        pinned_exec = join(p->arena,exe_path,"","");
    }
    for (size_t i = 0; i < t->command.len; ++i)
        if (!digest_field(&d,"arg",t->command.items[i])) { free(ext); return false; }
    for (size_t i = 0; i < inputs->len; ++i) {
        const char *in_path = inputs->items[i];
        char in_sha[65];
        if (!safe_cache_relpath(in_path)) {
            if (report_errors)
                fprintf(stderr,"cesta build: %s: cached generator inputs must stay within the project tree: %s\n",
                        t->name,in_path);
            free(ext); return false;
        }
        if (snap_cmd0 && !strcmp(in_path,snap_cmd0)) {
            memcpy(in_sha,exe_sha,65);
        } else {
            bool ok = snapshot
                ? copy_file_atomic(p->arena,in_path,join(p->arena,snapshot,"/",in_path),false,0555,in_sha)
                : hash_file(in_path,in_sha,false);
            if (!ok) {
                if (report_errors) fprintf(stderr,"cesta build: %s: cannot read generator input %s\n",t->name,in_path);
                free(ext); return false;
            }
        }
        if (!digest_field(&d,"input-path",in_path) || !digest_field(&d,"input-sha256",in_sha)) {
            free(ext); return false;
        }
    }
    for (size_t i = 0; i < outputs->len; ++i) {
        const char *out_path = outputs->items[i];
        if (snap_cmd0 && !strcmp(out_path,snap_cmd0)) {
            if (report_errors)
                fprintf(stderr,"cesta build: %s: generator output cannot overwrite executable: %s\n",t->name,out_path);
            free(ext); return false;
        }
        for (size_t k = 0; k < inputs->len; ++k)
            if (!strcmp(out_path,inputs->items[k])) {
                if (report_errors)
                    fprintf(stderr,"cesta build: %s: generator output cannot overwrite declared input: %s\n",t->name,out_path);
                free(ext); return false;
            }
        if (!digest_field(&d,"output-path",out_path)) { free(ext); return false; }
    }
    ce_digest_finish(&d,key);
    if (exec_path_out) *exec_path_out = pinned_exec;
    if (ext_out && next_out) { *ext_out = ext; *next_out = next; }
    else free(ext);
    return true;
}

static int artifact_cache_lock(CeArena *arena, const char *cache_dir, const char *key) {
    if (!make_directories(cache_dir)) return -1;
    const char *lock_path = join(arena,cache_dir,"/",join(arena,key,".lock",""));
    int fd = open(lock_path,O_RDWR|O_CREAT|O_CLOEXEC,0666);
    if (fd < 0) return -1;
    struct flock fl = {.l_type=F_WRLCK,.l_whence=SEEK_SET,.l_start=0,.l_len=0};
    while (fcntl(fd,F_SETLKW,&fl) < 0) {
        if (errno != EINTR) { close(fd); return -1; }
    }
    return fd;
}

static bool verify_identity_at(CeArena *arena, const char *identity_path, const char *files_root,
                               const char *key, const Words *outputs) {
    struct stat st;
    if (lstat(identity_path,&st) || !S_ISREG(st.st_mode)) return false;
    CeText id = {0}; CeError ignored = {{0},0};
    if (!ce_read_file(arena,identity_path,&id,&ignored)) return false;
    if (id.len < 65 || memcmp(id.data,key,64) || id.data[64] != '\n') return false;
    size_t pos = 65;
    for (size_t i = 0; i < outputs->len; ++i) {
        const char *rel = outputs->items[i];
        size_t rlen = strlen(rel);
        if (pos + 65 + rlen + 1 > id.len) return false;
        if (!is_lower_hex(id.data+pos,64) || id.data[pos+64] != ' ') return false;
        if (memcmp(id.data+pos+65,rel,rlen) || id.data[pos+65+rlen] != '\n') return false;
        char actual[65];
        const char *target = files_root ? join(arena,files_root,"/",rel) : rel;
        if (!hash_file(target,actual,true) || memcmp(actual,id.data+pos,64)) return false;
        pos += 65 + rlen + 1;
    }
    return pos == id.len;
}

static bool artifact_cache_verify(CeArena *arena, const char *cache_dir, const char *key,
                                  const Words *outputs) {
    const char *identity_path = join(arena,cache_dir,"/",join(arena,key,".identity",""));
    const char *files_root = join(arena,cache_dir,"/",join(arena,key,"/files",""));
    return verify_identity_at(arena,identity_path,files_root,key,outputs);
}

static bool artifact_cache_materialize(CeArena *arena, const char *cache_dir, const char *key,
                                       const Words *outputs) {
    const char *entry_dir = join(arena,cache_dir,"/",key);
    for (size_t i = 0; i < outputs->len; ++i) {
        const char *rel = outputs->items[i];
        const char *cached = join(arena,entry_dir,"/files/",rel);
        if (!copy_file_atomic(arena,cached,rel,true,0777,NULL)) return false;
    }
    return true;
}

static bool artifact_cache_store_from(CeArena *arena, const char *cache_dir, const char *key,
                                      const char *source_root, const Words *outputs) {
    char *stage = join(arena,cache_dir,"/.stage-XXXXXX","");
    if (!mkdtemp(stage)) return false;
    (void)chmod(stage,0755);
    char *id_tmp = join(arena,cache_dir,"/.id-XXXXXX","");
    int id_fd = mkstemp(id_tmp);
    if (id_fd < 0) { remove_tree(stage); return false; }
    bool ok = write_all(id_fd,key,64) && write_all(id_fd,"\n",1);
    for (size_t i = 0; ok && i < outputs->len; ++i) {
        const char *rel = outputs->items[i];
        char sha[65];
        const char *src = join(arena,source_root,"/",rel);
        const char *dest = join(arena,stage,"/files/",rel);
        ok = copy_file_atomic(arena,src,dest,true,0777,sha) &&
             write_all(id_fd,sha,64) && write_all(id_fd," ",1) &&
             write_all(id_fd,rel,strlen(rel)) && write_all(id_fd,"\n",1);
    }
    if (ok && fchmod(id_fd,0644)) ok = false;
    if (close(id_fd)) ok = false;
    if (!ok) { unlink(id_tmp); remove_tree(stage); return false; }
    const char *entry_dir = join(arena,cache_dir,"/",key);
    const char *identity_path = join(arena,cache_dir,"/",join(arena,key,".identity",""));
    if (unlink(identity_path) && errno != ENOENT) { unlink(id_tmp); remove_tree(stage); return false; }
    if (!remove_tree(entry_dir)) { unlink(id_tmp); remove_tree(stage); return false; }
    if (rename(stage,entry_dir)) { unlink(id_tmp); remove_tree(stage); return false; }
    if (rename(id_tmp,identity_path)) { unlink(id_tmp); remove_tree(entry_dir); return false; }
    return true;
}

static int run_generator_in_snapshot(CeArena *arena, const Target *t, const Options *o,
                                     const char *snapshot, const char *exec_path,
                                     const Words *outputs) {
    for (size_t i = 0; i < outputs->len; ++i) {
        const char *dir = parent(arena,join(arena,snapshot,"/",outputs->items[i]));
        if (!make_directories(dir)) {
            fprintf(stderr,"cesta build: %s: cannot prepare snapshot output directory\n",t->name);
            return 1;
        }
    }
    if (o->verbose) echo(t->command.items);
    fflush(NULL);
    pid_t pid = fork();
    if (pid < 0) {
        fprintf(stderr,"cesta build: cannot start %s: %s\n",exec_path,strerror(errno));
        return 1;
    }
    if (pid == 0) {
        if (chdir(snapshot)) _exit(126);
        char cwd[PATH_MAX];
        if (getcwd(cwd,sizeof cwd)) setenv("PWD",cwd,1);
        execv(exec_path,t->command.items);
        _exit(127);
    }
    int status = 0; pid_t waited = -1;
    do waited = waitpid(pid,&status,0); while (waited < 0 && errno == EINTR);
    if (waited != pid || !WIFEXITED(status) || WEXITSTATUS(status)) {
        fprintf(stderr,"cesta build: %s: generator failed\n",t->name); return 1;
    }
    for (size_t i = 0; i < outputs->len; ++i) {
        struct stat st;
        const char *produced = join(arena,snapshot,"/",outputs->items[i]);
        if (lstat(produced,&st) || !S_ISREG(st.st_mode)) {
            fprintf(stderr,"cesta build: %s: generator did not produce regular file %s\n",t->name,outputs->items[i]);
            return 1;
        }
    }
    return 0;
}

static int run_generator_command(const Target *t, const Options *o, const char *stamp) {
    /* Invalidate the success record before a command can partly write outputs. */
    FILE *record = fopen(stamp,"wb");
    if (!record || fclose(record)) { if (record) fprintf(stderr,"cesta build: cannot invalidate %s\n",stamp); return 1; }
    if (o->verbose) echo(t->command.items);
    pid_t pid = start(t->command.items); int status = 0; pid_t waited = -1;
    if (pid >= 0) do waited = waitpid(pid,&status,0); while (waited < 0 && errno == EINTR);
    if (waited != pid || pid < 0 || !WIFEXITED(status) || WEXITSTATUS(status)) {
        fprintf(stderr,"cesta build: %s: generator failed\n",t->name); return 1;
    }
    for (size_t i = 0; i < t->outputs.len; ++i) {
        struct stat st;
        if (stat(t->outputs.items[i],&st) || !S_ISREG(st.st_mode)) {
            fprintf(stderr,"cesta build: %s: generator did not produce %s\n",t->name,t->outputs.items[i]); return 1;
        }
    }
    return 0;
}

static int build_generator(Project *p, const Target *t, const Options *o) {
    const char *stamp = join(p->arena,t->output,".cmd","");
    const char *stamp_artifact = join(p->arena,t->output,".artifact","");
    const char *cache_dir = o->artifact_cache ? o->artifact_cache :
                            t->artifact_cache ? t->artifact_cache :
                            p->artifact_cache ? p->artifact_cache : o->env_artifact_cache;
    for (size_t i = 0; i < t->outputs.len; ++i)
        if (!make_directories(parent(p->arena,t->outputs.items[i]))) return 1;
    if (!cache_dir) {
        struct timespec built = {0};
        bool current = mtime(stamp,&built) && same_command(p->arena,t->output,t->command.items);
        if (current) {
            char exe_path[PATH_MAX]; struct timespec exe_t;
            if (resolve_executable(p->arena,t->command.items[0],exe_path))
                current = mtime(exe_path,&exe_t) && !newer(exe_t,built);
        }
        for (size_t i = 0; current && i < p->inputs[t-p->targets].len; ++i) {
            struct timespec input;
            current = mtime(p->inputs[t-p->targets].items[i],&input) && !newer(input,built);
        }
        for (size_t i = 0; current && i < t->outputs.len; ++i) {
            const char *output = t->outputs.items[i]; struct stat st;
            current = !stat(output,&st) && S_ISREG(st.st_mode) && !newer(st.st_mtim,built);
        }
        if (current) { fprintf(stderr,"cesta build: %s: generator up to date\n",t->name); return 0; }
        unlink(stamp_artifact);
        if (run_generator_command(t,o,stamp)) return 1;
        record_command(p->arena,t->output,t->command.items);
        fprintf(stderr,"cesta build: %s: generated %zu outputs\n",t->name,t->outputs.len);
        return 0;
    }
    Words sorted_outputs = {0}, sorted_inputs = {0};
    for (size_t i = 0; i < t->outputs.len; ++i) {
        char *rel = normal_path(p->arena,t->outputs.items[i]);
        if (!safe_cache_relpath(rel)) {
            fprintf(stderr,"cesta build: %s: cached generator outputs must stay within the project tree: %s\n",
                    t->name,t->outputs.items[i]);
            words_free(&sorted_outputs); return 1;
        }
        push(&sorted_outputs,rel);
    }
    if (sorted_outputs.len > 1)
        qsort(sorted_outputs.items,sorted_outputs.len,sizeof(*sorted_outputs.items),compare_strings);
    size_t idx = (size_t)(t-p->targets);
    for (size_t i = 0; i < p->inputs[idx].len; ++i) unique_path(p,&sorted_inputs,p->inputs[idx].items[i]);
    for (size_t j = 0; j < t->depends.len; ++j)
        for (size_t k = 0; k < p->ntargets; ++k)
            if (!strcmp(t->depends.items[j],p->targets[k].name))
                for (size_t oi = 0; oi < output_count(&p->targets[k]); ++oi)
                    unique_path(p,&sorted_inputs,output_at(p,&p->targets[k],oi));
    if (sorted_inputs.len > 1)
        qsort(sorted_inputs.items,sorted_inputs.len,sizeof(*sorted_inputs.items),compare_strings);

    /* Warm local no-copy check against the live content key (including resolved
       executable hash) and verified local output hashes. */
    char live_key[65];
    if (!generator_key_and_snapshot(p,t,&sorted_inputs,&sorted_outputs,NULL,live_key,NULL,NULL,NULL,true)) {
        words_free(&sorted_outputs); words_free(&sorted_inputs); return 1;
    }
    if (verify_identity_at(p->arena,stamp_artifact,NULL,live_key,&sorted_outputs)) {
        fprintf(stderr,"cesta build: %s: generator up to date\n",t->name);
        words_free(&sorted_outputs); words_free(&sorted_inputs); return 0;
    }
    if (!make_directories(cache_dir)) {
        fprintf(stderr,"cesta build: %s: cannot create artifact cache %s: %s\n",t->name,cache_dir,strerror(errno));
        words_free(&sorted_outputs); words_free(&sorted_inputs); return 1;
    }

    /* Key and execute strictly against an isolated declared-input workspace
       snapshot (read-only project-relative inputs and project-relative
       executable, with external executables pinned via execv), retrying if
       the live workspace drifts before materialization. */
    for (int attempt = 0; attempt < 4; ++attempt) {
        char *snapshot = join(p->arena,cache_dir,"/.run-XXXXXX","");
        if (!mkdtemp(snapshot)) {
            fprintf(stderr,"cesta build: %s: cannot create workspace snapshot in %s: %s\n",
                    t->name,cache_dir,strerror(errno));
            words_free(&sorted_outputs); words_free(&sorted_inputs); return 1;
        }
        char snap_key[65];
        const char *exec_path = NULL;
        ExternalCheck *ext = NULL; size_t next = 0;
        if (!generator_key_and_snapshot(p,t,&sorted_inputs,&sorted_outputs,snapshot,snap_key,
                                        &exec_path,&ext,&next,true)) {
            remove_tree(snapshot);
            words_free(&sorted_outputs); words_free(&sorted_inputs); return 1;
        }
        int lock_fd = artifact_cache_lock(p->arena,cache_dir,snap_key);
        if (lock_fd < 0) {
            fprintf(stderr,"cesta build: %s: cannot lock artifact cache %s: %s\n",t->name,cache_dir,strerror(errno));
            free(ext); remove_tree(snapshot);
            words_free(&sorted_outputs); words_free(&sorted_inputs); return 1;
        }
        bool hit = artifact_cache_verify(p->arena,cache_dir,snap_key,&sorted_outputs);
        if (!hit) {
            if (run_generator_in_snapshot(p->arena,t,o,snapshot,exec_path,&sorted_outputs)) {
                close(lock_fd); free(ext); remove_tree(snapshot);
                words_free(&sorted_outputs); words_free(&sorted_inputs); return 1;
            }
            if (!external_checks_unchanged(ext,next)) {
                close(lock_fd); free(ext); remove_tree(snapshot);
                continue;
            }
            if (!artifact_cache_store_from(p->arena,cache_dir,snap_key,snapshot,&sorted_outputs)) {
                fprintf(stderr,"cesta build: %s: cannot update artifact cache %s\n",t->name,cache_dir);
                close(lock_fd); free(ext); remove_tree(snapshot);
                words_free(&sorted_outputs); words_free(&sorted_inputs); return 1;
            }
        }
        free(ext);
        char after_key[65];
        if (!generator_key_and_snapshot(p,t,&sorted_inputs,&sorted_outputs,NULL,after_key,NULL,NULL,NULL,false) ||
            memcmp(after_key,snap_key,64) != 0) {
            close(lock_fd); remove_tree(snapshot);
            continue;
        }
        unlink(stamp);
        unlink(stamp_artifact);
        const char *cache_id = join(p->arena,cache_dir,"/",join(p->arena,snap_key,".identity",""));
        bool ok = artifact_cache_materialize(p->arena,cache_dir,snap_key,&sorted_outputs) &&
                  copy_file_atomic(p->arena,cache_id,stamp_artifact,true,0644,NULL);
        close(lock_fd);
        remove_tree(snapshot);
        if (!ok) {
            fprintf(stderr,"cesta build: %s: cannot restore cached outputs from %s\n",t->name,cache_dir);
            words_free(&sorted_outputs); words_free(&sorted_inputs); return 1;
        }
        record_command(p->arena,t->output,t->command.items);
        if (hit)
            fprintf(stderr,"cesta build: %s: restored %zu outputs from artifact cache (%.12s)\n",
                    t->name,t->outputs.len,snap_key);
        else
            fprintf(stderr,"cesta build: %s: generated %zu outputs (cached %.12s)\n",
                    t->name,t->outputs.len,snap_key);
        words_free(&sorted_outputs); words_free(&sorted_inputs);
        return 0;
    }
    fprintf(stderr,"cesta build: %s: generator inputs changed concurrently during execution\n",t->name);
    words_free(&sorted_outputs); words_free(&sorted_inputs);
    return 1;
}

static bool is_file(const char *path);

/* Compile every out-of-date source of the target, at most `jobs` at a time;
   then link or archive when needed. */
static int build_target(Project *p, const Target *t, const Options *o) {
    CeArena *arena = p->arena;
    const Words *required[] = {&p->compile_inputs[t-p->targets], &p->inputs[t-p->targets]};
    for (size_t group = 0; group < sizeof required/sizeof *required; ++group)
        for (size_t i = 0; i < required[group]->len; ++i) {
            const char *path = required[group]->items[i]; struct stat info;
            FILE *file = !stat(path,&info) && S_ISREG(info.st_mode) ? fopen(path,"rb") : NULL;
            if (!file) { fprintf(stderr,"cesta build: unreadable command input: %s\n",path); return 1; }
            fclose(file);
        }
    if (!strcmp(t->kind,"generator")) return build_generator(p,t,o);
    const Profile *profile = profile_of(p,t);
    const char *directory = join(arena,p->out,"/",t->name);
    const char *output = target_output(p,t);
    Words sources = {0}, objects = {0}, object_identities = {0};
    if (!target_sources(p,t,&sources)) return 1;
    size_t compiled = 0, current = 0, failures = 0;
    Job *running = ce_alloc(arena,(o->jobs ? o->jobs : 1)*sizeof(*running)); size_t nrunning = 0;
    for (size_t i = 0; i <= sources.len; ++i) {
        /* Wait while the pool is full, and at the end until it drains. */
        while (nrunning && (nrunning == o->jobs || i == sources.len)) {
            int status; pid_t pid = waitpid(-1,&status,0);
            if (pid < 0) { if (errno == EINTR) continue; break; }
            for (size_t k = 0; k < nrunning; ++k) if (running[k].pid == pid) {
                bool ok = WIFEXITED(status) && !WEXITSTATUS(status);
                if (ok) {
                    record_command(arena,running[k].output,running[k].identity);
                    ok = materialize_object(arena,running[k].output,running[k].target);
                    if (!ok) fprintf(stderr,"cesta build: cannot share %s as %s\n",running[k].output,running[k].target);
                }
                else { ++failures; unlink(running[k].output); unlink(join(arena,running[k].output,".contracts","")); }
                if (!ok && WIFEXITED(status) && !WEXITSTATUS(status)) ++failures;
                running[k] = running[--nrunning]; break;
            }
        }
        if (i == sources.len) break;
        const char *source = sources.items[i];
        const char *object = join(arena,directory,"/obj/",join(arena,source,".o",""));
        Words flags = {0}; source_flags(p,t,source,&flags);
        const char *shared = shared_object_path(p,t,o,source,&flags,false);
        const char *depfile = join(arena,shared,".d","");
        push(&objects,(char *)object);
        push(&object_identities,(char *)shared);
        bool authored = suffix_is(source,".cesta") || suffix_is(source,".csexp");
        bool sidecar = has_sidecar_ownership(arena,source);
        bool checked_source = authored || sidecar;
        const char *contracts = join(arena,shared,".contracts","");
        Words cc = {0};
        push(&cc,(char *)o->self); push(&cc,"cc"); push(&cc,"--cc"); push(&cc,(char *)o->compiler);
        /* An authored unit or plain C unit with sidecar .c.ownership records
           what it defines and what its checked bodies call elsewhere, for the link check. */
        if (checked_source) { push(&cc,"--contracts"); push(&cc,(char *)contracts); }
        if (p->read_warnings) push(&cc,"--read-warnings");
        for (size_t k = 0; k < flags.len; ++k) push(&cc,flags.items[k]);
        push(&cc,"-MMD"); push(&cc,"-MF"); push(&cc,(char *)depfile);
        push(&cc,"-c"); push(&cc,(char *)source); push(&cc,"-o"); push(&cc,(char *)shared);
        struct timespec built;
        struct timespec generator;
        bool uses_cesta = p->read_warnings || checked_source;
        struct stat record;
        bool checked_unit = checked_source && !stat(contracts,&record);
        /* Plain inputs delegate unchanged: cache their native command. An
           authored input or census additionally depends on this Cesta tool. */
        char **identity = uses_cesta ? cc.items : cc.items+3;
        bool response_current = true;
        if (mtime(shared,&built)) for (size_t k = 0; k < p->compile_inputs[t-p->targets].len; ++k) {
            struct timespec input;
            response_current &= mtime(p->compile_inputs[t-p->targets].items[k],&input) && !newer(input,built);
        }
        if (mtime(shared,&built) && same_command(arena,shared,identity) &&
            (!uses_cesta || (mtime(o->self,&generator) && !newer(generator,built))) &&
            response_current && dependencies_current(arena,depfile,source,built,checked_unit)) {
            if (!materialize_object(arena,shared,object)) {
                fprintf(stderr,"cesta build: cannot share %s as %s\n",shared,object); ++failures;
            } else ++current;
            words_free(&flags); words_free(&cc); continue;
        }
        if (!make_directories(parent(arena,shared))) {
            fprintf(stderr,"cesta build: cannot create %s\n",parent(arena,shared)); ++failures;
            words_free(&flags); words_free(&cc); continue;
        }
        if (o->verbose) echo(cc.items);
        char **argv = ce_alloc(arena,(cc.len+1)*sizeof(*argv));
        memcpy(argv,cc.items,(cc.len+1)*sizeof(*argv)); words_free(&flags); words_free(&cc);
        pid_t pid = start(argv);
        if (pid < 0) { ++failures; continue; }
        running[nrunning++] = (Job){pid,shared,object,uses_cesta ? argv : argv+3}; ++compiled;
    }
    int result = failures ? 1 : 0;
    if (!result) {
        Words link = {0};
        bool archive = !strcmp(t->kind,"archive");
        if (archive) { push(&link,"ar"); push(&link,"rcs"); push(&link,(char *)output); }
        else push(&link,(char *)o->compiler);
        for (size_t k = 0; k < objects.len; ++k) push(&link,objects.items[k]);
        if (!archive) {
            for (size_t k = 0; profile && k < profile->link.len; ++k) push(&link,profile->link.items[k]);
            for (size_t u = 0; u < t->uses.len; ++u) {
                const Package *pkg = package_of(p,t->uses.items[u]);
                for (size_t k = 0; pkg && k < pkg->link.len; ++k) push(&link,pkg->link.items[k]);
            }
            for (size_t k = 0; k < t->link.len; ++k) push(&link,t->link.items[k]);
            push(&link,"-o"); push(&link,(char *)output);
        }
        Words link_identity = {0};
        for (size_t k = 0; k < link.len; ++k) push(&link_identity,link.items[k]);
        push(&link_identity,"--cesta-object-identities--");
        for (size_t k = 0; k < object_identities.len; ++k) push(&link_identity,object_identities.items[k]);
        struct timespec linked; bool needed = !mtime(output,&linked) || !same_command(arena,output,link_identity.items);
        for (size_t k = 0; !needed && k < objects.len; ++k) {
            struct timespec t2;
            needed = !mtime(objects.items[k],&t2) || newer(t2,linked);
        }
        const Words *inputs = &p->inputs[(size_t)(t-p->targets)];
        for (size_t k = 0; !needed && k < inputs->len; ++k) {
            struct timespec t2;
            needed = !mtime(inputs->items[k],&t2) || newer(t2,linked);
        }
        /* The link records of the program's checked units: its own objects,
           then the archives and objects among its inputs. */
        Words records = {0}; CeLinkSummary summary = {0}; CeError link_error = {{0},0};
        const char *obligations = join(arena,directory,"/",join(arena,t->name,".obligations",""));
        bool composed = true;
        if (needed) {
            for (size_t k = 0; k < objects.len; ++k) {
                const char *record = join(arena,objects.items[k],".contracts","");
                if (is_file(record)) push(&records,(char *)record);
            }
            for (size_t k = 0; !archive && k < inputs->len; ++k) {
                const char *record = join(arena,inputs->items[k],".contracts","");
                if (is_file(record)) push(&records,(char *)record);
            }
            /* Every call a checked unit makes into another must meet the
               definition linked here, or stay a listed obligation. */
            if (!archive && records.len) {
                composed = ce_link_check(arena,t->name,records.items,records.len,obligations,&summary,&link_error);
                if (!composed) { fprintf(stderr,"cesta build: %s: %s\n",t->name,link_error.message); result = 1; }
            } else if (!archive) unlink(obligations);
        }
        if (needed && composed) {
            if (!make_directories(parent(arena,output))) { fprintf(stderr,"cesta build: cannot create %s\n",parent(arena,output)); result = 1; }
            else {
                if (archive) unlink(output);
                if (o->verbose) echo(link.items);
                pid_t pid = start(link.items); int status = 0;
                if (pid < 0) result = 1;
                else {
                    while (waitpid(pid,&status,0) < 0 && errno == EINTR) {}
                    result = WIFEXITED(status) && !WEXITSTATUS(status) ? 0 : 1;
                }
                /* An archive carries its members' records to the programs that link it. */
                if (!result && archive && !ce_link_merge(arena,records.items,records.len,join(arena,output,".contracts",""),&link_error)) {
                    fprintf(stderr,"cesta build: %s: %s\n",t->name,link_error.message); result = 1;
                }
                if (!result) record_command(arena,output,link_identity.items);
            }
        }
        fprintf(stderr,"cesta build: %s: %zu compiled, %zu up to date; %s %s\n",t->name,compiled,current,
                result ? "failed" : needed ? (archive ? "archived" : "linked") : "current",output);
        if (needed && !result && !archive && records.len)
            fprintf(stderr,"cesta build: %s: contracts: %zu units; %zu calls into other units meet checked definitions; "
                    "%zu native and %zu unchecked functions remain obligations; "
                    "%zu calls differ from their unchecked definitions (%s)\n",
                    t->name,summary.units,summary.checked,summary.native,summary.unchecked,summary.differing,obligations);
        words_free(&records);
        words_free(&link); words_free(&link_identity);
    } else fprintf(stderr,"cesta build: %s: %zu of %zu sources failed\n",t->name,failures,sources.len);
    words_free(&sources); words_free(&objects); words_free(&object_identities);
    return result;
}

static bool copy_file(const char *from, const char *to) {
    FILE *in = fopen(from,"rb");
    if (!in) return false;
    char *slash = strrchr(to,'/');
    if (slash) { *slash = 0; bool made = make_directories(to); *slash = '/'; if (!made) { fclose(in); return false; } }
    FILE *out = fopen(to,"wb");
    if (!out) { fclose(in); return false; }
    char buffer[65536]; size_t n; bool ok = true;
    while ((n = fread(buffer,1,sizeof buffer,in))) ok &= fwrite(buffer,1,n,out) == n;
    struct stat st;
    ok &= !ferror(in) && !fstat(fileno(in),&st);
    if (ok) ok = !fchmod(fileno(out),st.st_mode & 0777);
    fclose(in); ok &= fclose(out) == 0; return ok;
}

static bool is_file(const char *path) { struct stat st; return !stat(path,&st) && S_ISREG(st.st_mode); }

/* A word for a shell command inside a make recipe. */
static void make_word(FILE *f, const char *word) {
    fputc('\'',f);
    for (const char *c = word; *c; ++c) {
        if (*c == '\'') fputs("'\\''",f);
        else if (*c == '$') fputs("$$",f);
        else fputc(*c,f);
    }
    fputc('\'',f);
}

static void make_path(FILE *f, const char *path) {
    for (const char *c = path; *c; ++c) {
        if (*c == '$') fputc('$',f);
        else if (strchr(" #:\t\\%",*c)) fputc('\\',f);
        fputc(*c,f);
    }
}

static bool local_export_path(Project *p, const char *path) {
    const char *normalized = normal_path(p->arena,path);
    if (!strcmp(normalized,"GNUmakefile"))
        return fail(p,NULL,"export reserves GNUmakefile for its build rules");
    return (normalized[0] != '/' && strcmp(normalized,"..") && strncmp(normalized,"../",3) &&
            !strchr(normalized,'\n') && !strchr(normalized,'\r')) ||
           fail(p,NULL,"exported sources and outputs must stay within the project tree");
}

static bool target_file(Project *p, const char *path) {
    const char *normalized = normal_path(p->arena,path);
    for (size_t i = 0; i < p->ntargets; ++i)
        if (!strcmp(normalized,normal_path(p->arena,target_output(p,&p->targets[i])))) return true;
    return false;
}

static bool copy_input(Project *p, const char *into, const char *path) {
    /* Absolute SDK inputs remain external compiler/linker dependencies. */
    if (path[0] == '/' || target_file(p,path)) return true;
    if (!local_export_path(p,path)) return false;
    const char *normalized = normal_path(p->arena,path);
    if (!is_file(normalized) || !copy_file(normalized,join(p->arena,into,"/",normalized))) {
        fprintf(stderr,"cesta build: cannot export input %s\n",path); return false;
    }
    return true;
}

/* Ask the selected compiler for active non-system headers. Reading the C on
   stdin lets quoted includes search the authored directory without accidentally
   preferring an old copy in a reused export directory. This also makes include
   "." safe: no recursive copy of the project or the destination is needed. */
static bool export_headers(Project *p, const Options *o, const Words *flags,
                           const char *source, const char *rendered, const char *object,
                           const char *into) {
    if (suffix_is(source,".s")) return true;
    const char *depfile = join(p->arena,into,"/",join(p->arena,object,".d",""));
    if (!make_directories(parent(p->arena,depfile))) return false;
    Words cmd = {0};
    push(&cmd,(char *)o->compiler);
    for (size_t i = 0; i < flags->len; ++i) push(&cmd,flags->items[i]);
    push(&cmd,"-iquote"); push(&cmd,parent(p->arena,source));
    push(&cmd,"-x"); push(&cmd,suffix_is(source,".S") ? "assembler-with-cpp" : "c");
    push(&cmd,"-MM"); push(&cmd,"-MF"); push(&cmd,(char *)depfile);
    push(&cmd,"-MQ"); push(&cmd,(char *)object); push(&cmd,"-");
    if (o->verbose) echo(cmd.items);
    int result = run_with_input(cmd.items,rendered); words_free(&cmd);
    if (result) return false;
    CeText dependency_text; CeError error = {{0},0};
    bool ok = ce_read_file(p->arena,depfile,&dependency_text,&error);
    Words headers = {0};
    /* GCC emits an empty file for stdin with no non-system headers. */
    if (ok && dependency_text.len) ok = read_dependencies(p->arena,depfile,&headers);
    for (size_t i = 0; ok && i < headers.len; ++i) ok = copy_input(p,into,headers.items[i]);
    if (!ok) fprintf(stderr,"cesta build: cannot record exported headers for %s\n",source);
    words_free(&headers); return ok;
}

static bool suffix_is(const char *path, const char *suffix) {
    size_t n = strlen(path), m = strlen(suffix);
    return n >= m && !strcmp(path+n-m,suffix);
}

/* Readable C for building without Cesta: each .cesta source exported as C,
   other sources, include directories and files named by flags copied, and a
   Makefile with the project's commands. */
static int export_targets(Project *p, const Options *o, const char *into) {
    CeArena *arena = p->arena;
    if (!make_directories(into)) { fprintf(stderr,"cesta build: cannot create %s\n",into); return 1; }
    FILE *mk = fopen(join(arena,into,"/GNUmakefile",""),"wb");
    if (!mk) { fprintf(stderr,"cesta build: cannot write %s/GNUmakefile\n",into); return 1; }
    fprintf(mk,"# Readable C exported by cesta build from %s; builds without Cesta.\n",p->path);
    fprintf(mk,"CC = %s\nAR = ar\n.DEFAULT_GOAL := all\n.DELETE_ON_ERROR:\n\n.PHONY: all\nall:",o->compiler);
    for (size_t k = 0; k < p->ntargets; ++k) {
        if (p->selected[k]) { fputc(' ',mk); make_path(mk,target_output(p,&p->targets[k])); }
    }
    fputs("\n",mk);
    int result = 0;
    Words depfiles = {0}, emitted_objects = {0};
    for (size_t position = 0; !result && position < p->ntargets; ++position) {
        size_t k = p->order[position];
        const Target *t = &p->targets[k];
        if (!p->selected[k]) continue;
        if (!strcmp(t->kind,"generator")) {
            for (size_t i = 0; !result && i < p->inputs[k].len; ++i)
                if (!copy_input(p,into,p->inputs[k].items[i])) result = 1;
            for (size_t i = 0; !result && i < t->outputs.len; ++i) {
                if (!local_export_path(p,t->outputs.items[i]) || !copy_input(p,into,t->outputs.items[i])) result = 1;
                if (i) fputc(' ',mk);
                make_path(mk,t->outputs.items[i]);
            }
            fputs(t->outputs.len > 1 ? " &: GNUmakefile" : ": GNUmakefile",mk);
            for (size_t i = 0; i < p->inputs[k].len; ++i) { fputc(' ',mk); make_path(mk,p->inputs[k].items[i]); }
            fputs("\n\t@mkdir -p",mk);
            for (size_t i = 0; i < t->outputs.len; ++i) { fputc(' ',mk); make_word(mk,parent(arena,t->outputs.items[i])); }
            fputs("\n\t",mk);
            for (size_t i = 0; i < t->command.len; ++i) { if (i) fputc(' ',mk); make_word(mk,t->command.items[i]); }
            fputs("\n",mk);
            for (size_t i = 0; i < t->outputs.len; ++i) {
                fputs("\t@test -f ",mk); make_word(mk,t->outputs.items[i]); fputc('\n',mk);
            }
            continue;
        }
        Words sources = {0}, flags = {0}, objects = {0};
        if (!target_sources(p,t,&sources)) { result = 1; break; }
        compile_flags(p,t,&flags);
        const Profile *profile = profile_of(p,t);
        if (!local_export_path(p,target_output(p,t))) result = 1;
        for (size_t i = 0; !result && i < p->inputs[k].len; ++i)
            if (!copy_input(p,into,p->inputs[k].items[i])) result = 1;
        for (size_t i = 0; !result && i < p->compile_inputs[k].len; ++i)
            if (!copy_input(p,into,p->compile_inputs[k].items[i])) result = 1;
        for (size_t i = 0; !result && i < sources.len; ++i) {
            const char *source = sources.items[i], *exported = source;
            words_free(&flags); source_flags(p,t,source,&flags);
            if (!local_export_path(p,source)) { result = 1; break; }
            const char *object = join(arena,p->out,"/",join(arena,t->name,"/obj/",join(arena,source,".o","")));
            const char *shared = shared_object_path(p,t,o,source,&flags,true);
            bool emitted = false;
            for (size_t k = 0; k < emitted_objects.len; ++k) emitted |= !strcmp(emitted_objects.items[k],shared);
            if (suffix_is(source,".cesta") || suffix_is(source,".csexp")) {
                char *c = join(arena,source,"",""); strcpy(c+strlen(c)-6,".c"); exported = c;
                char *target_path = join(arena,into,"/",exported);
                if (!emitted) {
                    if (!make_directories(parent(arena,target_path))) { result = 1; break; }
                    Words cmd = {0};
                    push(&cmd,(char *)o->self); push(&cmd,"export-c"); push(&cmd,"--cc"); push(&cmd,(char *)o->compiler);
                    push(&cmd,"--presentation"); push(&cmd,"native-c/1");
                    push(&cmd,"-o"); push(&cmd,target_path); push(&cmd,(char *)source); push(&cmd,"--");
                    for (size_t f = 0; f < flags.len; ++f) push(&cmd,flags.items[f]);
                    if (o->verbose) echo(cmd.items);
                    pid_t pid = start(cmd.items); int status = 0;
                    if (pid < 0) result = 1;
                    else { while (waitpid(pid,&status,0) < 0 && errno == EINTR) {} if (!WIFEXITED(status) || WEXITSTATUS(status)) result = 1; }
                    words_free(&cmd);
                }
            } else if (!emitted && !copy_file(source,join(arena,into,"/",source))) {
                fprintf(stderr,"cesta build: cannot copy %s\n",source); result = 1;
            }
            if (result) break;
            const char *rendered = join(arena,into,"/",exported);
            if (!emitted && !export_headers(p,o,&flags,source,rendered,shared,into)) { result = 1; break; }
            push(&objects,(char *)object);
            if (!emitted) {
                push(&emitted_objects,(char *)shared);
                unique_path(p,&depfiles,join(arena,shared,".d",""));
                fputc('\n',mk); make_path(mk,shared); fputs(": ",mk); make_path(mk,exported);
                for (size_t r = 0; r < p->compile_inputs[k].len; ++r) { fputc(' ',mk); make_path(mk,p->compile_inputs[k].items[r]); }
                fputs(" GNUmakefile\n\t@mkdir -p \"$(@D)\"\n\t$(CC)",mk);
                for (size_t f = 0; f < flags.len; ++f) { fputc(' ',mk); make_word(mk,flags.items[f]); }
                fputs(" -MMD -MP -MF \"$@.d\" -MQ \"$@\" -c ",mk); make_word(mk,exported);
                fputs(" -o \"$@\"\n",mk);
            }
            fputc('\n',mk); make_path(mk,object); fputs(": ",mk); make_path(mk,shared);
            fputs("\n\t@mkdir -p ",mk); make_word(mk,parent(arena,object));
            fputs("\n\tln -f ",mk); make_word(mk,shared);
            fputs(" \"$@\"\n",mk);
        }
        if (!result) {
            const char *output = target_output(p,t);
            bool archive = !strcmp(t->kind,"archive");
            fputc('\n',mk); make_path(mk,output); fputs(": GNUmakefile",mk);
            for (size_t i = 0; i < objects.len; ++i) { fputc(' ',mk); make_path(mk,objects.items[i]); }
            for (size_t i = 0; i < p->inputs[k].len; ++i) { fputc(' ',mk); make_path(mk,p->inputs[k].items[i]); }
            fputs("\n\t@mkdir -p \"$(@D)\"\n",mk);
            if (archive) {
                fputs("\trm -f \"$@\" && $(AR) rcs \"$@\"",mk);
                for (size_t i = 0; i < objects.len; ++i) { fputc(' ',mk); make_word(mk,objects.items[i]); }
                fputs("\n",mk);
            } else {
                fputs("\t$(CC)",mk);
                for (size_t i = 0; i < objects.len; ++i) { fputc(' ',mk); make_word(mk,objects.items[i]); }
                for (size_t i = 0; profile && i < profile->link.len; ++i) { fputc(' ',mk); make_word(mk,profile->link.items[i]); }
                for (size_t u = 0; u < t->uses.len; ++u) {
                    const Package *pkg = package_of(p,t->uses.items[u]);
                    for (size_t i = 0; pkg && i < pkg->link.len; ++i) { fputc(' ',mk); make_word(mk,pkg->link.items[i]); }
                }
                for (size_t i = 0; i < t->link.len; ++i) { fputc(' ',mk); make_word(mk,t->link.items[i]); }
                fputs(" -o \"$@\"\n",mk);
            }
            fprintf(stderr,"cesta build: %s: exported %zu sources to %s\n",t->name,sources.len,into);
        }
        words_free(&sources); words_free(&flags); words_free(&objects);
    }
    fputs("\n-include",mk);
    for (size_t i = 0; i < depfiles.len; ++i) { fputc(' ',mk); make_path(mk,depfiles.items[i]); }
    fputc('\n',mk); words_free(&depfiles); words_free(&emitted_objects);
    if (fclose(mk)) result = 1;
    return result;
}

static const char *resolve_cli_path(CeArena *arena, const char *path) {
    if (!path || !path[0] || path[0] == '/') return path;
    char cwd[PATH_MAX];
    if (!getcwd(cwd,sizeof cwd)) return path;
    return join(arena,cwd,"/",path);
}

static void free_project(Project *p) {
    for (size_t k = 0; k < p->nprofiles; ++k) {
        words_free(&p->profiles[k].flags); words_free(&p->profiles[k].link); words_free(&p->profiles[k].inputs);
    }
    for (size_t k = 0; k < p->npackages; ++k) {
        Package *pkg = &p->packages[k];
        words_free(&pkg->includes); words_free(&pkg->headers); words_free(&pkg->sources);
        words_free(&pkg->interfaces); words_free(&pkg->flags); words_free(&pkg->link);
        words_free(&pkg->abi_constants);
    }
    for (size_t k = 0; k < p->ntargets; ++k) {
        Target *t = &p->targets[k];
        words_free(&t->sources); words_free(&t->includes); words_free(&t->defines);
        words_free(&t->flags); words_free(&t->link);
        words_free(&t->depends); words_free(&t->uses); words_free(&t->inputs);
        words_free(&t->command); words_free(&t->outputs);
        words_free(&t->compile_requires);
        for (size_t i = 0; i < t->nsource_options; ++i) {
            words_free(&t->source_options[i].flags); words_free(&t->source_options[i].includes);
            words_free(&t->source_options[i].defines);
        }
        if (p->inputs) words_free(&p->inputs[k]);
        if (p->compile_inputs) words_free(&p->compile_inputs[k]);
    }
}

static bool verify_selected_packages(Project *p, const Options *o, bool all_packages,
                                     bool json, FILE *json_diags, bool *diag_written,
                                     CePackageLock **out_locks, size_t *out_nlocks,
                                     CeError *error) {
    if (out_locks) *out_locks = NULL;
    if (out_nlocks) *out_nlocks = 0;
    if (!p->npackages) return true;
    CePackageSpec *specs = ce_alloc(p->arena,p->npackages * sizeof(*specs));
    size_t nspecs = 0;
    for (size_t k = 0; k < p->npackages; ++k) {
        bool needed = all_packages;
        for (size_t t = 0; !needed && t < p->ntargets; ++t) {
            if (!p->selected[t]) continue;
            for (size_t u = 0; u < p->targets[t].uses.len; ++u)
                if (!strcmp(p->targets[t].uses.items[u],p->packages[k].name)) { needed = true; break; }
        }
        if (needed) specs[nspecs++] = package_spec(&p->packages[k]);
    }
    if (!nspecs) return true;
    CePackageLock *locks = ce_alloc(p->arena,nspecs * sizeof(*locks));
    const char *lock_path = p->lock_file ? p->lock_file : "cesta.lock";
    bool ok = ce_lock_verify(p->arena,lock_path,o->compiler,specs,nspecs,
                             json ? json_diags : NULL,json ? diag_written : NULL,locks,error);
    if (out_locks) *out_locks = locks;
    if (out_nlocks) *out_nlocks = nspecs;
    return ok;
}

static pid_t start_stderr_file(char **argv, const char *stderr_path) {
    int fd = open(stderr_path,O_WRONLY|O_CREAT|O_TRUNC|O_CLOEXEC,0644);
    if (fd < 0) return -1;
    posix_spawn_file_actions_t actions;
    int err = posix_spawn_file_actions_init(&actions);
    bool initialized = err == 0;
    if (!err) err = posix_spawn_file_actions_adddup2(&actions,fd,STDERR_FILENO);
    if (!err && fd != STDERR_FILENO) err = posix_spawn_file_actions_addclose(&actions,fd);
    pid_t pid = -1;
    if (!err) err = posix_spawnp(&pid,argv[0],&actions,NULL,argv,environ);
    if (initialized) posix_spawn_file_actions_destroy(&actions);
    close(fd);
    return err ? -1 : pid;
}

static void append_jsonl_file(CeArena *arena, const char *path, FILE *out, bool *written) {
    CeText text = {0}; CeError ignored = {{0},0};
    if (!ce_read_file(arena,path,&text,&ignored) || !text.len) return;
    size_t start = 0;
    for (size_t i = 0; i <= text.len; ++i) {
        if (i < text.len && text.data[i] != '\n') continue;
        size_t a = start, b = i;
        while (a < b && (text.data[a] == ' ' || text.data[a] == '\t' || text.data[a] == '\r')) ++a;
        while (b > a && (text.data[b-1] == ' ' || text.data[b-1] == '\t' || text.data[b-1] == '\r')) --b;
        if (b > a) {
            if (*written) fputc(',',out);
            *written = true;
            if (text.data[a] == '{') fwrite(text.data+a,1,b-a,out);
            else {
                fputs("{\"severity\":\"error\",\"kind\":\"check-error\",\"message\":",out);
                ce_json_string(out,(CeText){text.data+a,b-a});
                fputc('}',out);
            }
        }
        start = i+1;
    }
}

typedef struct {
    const char *name, *kind;
    bool ok;
    size_t sources, checked_units, unannotated_sources;
    CeLinkSummary link;
    Words records;
    Words unannotated;
} CheckReport;

typedef struct {
    pid_t pid;
    const char *source, *contracts, *diag_path;
} CheckJob;

static bool is_checked_c_file(CeArena *arena, const char *path, CeText *out_source) {
    CeText source = {0}; CeError ignored = {{0},0};
    if (!ce_read_file(arena,path,&source,&ignored)) return false;
    CeAtom *doc = NULL;
    if (!ce_atom_read(arena,source,&doc,&ignored)) return false;
    if (!ce_checked_document(doc)) return false;
    if (out_source) *out_source = source;
    return true;
}

static bool has_sidecar_ownership(CeArena *arena, const char *source) {
    return suffix_is(source,".c") && is_file(join(arena,source,".ownership",""));
}

static bool check_target_records(Project *p, const Target *t, const Options *o, bool json,
                                 bool quiet, bool run_link, FILE *json_diags, bool *diag_written,
                                 CheckReport *rep) {
    CeArena *arena = p->arena;
    *rep = (CheckReport){.name=t->name,.kind=t->kind,.ok=true};
    size_t tidx = (size_t)(t - p->targets);
    for (size_t i = 0; i < p->compile_inputs[tidx].len; ++i) {
        const char *path = p->compile_inputs[tidx].items[i];
        if (!is_file(path)) {
            if (json) {
                if (*diag_written) fputc(',',json_diags);
                *diag_written = true;
                fputs("{\"severity\":\"error\",\"kind\":\"check-error\",\"file\":",json_diags);
                ce_json_cstr(json_diags,path);
                fputs(",\"message\":\"unreadable compile input\"}",json_diags);
            } else fprintf(stderr,"cesta check: %s: unreadable compile input: %s\n",t->name,path);
            rep->ok = false; return false;
        }
    }
    if (!strcmp(t->kind,"generator")) return build_generator(p,t,o) == 0;
    const char *check_dir = join(arena,p->out,"/.check/",t->name);
    if (!make_directories(check_dir)) {
        if (!json) fprintf(stderr,"cesta check: cannot create %s\n",check_dir);
        rep->ok = false; return false;
    }
    Words sources = {0};
    if (!target_sources(p,t,&sources)) { rep->ok = false; return false; }
    rep->sources = sources.len;
    size_t failures = 0;
    CheckJob *running = ce_alloc(arena,(o->jobs ? o->jobs : 1)*sizeof(*running));
    size_t nrunning = 0;
    const char **contract_paths = ce_alloc(arena,(sources.len ? sources.len : 1)*sizeof(*contract_paths));
    const char **diag_paths = ce_alloc(arena,(sources.len ? sources.len : 1)*sizeof(*diag_paths));
    for (size_t i = 0; i <= sources.len; ++i) {
        while (nrunning && (nrunning == o->jobs || i == sources.len)) {
            int status; pid_t pid = waitpid(-1,&status,0);
            if (pid < 0) { if (errno == EINTR) continue; break; }
            for (size_t k = 0; k < nrunning; ++k) if (running[k].pid == pid) {
                bool ok = WIFEXITED(status) && !WEXITSTATUS(status);
                if (!ok) { ++failures; if (running[k].contracts) unlink(running[k].contracts); }
                running[k] = running[--nrunning]; break;
            }
        }
        if (i == sources.len) break;
        const char *source = sources.items[i];
        bool authored = suffix_is(source,".cesta") || suffix_is(source,".csexp");
        bool sidecar = has_sidecar_ownership(arena,source);
        bool wants_contracts = authored || sidecar;
        const char *contracts = wants_contracts ? join(arena,check_dir,"/src/",join(arena,source,".contracts","")) : NULL;
        contract_paths[i] = contracts;
        if (contracts) {
            if (!make_directories(parent(arena,contracts))) { ++failures; continue; }
            unlink(contracts);
        }
        Words flags = {0}; source_flags(p,t,source,&flags);
        Words cc = {0};
        push(&cc,(char *)o->self); push(&cc,"cc"); push(&cc,"--cc"); push(&cc,(char *)o->compiler);
        if (json) push(&cc,"--json-diagnostics");
        if (contracts) { push(&cc,"--contracts"); push(&cc,(char *)contracts); }
        for (size_t k = 0; k < flags.len; ++k) push(&cc,flags.items[k]);
        push(&cc,"-fsyntax-only"); push(&cc,(char *)source);
        if (o->verbose && !json) echo(cc.items);
        char **argv = ce_alloc(arena,(cc.len+1)*sizeof(*argv));
        memcpy(argv,cc.items,(cc.len+1)*sizeof(*argv));
        words_free(&flags); words_free(&cc);
        char diag_name[64]; snprintf(diag_name,sizeof diag_name,"/diag-%zu.jsonl",i);
        const char *diag_path = json ? join(arena,check_dir,diag_name,"") : NULL;
        diag_paths[i] = diag_path;
        pid_t pid = diag_path ? start_stderr_file(argv,diag_path) : start(argv);
        if (pid < 0) { ++failures; continue; }
        running[nrunning++] = (CheckJob){pid,source,contracts,diag_path};
    }
    if (json) {
        for (size_t i = 0; i < sources.len; ++i) if (diag_paths[i]) {
            append_jsonl_file(arena,diag_paths[i],json_diags,diag_written);
            unlink(diag_paths[i]);
        }
    }
    for (size_t i = 0; i < sources.len; ++i) {
        if (contract_paths[i] && is_file(contract_paths[i])) {
            push(&rep->records,(char *)contract_paths[i]);
            ++rep->checked_units;
        } else {
            push(&rep->unannotated,sources.items[i]);
            ++rep->unannotated_sources;
        }
    }
    bool archive = !strcmp(t->kind,"archive");
    if (!failures && archive) {
        CeError merge_err = {{0},0};
        const char *merged = join(arena,check_dir,"/archive.contracts","");
        if (!ce_link_merge(arena,rep->records.items,rep->records.len,merged,&merge_err)) {
            if (json) {
                if (*diag_written) fputc(',',json_diags);
                *diag_written = true;
                fputs("{\"severity\":\"error\",\"kind\":\"link-error\",\"message\":",json_diags);
                ce_json_cstr(json_diags,merge_err.message);
                fputc('}',json_diags);
            } else fprintf(stderr,"cesta check: %s: %s\n",t->name,merge_err.message);
            ++failures;
        }
    }
    if (!failures && !archive) {
        /* Pull archive dependency check records, plus any pre-built external records. */
        Words all_records = {0};
        for (size_t i = 0; i < rep->records.len; ++i) push(&all_records,rep->records.items[i]);
        for (size_t j = 0; j < p->ntargets; ++j) {
            if (!p->edges[tidx * p->ntargets + j]) continue;
            if (strcmp(p->targets[j].kind,"archive")) continue;
            const char *dep_rec = join(arena,p->out,"/.check/",join(arena,p->targets[j].name,"/archive.contracts",""));
            if (is_file(dep_rec)) push(&all_records,(char *)dep_rec);
        }
        const Words *inputs = &p->inputs[tidx];
        for (size_t k = 0; k < inputs->len; ++k) {
            if (target_file(p,inputs->items[k])) continue;
            const char *ext_rec = join(arena,inputs->items[k],".contracts","");
            if (is_file(ext_rec)) push(&all_records,(char *)ext_rec);
        }
        words_free(&rep->records);
        rep->records = all_records;
        if (run_link && rep->records.len) {
            CeError link_err = {{0},0};
            bool composed = ce_link_check_json(arena,t->name,rep->records.items,rep->records.len,NULL,
                                               json ? json_diags : NULL,json ? diag_written : NULL,
                                               &rep->link,&link_err);
            if (!composed) {
                if (!json) fprintf(stderr,"cesta check: %s: %s\n",t->name,link_err.message);
                ++failures;
            }
        }
    }
    rep->ok = failures == 0;
    if (!json && !quiet) {
        if (!rep->ok) fprintf(stderr,"cesta check: %s: failed (%zu error%s)\n",t->name,failures,failures == 1 ? "" : "s");
        else if (!archive && rep->records.len)
            fprintf(stderr,"cesta check: %s: ok (%zu sources, %zu checked units, %zu unannotated; "
                           "%zu cross-unit calls verified, %zu unchecked, %zu native obligations)\n",
                    t->name,rep->sources,rep->checked_units,rep->unannotated_sources,
                    rep->link.checked,rep->link.unchecked,rep->link.native);
        else fprintf(stderr,"cesta check: %s: ok (%zu sources, %zu checked units)\n",
                     t->name,rep->sources,rep->checked_units);
    }
    words_free(&sources);
    return rep->ok;
}

static bool is_source_arg(const char *arg) {
    return suffix_is(arg,".cesta") || suffix_is(arg,".csexp") || suffix_is(arg,".c");
}

static int check_standalone_units(CeArena *arena, const Options *o, bool json,
                                  char **files, size_t nfiles, char **extra_flags, size_t nextra) {
    char *temp_buf = NULL; size_t temp_len = 0; bool diag_written = false;
    FILE *json_diags = json ? open_memstream(&temp_buf,&temp_len) : NULL;
    const char *tmp_base = getenv("TMPDIR");
    if (!tmp_base || !tmp_base[0]) tmp_base = "/tmp";
    char *tmpl = join(arena,tmp_base,"/cesta-check-XXXXXX","");
    char *workdir = mkdtemp(tmpl);
    if (!workdir) {
        if (json_diags) fclose(json_diags);
        free(temp_buf);
        fprintf(stderr,"cesta check: cannot create temporary check directory\n");
        return 2;
    }
    Words records = {0};
    size_t checked_units = 0, unannotated = 0, failures = 0;
    CeLinkSummary link = {0};
    for (size_t i = 0; i < nfiles; ++i) {
        const char *path = files[i];
        CeText source = {0};
        if (suffix_is(path,".cesta") && is_checked_c_file(arena,path,&source)) {
            CeError err = {{0},0}; CeNativeOutput out = {0};
            if (!ce_checked_text(arena,source,path,false,NULL,&out,&err)) {
                ++failures;
                if (json) {
                    if (diag_written) fputc(',',json_diags);
                    diag_written = true;
                    CeDiagnostic d = {0};
                    d.present = true; d.severity = "error"; d.kind = "checked-error";
                    snprintf(d.file,sizeof d.file,"%s",path);
                    d.line = ce_source_line(source,err.offset,&d.column);
                    snprintf(d.message,sizeof d.message,"%s",err.message);
                    ce_diagnostic_write_json(json_diags,&d);
                } else {
                    CeRouteStyle style = {.color=ce_route_color(STDERR_FILENO,0,NULL)};
                    ce_report_error(stderr,path,source,err.offset,err.message,&style);
                }
            } else {
                ++checked_units;
            }
            continue;
        }
        char rec_name[64], diag_name[64];
        snprintf(rec_name,sizeof rec_name,"/unit-%zu.contracts",i);
        snprintf(diag_name,sizeof diag_name,"/diag-%zu.jsonl",i);
        const char *rec_path = join(arena,workdir,rec_name,"");
        const char *diag_path = join(arena,workdir,diag_name,"");
        Words cc = {0};
        push(&cc,(char *)o->self); push(&cc,"cc"); push(&cc,"--cc"); push(&cc,(char *)o->compiler);
        if (json) push(&cc,"--json-diagnostics");
        push(&cc,"--contracts"); push(&cc,(char *)rec_path);
        for (size_t k = 0; k < nextra; ++k) push(&cc,extra_flags[k]);
        push(&cc,"-fsyntax-only"); push(&cc,(char *)path);
        if (o->verbose && !json) echo(cc.items);
        pid_t pid = json ? start_stderr_file(cc.items,diag_path) : start(cc.items);
        words_free(&cc);
        int status = 0;
        if (pid < 0) ++failures;
        else {
            while (waitpid(pid,&status,0) < 0 && errno == EINTR) {}
            if (!WIFEXITED(status) || WEXITSTATUS(status)) ++failures;
        }
        if (json) {
            append_jsonl_file(arena,diag_path,json_diags,&diag_written);
            unlink(diag_path);
        }
        if (is_file(rec_path)) { push(&records,(char *)rec_path); ++checked_units; }
        else ++unannotated;
    }
    if (!failures && records.len) {
        CeError link_err = {{0},0};
        if (!ce_link_check_json(arena,"units",records.items,records.len,NULL,
                                json ? json_diags : NULL,json ? &diag_written : NULL,
                                &link,&link_err)) {
            if (!json) fprintf(stderr,"cesta check: %s\n",link_err.message);
            ++failures;
        }
    }
    if (json_diags) fclose(json_diags);
    bool ok = failures == 0;
    if (json) {
        fputs("{\"format\":\"cesta.check.v1\",\"ok\":",stdout);
        fputs(ok ? "true" : "false",stdout);
        fprintf(stdout,",\"targets\":[{\"name\":\"units\",\"kind\":\"units\",\"ok\":%s,"
                       "\"sources\":%zu,\"checked_units\":%zu,\"unannotated_sources\":%zu,"
                       "\"checked_calls\":%zu,\"unchecked\":%zu,\"native\":%zu,"
                       "\"mismatches\":%zu,\"differing\":%zu}],\"diagnostics\":[",
                ok ? "true" : "false",nfiles,checked_units,unannotated,
                link.checked,link.unchecked,link.native,link.mismatches,link.differing);
        if (temp_buf && temp_len) fwrite(temp_buf,1,temp_len,stdout);
        fputs("]}\n",stdout);
    } else if (ok) {
        fprintf(stderr,"cesta check: ok (%zu files, %zu checked units, %zu cross-unit calls verified, %zu unchecked, %zu native)\n",
                nfiles,checked_units,link.checked,link.unchecked,link.native);
    }
    free(temp_buf);
    words_free(&records);
    remove_tree(workdir);
    return ok ? 0 : 1;
}

int ce_check_command(int argc, char **argv) {
    CeArena arena = {0};
    Options o = {.jobs=1};
    const char *file = "cesta.project", *directory = NULL;
    bool file_given = false, json = false, after_dash = false;
    char **wanted = ce_alloc(&arena,(size_t)argc*sizeof(*wanted)); size_t nwanted = 0;
    char **extra_flags = ce_alloc(&arena,(size_t)argc*sizeof(*extra_flags)); size_t nextra = 0;
    for (int i = 2; i < argc; ++i) {
        if (after_dash) { extra_flags[nextra++] = argv[i]; continue; }
        if (!strcmp(argv[i],"--")) { after_dash = true; continue; }
        if (!strcmp(argv[i],"-C") && i+1 < argc) directory = argv[++i];
        else if (!strcmp(argv[i],"-f") && i+1 < argc) { file = argv[++i]; file_given = true; }
        else if (!strcmp(argv[i],"--cc") && i+1 < argc) o.compiler = argv[++i];
        else if (!strcmp(argv[i],"-j") && i+1 < argc) o.jobs = (size_t)strtoul(argv[++i],NULL,10);
        else if (!strncmp(argv[i],"-j",2) && argv[i][2]) o.jobs = (size_t)strtoul(argv[i]+2,NULL,10);
        else if (!strcmp(argv[i],"-v")) o.verbose = true;
        else if (!strcmp(argv[i],"--json")) json = true;
        else if (!strcmp(argv[i],"--artifact-cache") && i+1 < argc) o.artifact_cache = argv[++i];
        else if (argv[i][0] == '-') {
            fprintf(stderr,"usage: cesta check [-C DIR] [-f FILE] [--cc COMPILER] [-j N] [-v] [--json] [TARGET...]\n"
                           "       cesta check [--cc COMPILER] [--json] FILE... [-- NATIVE-FLAGS]\n");
            ce_arena_free(&arena); return 2;
        } else wanted[nwanted++] = argv[i];
    }
    if (!o.jobs) o.jobs = 1;
    char self[PATH_MAX]; ssize_t length = readlink("/proc/self/exe",self,sizeof self-1);
    if (length <= 0) { fprintf(stderr,"cesta check: cannot locate the cesta executable\n"); ce_arena_free(&arena); return 2; }
    self[length] = 0; o.self = self;
    if (o.artifact_cache) o.artifact_cache = resolve_cli_path(&arena,o.artifact_cache);
    const char *env_cache = getenv("CESTA_ARTIFACT_CACHE");
    if (env_cache && env_cache[0]) o.env_artifact_cache = resolve_cli_path(&arena,env_cache);
    if (directory && chdir(directory)) {
        fprintf(stderr,"cesta check: cannot enter %s: %s\n",directory,strerror(errno)); ce_arena_free(&arena); return 2;
    }
    bool standalone = !file_given && nwanted > 0 && after_dash;
    if (!standalone && !file_given && nwanted > 0) {
        standalone = true;
        for (size_t i = 0; i < nwanted; ++i) standalone &= is_source_arg(wanted[i]);
    }
    if (standalone) {
        if (!o.compiler) {
            const char *env_cc = getenv("CESTA_CC");
            o.compiler = (env_cc && *env_cc) ? env_cc : "cc";
        }
        int r = check_standalone_units(&arena,&o,json,wanted,nwanted,extra_flags,nextra);
        ce_arena_free(&arena); return r;
    }
    Project p = {.arena=&arena,.path=file};
    CeError error = {{0},0};
    if (!ce_read_file(&arena,file,&p.text,&error)) {
        fprintf(stderr,"cesta check: %s: %s\n",file,error.message); ce_arena_free(&arena); return 2;
    }
    int result = 0;
    if (!read_project(&p) || !project_graph(&p)) result = 2;
    if (!o.compiler) o.compiler = p.compiler;
    o.self_identity = tool_identity(&arena,o.self);
    o.compiler_identity = tool_identity(&arena,o.compiler);
    if (!result && !select_targets(&p,wanted,nwanted)) result = 2;
    if (!result) {
        char *diag_buf = NULL; size_t diag_len = 0; bool diag_written = false;
        FILE *json_diags = json ? open_memstream(&diag_buf,&diag_len) : NULL;
        CheckReport *reports = ce_alloc(&arena,(p.ntargets ? p.ntargets : 1)*sizeof(*reports));
        size_t nreports = 0;
        CeError lock_err = {{0},0};
        bool all_ok = verify_selected_packages(&p,&o,false,json,json_diags,&diag_written,NULL,NULL,&lock_err);
        if (!all_ok && !json && lock_err.message[0]) fprintf(stderr,"cesta check: %s\n",lock_err.message);
        for (size_t position = 0; all_ok && position < p.ntargets; ++position) {
            size_t k = p.order[position];
            if (!p.selected[k]) continue;
            if (!strcmp(p.targets[k].kind,"generator")) {
                if (build_generator(&p,&p.targets[k],&o)) { all_ok = false; break; }
                continue;
            }
            bool ok = check_target_records(&p,&p.targets[k],&o,json,false,true,json_diags,&diag_written,&reports[nreports]);
            all_ok &= ok;
            ++nreports;
        }
        if (json_diags) fclose(json_diags);
        if (json) {
            fputs("{\"format\":\"cesta.check.v1\",\"ok\":",stdout);
            fputs(all_ok ? "true" : "false",stdout);
            fputs(",\"targets\":[",stdout);
            for (size_t i = 0; i < nreports; ++i) {
                const CheckReport *r = &reports[i];
                if (i) fputc(',',stdout);
                fputs("{\"name\":",stdout); ce_json_cstr(stdout,r->name);
                fputs(",\"kind\":",stdout); ce_json_cstr(stdout,r->kind);
                fprintf(stdout,",\"ok\":%s,\"sources\":%zu,\"checked_units\":%zu,\"unannotated_sources\":%zu,"
                               "\"checked_calls\":%zu,\"unchecked\":%zu,\"native\":%zu,\"mismatches\":%zu,\"differing\":%zu}",
                        r->ok ? "true" : "false",r->sources,r->checked_units,r->unannotated_sources,
                        r->link.checked,r->link.unchecked,r->link.native,r->link.mismatches,r->link.differing);
            }
            fputs("],\"diagnostics\":[",stdout);
            if (diag_buf && diag_len) fwrite(diag_buf,1,diag_len,stdout);
            fputs("]}\n",stdout);
        }
        for (size_t i = 0; i < nreports; ++i) {
            words_free(&reports[i].records);
            words_free(&reports[i].unannotated);
        }
        free(diag_buf);
        result = all_ok ? 0 : 1;
    }
    free_project(&p);
    ce_arena_free(&arena);
    return result;
}

int ce_audit_command(int argc, char **argv) {
    CeArena arena = {0};
    Options o = {.jobs=1};
    const char *file = "cesta.project", *directory = NULL, *program = "program";
    bool file_given = false, json = false;
    char **wanted = ce_alloc(&arena,(size_t)argc*sizeof(*wanted)); size_t nwanted = 0;
    for (int i = 2; i < argc; ++i) {
        if (!strcmp(argv[i],"-C") && i+1 < argc) directory = argv[++i];
        else if (!strcmp(argv[i],"-f") && i+1 < argc) { file = argv[++i]; file_given = true; }
        else if (!strcmp(argv[i],"--cc") && i+1 < argc) o.compiler = argv[++i];
        else if (!strcmp(argv[i],"--program") && i+1 < argc) program = argv[++i];
        else if (!strcmp(argv[i],"-j") && i+1 < argc) o.jobs = (size_t)strtoul(argv[++i],NULL,10);
        else if (!strncmp(argv[i],"-j",2) && argv[i][2]) o.jobs = (size_t)strtoul(argv[i]+2,NULL,10);
        else if (!strcmp(argv[i],"-v")) o.verbose = true;
        else if (!strcmp(argv[i],"--json")) json = true;
        else if (!strcmp(argv[i],"--artifact-cache") && i+1 < argc) o.artifact_cache = argv[++i];
        else if (argv[i][0] == '-') {
            fprintf(stderr,"usage: cesta audit [-C DIR] [-f FILE] [--cc COMPILER] [-j N] [--json] [TARGET...]\n"
                           "       cesta audit [--program NAME] [--json] RECORD...\n");
            ce_arena_free(&arena); return 2;
        } else wanted[nwanted++] = argv[i];
    }
    if (!o.jobs) o.jobs = 1;
    if (directory && chdir(directory)) {
        fprintf(stderr,"cesta audit: cannot enter %s: %s\n",directory,strerror(errno)); ce_arena_free(&arena); return 2;
    }
    bool record_mode = !file_given && nwanted > 0;
    for (size_t i = 0; record_mode && i < nwanted; ++i) record_mode &= suffix_is(wanted[i],".contracts");
    if (record_mode) {
        CeLinkSummary summary = {0}; CeError err = {{0},0};
        bool ok = ce_link_audit(&arena,program,"program",wanted,nwanted,NULL,0,json,false,stdout,NULL,NULL,&summary,&err);
        if (!ok && !json && err.message[0]) fprintf(stderr,"cesta audit: %s\n",err.message);
        ce_arena_free(&arena);
        return ok ? 0 : 1;
    }
    char self[PATH_MAX]; ssize_t length = readlink("/proc/self/exe",self,sizeof self-1);
    if (length <= 0) { fprintf(stderr,"cesta audit: cannot locate the cesta executable\n"); ce_arena_free(&arena); return 2; }
    self[length] = 0; o.self = self;
    if (o.artifact_cache) o.artifact_cache = resolve_cli_path(&arena,o.artifact_cache);
    const char *env_cache = getenv("CESTA_ARTIFACT_CACHE");
    if (env_cache && env_cache[0]) o.env_artifact_cache = resolve_cli_path(&arena,env_cache);
    Project p = {.arena=&arena,.path=file};
    CeError error = {{0},0};
    if (!ce_read_file(&arena,file,&p.text,&error)) {
        fprintf(stderr,"cesta audit: %s: %s\n",file,error.message); ce_arena_free(&arena); return 2;
    }
    int result = 0;
    if (!read_project(&p) || !project_graph(&p)) result = 2;
    if (!o.compiler) o.compiler = p.compiler;
    o.self_identity = tool_identity(&arena,o.self);
    o.compiler_identity = tool_identity(&arena,o.compiler);
    if (!result && !select_targets(&p,wanted,nwanted)) result = 2;
    if (!result) {
        char *diag_buf = NULL; size_t diag_len = 0; bool diag_written = false;
        FILE *json_diags = json ? open_memstream(&diag_buf,&diag_len) : NULL;
        CheckReport *reports = ce_alloc(&arena,(p.ntargets ? p.ntargets : 1)*sizeof(*reports));
        size_t nreports = 0;
        CePackageLock *pkg_locks = NULL; size_t npkg_locks = 0; CeError lock_err = {{0},0};
        bool all_ok = verify_selected_packages(&p,&o,false,json,json_diags,&diag_written,&pkg_locks,&npkg_locks,&lock_err);
        if (!all_ok && !json && lock_err.message[0]) fprintf(stderr,"cesta audit: %s\n",lock_err.message);
        for (size_t position = 0; position < p.ntargets; ++position) {
            size_t k = p.order[position];
            if (!p.selected[k]) continue;
            if (!strcmp(p.targets[k].kind,"generator")) {
                if (build_generator(&p,&p.targets[k],&o)) { all_ok = false; break; }
                continue;
            }
            bool ok = check_target_records(&p,&p.targets[k],&o,json,true,false,json_diags,&diag_written,&reports[nreports]);
            all_ok &= ok;
            ++nreports;
        }
        bool any_exec = false;
        for (size_t i = 0; i < nreports; ++i) any_exec |= strcmp(reports[i].kind,"archive") != 0;
        char *targets_buf = NULL; size_t targets_len = 0;
        FILE *targets_out = json ? open_memstream(&targets_buf,&targets_len) : stdout;
        bool first_target = true;
        for (size_t i = 0; i < nreports; ++i) {
            CheckReport *r = &reports[i];
            if (any_exec && !strcmp(r->kind,"archive")) continue;
            if (json && !first_target) fputc(',',targets_out);
            first_target = false;
            CeLinkSummary summary = {0}; CeError link_err = {{0},0};
            bool audited = ce_link_audit(&arena,r->name,r->kind,r->records.items,r->records.len,
                                         r->unannotated.items,r->unannotated.len,
                                         json,true,targets_out,json_diags,&diag_written,&summary,&link_err);
            all_ok &= audited;
            if (!audited && !json && link_err.message[0])
                fprintf(stderr,"cesta audit: %s: %s\n",r->name,link_err.message);
        }
        if (json && targets_out) fclose(targets_out);
        if (json_diags) fclose(json_diags);
        if (json) {
            fputs("{\"format\":\"cesta.audit.v1\",\"ok\":",stdout);
            fputs(all_ok ? "true" : "false",stdout);
            fputs(",\"targets\":[",stdout);
            if (targets_buf && targets_len) fwrite(targets_buf,1,targets_len,stdout);
            fputs("],\"packages\":[",stdout);
            for (size_t i = 0; i < npkg_locks; ++i) {
                if (i) fputc(',',stdout);
                ce_lock_write_package_json(stdout,&pkg_locks[i]);
            }
            fputs("],\"diagnostics\":[",stdout);
            if (diag_buf && diag_len) fwrite(diag_buf,1,diag_len,stdout);
            fputs("]}\n",stdout);
        } else if (npkg_locks) {
            fprintf(stdout,"pinned packages (%zu):\n",npkg_locks);
            for (size_t i = 0; i < npkg_locks; ++i) {
                fprintf(stdout,"  %-18s abi=%s interface=%.12s abi-sha=%.12s",
                        pkg_locks[i].name,pkg_locks[i].abi,
                        pkg_locks[i].interface_sha256,pkg_locks[i].abi_sha256);
                if (pkg_locks[i].has_receipt) fprintf(stdout," receipt=%.12s",pkg_locks[i].receipt_sha256);
                fputc('\n',stdout);
            }
        }
        free(targets_buf); free(diag_buf);
        for (size_t i = 0; i < nreports; ++i) {
            words_free(&reports[i].records);
            words_free(&reports[i].unannotated);
        }
        result = all_ok ? 0 : 1;
    }
    free_project(&p);
    ce_arena_free(&arena);
    return result;
}

int ce_lock_command(int argc, char **argv) {
    CeArena arena = {0};
    Options o = {.jobs=1};
    const char *file = "cesta.project", *directory = NULL, *lock_override = NULL;
    bool check_only = false, json = false;
    for (int i = 2; i < argc; ++i) {
        if (!strcmp(argv[i],"-C") && i+1 < argc) directory = argv[++i];
        else if (!strcmp(argv[i],"-f") && i+1 < argc) file = argv[++i];
        else if (!strcmp(argv[i],"--cc") && i+1 < argc) o.compiler = argv[++i];
        else if (!strcmp(argv[i],"--lock") && i+1 < argc) lock_override = argv[++i];
        else if (!strcmp(argv[i],"--check")) check_only = true;
        else if (!strcmp(argv[i],"--json")) json = true;
        else {
            fprintf(stderr,"usage: cesta lock [--check] [-C DIR] [-f FILE] [--cc COMPILER] [--lock FILE] [--json]\n");
            ce_arena_free(&arena); return 2;
        }
    }
    if (directory && chdir(directory)) {
        fprintf(stderr,"cesta lock: cannot enter %s: %s\n",directory,strerror(errno)); ce_arena_free(&arena); return 2;
    }
    Project p = {.arena=&arena,.path=file};
    CeError error = {{0},0};
    if (!ce_read_file(&arena,file,&p.text,&error)) {
        fprintf(stderr,"cesta lock: %s: %s\n",file,error.message); ce_arena_free(&arena); return 2;
    }
    int result = 0;
    if (!read_project(&p)) result = 2;
    if (!o.compiler) o.compiler = p.compiler;
    const char *lock_path = lock_override ? lock_override : (p.lock_file ? p.lock_file : "cesta.lock");
    if (!result) {
        CePackageSpec *specs = ce_alloc(&arena,(p.npackages ? p.npackages : 1)*sizeof(*specs));
        CePackageLock *locks = ce_alloc(&arena,(p.npackages ? p.npackages : 1)*sizeof(*locks));
        for (size_t i = 0; i < p.npackages; ++i) specs[i] = package_spec(&p.packages[i]);
        char *diag_buf = NULL; size_t diag_len = 0; bool diag_written = false;
        FILE *json_diags = json ? open_memstream(&diag_buf,&diag_len) : NULL;
        bool ok = true;
        if (check_only) {
            ok = ce_lock_verify(&arena,lock_path,o.compiler,specs,p.npackages,
                                json ? json_diags : NULL,json ? &diag_written : NULL,locks,&error);
        } else {
            for (size_t i = 0; ok && i < p.npackages; ++i)
                ok = ce_lock_compute_package(&arena,o.compiler,&specs[i],&locks[i],&error);
            if (ok) ok = ce_lock_write(&arena,lock_path,locks,p.npackages,&error);
            if (!ok && json && json_diags) {
                if (diag_written) fputc(',',json_diags);
                diag_written = true;
                fputs("{\"severity\":\"error\",\"kind\":\"lock-error\",\"file\":",json_diags);
                ce_json_cstr(json_diags,lock_path);
                fputs(",\"message\":",json_diags); ce_json_cstr(json_diags,error.message);
                fputc('}',json_diags);
            }
        }
        if (json_diags) fclose(json_diags);
        if (json) {
            fputs("{\"format\":\"cesta.lock.v1\",\"ok\":",stdout);
            fputs(ok ? "true" : "false",stdout);
            fputs(",\"lock\":",stdout); ce_json_cstr(stdout,lock_path);
            fputs(",\"packages\":[",stdout);
            for (size_t i = 0; i < p.npackages && locks[i].name; ++i) {
                if (i) fputc(',',stdout);
                ce_lock_write_package_json(stdout,&locks[i]);
            }
            fputs("],\"diagnostics\":[",stdout);
            if (diag_buf && diag_len) fwrite(diag_buf,1,diag_len,stdout);
            fputs("]}\n",stdout);
        } else if (!ok) {
            if (error.message[0]) fprintf(stderr,"cesta lock: %s\n",error.message);
        } else {
            fprintf(stderr,"cesta lock: %s %zu package%s (%s)\n",
                    check_only ? "verified" : "pinned",
                    p.npackages,p.npackages == 1 ? "" : "s",lock_path);
        }
        free(diag_buf);
        result = ok ? 0 : 1;
    }
    free_project(&p);
    ce_arena_free(&arena);
    return result;
}

int ce_build_command(int argc, char **argv) {
    CeArena arena = {0};
    Options o = {.jobs=1};
    const char *file = "cesta.project", *directory = NULL, *export_directory = NULL;
    bool checked_hints = false, reader_warnings = false;
    char **wanted = ce_alloc(&arena,(size_t)argc*sizeof(*wanted)); size_t nwanted = 0;
    for (int i = 2; i < argc; ++i) {
        if (!strcmp(argv[i],"-C") && i+1 < argc) directory = argv[++i];
        else if (!strcmp(argv[i],"-f") && i+1 < argc) file = argv[++i];
        else if (!strcmp(argv[i],"--cc") && i+1 < argc) o.compiler = argv[++i];
        else if (!strcmp(argv[i],"-j") && i+1 < argc) o.jobs = (size_t)strtoul(argv[++i],NULL,10);
        else if (!strncmp(argv[i],"-j",2) && argv[i][2]) o.jobs = (size_t)strtoul(argv[i]+2,NULL,10);
        else if (!strcmp(argv[i],"-v")) o.verbose = true;
        else if (!strcmp(argv[i],"--checked-hints")) checked_hints = true;
        else if (!strcmp(argv[i],"--read-warnings")) reader_warnings = true;
        else if (!strcmp(argv[i],"--artifact-cache") && i+1 < argc) o.artifact_cache = argv[++i];
        else if (!strcmp(argv[i],"--export-c") && i+1 < argc) export_directory = argv[++i];
        else if (argv[i][0] == '-') {
            fprintf(stderr,"usage: cesta build [-C DIR] [-f FILE] [--cc COMPILER] [-j N] [-v] [--checked-hints] [--read-warnings] [--artifact-cache DIR] [--export-c DIR] [TARGET...]\n");
            ce_arena_free(&arena); return 2;
        } else wanted[nwanted++] = argv[i];
    }
    if (o.artifact_cache && !o.artifact_cache[0]) {
        fprintf(stderr,"cesta build: --artifact-cache cannot be empty\n");
        ce_arena_free(&arena); return 2;
    }
    if (!o.jobs) o.jobs = 1;
    char self[PATH_MAX]; ssize_t length = readlink("/proc/self/exe",self,sizeof self-1);
    if (length <= 0) { fprintf(stderr,"cesta build: cannot locate the cesta executable\n"); ce_arena_free(&arena); return 2; }
    self[length] = 0; o.self = self;
    if (o.artifact_cache) o.artifact_cache = resolve_cli_path(&arena,o.artifact_cache);
    const char *env_cache = getenv("CESTA_ARTIFACT_CACHE");
    if (env_cache && env_cache[0]) o.env_artifact_cache = resolve_cli_path(&arena,env_cache);
    if (directory && chdir(directory)) {
        fprintf(stderr,"cesta build: cannot enter %s: %s\n",directory,strerror(errno)); ce_arena_free(&arena); return 2;
    }
    Project p = {.arena=&arena,.path=file,.checked_hints=checked_hints,.read_warnings=reader_warnings};
    CeError error = {{0},0};
    if (!ce_read_file(&arena,file,&p.text,&error)) {
        fprintf(stderr,"cesta build: %s: %s\n",file,error.message); ce_arena_free(&arena); return 2;
    }
    int result = 0;
    if (!read_project(&p) || !project_graph(&p)) result = 2;
    if (!o.compiler) o.compiler = p.compiler;
    o.self_identity = tool_identity(&arena,o.self);
    o.compiler_identity = tool_identity(&arena,o.compiler);
    if (!result && !select_targets(&p,wanted,nwanted)) result = 2;
    if (!result) {
        CeError lock_err = {{0},0};
        if (!verify_selected_packages(&p,&o,false,false,NULL,NULL,NULL,NULL,&lock_err)) {
            if (lock_err.message[0]) fprintf(stderr,"cesta build: %s\n",lock_err.message);
            result = 1;
        }
    }
    if (!result && export_directory) {
        bool *needed = ce_alloc(&arena,p.ntargets*sizeof(*needed));
        for (size_t k = 0; k < p.ntargets; ++k)
            needed[k] = p.selected[k] && !strcmp(p.targets[k].kind,"generator");
        for (size_t position = p.ntargets; position > 0; --position) {
            size_t k = p.order[position-1];
            if (needed[k]) for (size_t j = 0; j < p.ntargets; ++j)
                if (p.edges[k*p.ntargets+j]) needed[j] = true;
        }
        for (size_t position = 0; !result && position < p.ntargets; ++position) {
            size_t k = p.order[position];
            if (needed[k] && build_target(&p,&p.targets[k],&o)) result = 1;
        }
        if (!result) result = export_targets(&p,&o,export_directory);
    }
    else for (size_t position = 0; !result && position < p.ntargets; ++position) {
        size_t k = p.order[position];
        if (p.selected[k] && build_target(&p,&p.targets[k],&o)) result = 1;
    }
    free_project(&p);
    ce_arena_free(&arena); return result;
}
