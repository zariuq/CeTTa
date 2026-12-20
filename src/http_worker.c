#define _GNU_SOURCE
#include "http_worker.h"
#include <stdlib.h>
#include <string.h>
#include <strings.h>

#ifndef CETTA_BUILD_HTTP_PROVIDER_CURL
#define CETTA_BUILD_HTTP_PROVIDER_CURL 0
#endif

CettaHttpWorkerLimits cetta_http_worker_default_limits(void) {
    return (CettaHttpWorkerLimits){64,8*1024*1024,32*1024*1024};
}

void cetta_http_result_free(CettaHttpResult *r) {
    if (!r) return;
    free(r->body);
    for (size_t i=0;i<r->header_count;++i) free(r->header_lines[i]);
    free(r->header_lines);
    memset(r,0,sizeof(*r));
}
void cetta_http_head_free(CettaHttpHead *head) {
    if (!head) return;
    for (size_t i=0;i<head->count;++i) free(head->lines[i]);
    free(head->lines); memset(head,0,sizeof(*head));
}

void cetta_http_read_free(CettaHttpRead *r) {
    if (r) { free(r->bytes); memset(r,0,sizeof(*r)); }
}

#if CETTA_BUILD_HTTP_PROVIDER_CURL
#include <curl/curl.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <pthread.h>
#include <signal.h>
#include <sys/random.h>
#include <time.h>
#include <unistd.h>

#if LIBCURL_VERSION_NUM < 0x075500
#error "HTTP worker requires libcurl 7.85 or newer with thread-safe initialization and asynchronous DNS"
#endif

typedef enum { QUEUED, PREPARING, RUNNING, OBSERVING, READY } JobState;
typedef struct Job {
    CettaHttpRequest request;
    CettaHttpResult result;
    JobState state;
    bool cancel, abandon;
    CettaHttpRecordMode record_mode;
    unsigned record_attempts;
    uint64_t retry_at;
    uint64_t started_at, first_byte_at, last_byte_at;
    size_t request_bytes, response_capacity;
    /* The body, owned as retained fragments, and the read callback's place. */
    CettaByteFragment **fragments;
    size_t fragment_count, body_size, read_fragment, read_offset;
    /* A saved response: the new file beside save_path being written, and
     * whether the response's status (read at its first body byte) makes it
     * the file's body. */
    int save_fd;
    char *save_temp;
    bool save_status_known, save_body;
    bool response_head_known;
    CURL *easy;
    curl_mime *mime;
    struct curl_slist *headers;
    struct Job *next;
    struct CettaHttpWorker *owner;
} Job;

/* submit's stack-owned reservation is visible only while holding the mutex. */
typedef struct Reservation {
    uint64_t id;
    struct Reservation *next;
} Reservation;

struct CettaHttpWorker {
    pthread_mutex_t mutex;
    pthread_cond_t changed;
    pthread_t thread;
    CURLM *multi;
    Job *jobs, *tail;
    Reservation *reservations;
    CettaHttpWorkerLimits limits;
    CettaHttpWorkerHooks hooks;
    size_t count, request_bytes, response_bytes, unacknowledged;
    uint64_t generation;
    int wakeup_fd;
    bool initialized, available, stopping;
};

static pthread_once_t curl_once=PTHREAD_ONCE_INIT;
static bool curl_ready;
static void init_curl(void) {
    if (curl_global_init(CURL_GLOBAL_DEFAULT)!=CURLE_OK) return;
    const curl_version_info_data *v=curl_version_info(CURLVERSION_NOW);
    curl_ready=v && (v->features&CURL_VERSION_THREADSAFE) && (v->features&CURL_VERSION_ASYNCHDNS);
}

static uint64_t milliseconds(void) {
    struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t);
    return (uint64_t)t.tv_sec*1000+(uint64_t)t.tv_nsec/1000000;
}

static void changed(CettaHttpWorker *w) {
    ++w->generation;
    pthread_cond_broadcast(&w->changed);
    if (w->wakeup_fd >= 0) { ssize_t ignored = write(w->wakeup_fd, "w", 1); (void)ignored; }
}

void cetta_http_worker_set_wakeup_fd(CettaHttpWorker *w, int descriptor) {
    if (!w) return;
    pthread_mutex_lock(&w->mutex);
    w->wakeup_fd = descriptor;
    changed(w);
    pthread_mutex_unlock(&w->mutex);
}

static void wake(CettaHttpWorker *w) {
    if (w->multi) (void)curl_multi_wakeup(w->multi);
}

static Job *find_job(CettaHttpWorker *w, uint64_t id) {
    for (Job *j=w->jobs;j;j=j->next) if (j->request.id==id) return j;
    return NULL;
}

/* Volatile stores also work on libc targets without explicit_bzero. */
static void wipe(const char *text) {
    if (!text) return;
    volatile char *p=(volatile char *)text;
    size_t n=strlen(text);
    while (n--) *p++=0;
}

static void free_job(Job *j) {
    /* URLs may hold bearer credentials; this covers our copy, not curl's. */
    wipe(j->request.url);
    free((char *)j->request.method); free((char *)j->request.url);
    free((char *)j->request.proxy); free((char *)j->request.ca_file);
    for (size_t i=0;i<j->request.header_count;++i) {
        volatile char *p=(volatile char *)j->request.headers[i];
        size_t n=strlen(j->request.headers[i]);
        while (n--) *p++=0;
        free((char *)j->request.headers[i]);
    }
    free((char **)j->request.headers);
    for (size_t i=0;i<j->fragment_count;++i) cetta_fragment_release(j->fragments[i]);
    free(j->fragments);
    if (j->request.parts) {
        for (size_t i=0;i<j->request.part_count;++i) {
            CettaHttpPart *p=(CettaHttpPart *)&j->request.parts[i];
            free((char *)p->name); free((void *)p->value); free((char *)p->path);
            free((char *)p->filename); free((char *)p->content_type);
        }
        free((CettaHttpPart *)j->request.parts);
    }
    if (j->save_fd>=0) close(j->save_fd);
    if (j->save_temp) { unlink(j->save_temp); free(j->save_temp); }
    free((char *)j->request.save_path);
    for (size_t i=0;i<j->request.save_guard_count;++i) {
        wipe(j->request.save_guards[i]); free((char *)j->request.save_guards[i]);
    }
    free((char **)j->request.save_guards);
    cetta_http_result_free(&j->result); free(j);
}

/* Caller holds mutex; no live curl handles may remain. */
static void retire(CettaHttpWorker *w, Job *j) {
    Job **link=&w->jobs, *previous=NULL;
    while (*link && *link!=j) { previous=*link; link=&(*link)->next; }
    if (!*link) abort();
    *link=j->next; if (w->tail==j) w->tail=previous; --w->count;
    w->request_bytes-=j->request_bytes;
    w->response_bytes-=j->response_capacity;
    free_job(j); changed(w);
}

/* A saved body's bytes go to its file, outside the mutex; a short or failed
 * write stops the transfer. */
static size_t save_bytes(Job *j, const char *data, size_t n) {
    CettaHttpWorker *w=j->owner;
    pthread_mutex_lock(&w->mutex);
    if (n>j->request.max_response_bytes-j->result.saved_bytes) {
        j->result.response_too_large=true;
        pthread_mutex_unlock(&w->mutex); return 0;
    }
    pthread_mutex_unlock(&w->mutex);
    for (size_t done=0;done<n;) {
        ssize_t wrote=write(j->save_fd,data+done,n-done);
        if (wrote<0 && errno==EINTR) continue;
        if (wrote<=0) {
            int error=wrote<0?errno:EIO;
            pthread_mutex_lock(&w->mutex);
            j->result.save_errno=error;
            pthread_mutex_unlock(&w->mutex); return 0;
        }
        done+=(size_t)wrote;
    }
    pthread_mutex_lock(&w->mutex);
    j->result.saved_bytes+=n;
    if (n) {
        j->last_byte_at=milliseconds();
        if (!j->first_byte_at) j->first_byte_at=j->last_byte_at;
        changed(w);
    }
    pthread_mutex_unlock(&w->mutex);
    return n;
}

static void collect_headers(CURL *easy, char ***lines_out, size_t *count_out);
static void publish_response_head(Job *j) {
    if (j->response_head_known) return;
    long status = 0;
    curl_easy_getinfo(j->easy, CURLINFO_RESPONSE_CODE, &status);
    /* Only the final successful response is useful before transport ends. */
    if (status < 200 || status >= 300) return;
    char **lines = NULL; size_t count = 0;
    collect_headers(j->easy, &lines, &count);
    pthread_mutex_lock(&j->owner->mutex);
    j->result.status = status;
    j->result.header_lines = lines; j->result.header_count = count;
    j->response_head_known = true;
    changed(j->owner);
    pthread_mutex_unlock(&j->owner->mutex);
}

static size_t receive(char *data, size_t size, size_t count, void *context) {
    Job *j=context; CettaHttpWorker *w=j->owner;
    publish_response_head(j);
    if (size && count>SIZE_MAX/size) return 0;
    size_t n=size*count;
    if (j->save_fd>=0) {
        /* The first body byte comes after the final response's headers;
         * redirects' bodies never reach this callback. */
        if (!j->save_status_known) {
            long status=0;
            curl_easy_getinfo(j->easy,CURLINFO_RESPONSE_CODE,&status);
            j->save_status_known=true;
            j->save_body=status>=200 && status<300;
        }
        if (j->save_body) return save_bytes(j,data,n);
    }
    pthread_mutex_lock(&w->mutex);
    if (n>j->request.max_response_bytes-j->result.body_size) {
        j->result.response_too_large=true;
        pthread_mutex_unlock(&w->mutex); return 0;
    }
    size_t needed=j->result.body_size+n+1;
    if (needed>j->response_capacity) {
        size_t capacity=j->response_capacity?j->response_capacity*2:256;
        if (capacity<needed) capacity=needed;
        if (capacity>j->request.max_response_bytes+1) capacity=j->request.max_response_bytes+1;
        size_t available=w->limits.response_bytes-w->response_bytes;
        if (capacity-j->response_capacity>available) capacity=j->response_capacity+available;
        size_t increment=capacity-j->response_capacity;
        if (capacity<needed) {
            j->result.response_budget_exceeded=true;
            pthread_mutex_unlock(&w->mutex); return 0;
        }
        unsigned char *body=realloc(j->result.body,capacity);
        if (!body) {
            j->result.allocation_failed=true;
            pthread_mutex_unlock(&w->mutex); return 0;
        }
        j->result.body=body; w->response_bytes+=increment; j->response_capacity=capacity;
    }
    if (n) memcpy(j->result.body+j->result.body_size,data,n);
    j->result.body_size+=n; j->result.body[j->result.body_size]=0;
    if (n) {
        j->last_byte_at=milliseconds();
        if (!j->first_byte_at) j->first_byte_at=j->last_byte_at;
        changed(w);
    }
    pthread_mutex_unlock(&w->mutex);
    return n;
}

/* Curl reads the body from its fragments in order, and seeks within them
 * when it must send the body again (a redirect, or a resend it may do on a
 * reused connection); no fragment is copied whole. */
static size_t send_body(char *buffer, size_t size, size_t count, void *context) {
    Job *j=context; size_t room=size*count, written=0;
    while (room && j->read_fragment<j->fragment_count) {
        const CettaByteFragment *f=j->fragments[j->read_fragment];
        size_t n=f->size-j->read_offset;
        if (!n) { ++j->read_fragment; j->read_offset=0; continue; }
        if (n>room) n=room;
        memcpy(buffer+written,f->bytes+j->read_offset,n);
        written+=n; room-=n; j->read_offset+=n;
    }
    return written;
}

static int seek_body(void *context, curl_off_t offset, int origin) {
    Job *j=context;
    if (origin!=SEEK_SET || offset<0 || (uint64_t)offset>j->body_size) return CURL_SEEKFUNC_CANTSEEK;
    size_t left=(size_t)offset; j->read_fragment=0;
    while (left && j->read_fragment<j->fragment_count) {
        size_t size=j->fragments[j->read_fragment]->size;
        if (left<size) break;
        left-=size; ++j->read_fragment;
    }
    j->read_offset=left;
    return CURL_SEEKFUNC_OK;
}

/* A new file beside the path for a saved body, created as any new file is
 * (mode 0666 less the umask, or the directory's default ACL), under a name
 * nobody else holds. */
static int open_save_file(const char *path, char **temp_out, int *fd_out) {
    const char *slash=strrchr(path,'/');
    size_t directory=slash?(size_t)(slash-path)+1u:0u;
    const char *base=path+directory;
    if (!*base) return EISDIR;
    size_t size=directory+strlen(base)+16u;
    char *temp=malloc(size);
    if (!temp) return ENOMEM;
    static const char alphabet[]=
        "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789";
    for (int attempt=0;attempt<100;++attempt) {
        unsigned char random[6];
        if (getrandom(random,sizeof(random),0)!=(ssize_t)sizeof(random)) {
            uint64_t now=milliseconds()+(uint64_t)attempt*2654435761u;
            memcpy(random,&now,sizeof(random));
        }
        char suffix[7];
        for (size_t i=0;i<6;++i) suffix[i]=alphabet[random[i]%(sizeof(alphabet)-1u)];
        suffix[6]=0;
        snprintf(temp,size,"%.*s.%s.%s",(int)directory,path,base,suffix);
        int fd=open(temp,O_RDWR|O_CREAT|O_EXCL|O_CLOEXEC|O_NOFOLLOW,0666);
        if (fd>=0) { *temp_out=temp; *fd_out=fd; return 0; }
        if (errno!=EEXIST) { int error=errno; free(temp); return error; }
    }
    free(temp);
    return EEXIST;
}

/* Whether the file holds one of the guard strings, scanned in blocks that
 * overlap by the longest guard less one byte.  A read that fails counts as
 * holding one. */
static bool save_holds_guard(int fd, const char *const *guards, size_t count) {
    size_t longest=0;
    for (size_t i=0;i<count;++i) if (strlen(guards[i])>longest) longest=strlen(guards[i]);
    if (!longest) return false;
    size_t keep=longest-1u, capacity=65536u+keep, held=0;
    char *buffer=malloc(capacity);
    if (!buffer) return true;
    off_t offset=0;
    for (;;) {
        ssize_t got=pread(fd,buffer+held,capacity-held,offset);
        if (got<0 && errno==EINTR) continue;
        if (got<0) { free(buffer); return true; }
        if (!got) break;
        offset+=got; held+=(size_t)got;
        for (size_t i=0;i<count;++i)
            if (*guards[i] && memmem(buffer,held,guards[i],strlen(guards[i]))) {
                free(buffer); return true;
            }
        if (held>keep) { memmove(buffer,buffer+held-keep,keep); held=keep; }
    }
    free(buffer); return false;
}

/* Whether a header line holds one of the guard strings. */
static bool lines_hold_guard(char *const *lines, size_t line_count,
                             const char *const *guards, size_t count) {
    for (size_t i=0;i<line_count;++i)
        for (size_t g=0;g<count;++g)
            if (*guards[g] && strstr(lines[i],guards[g])) return true;
    return false;
}

/* The saved body takes its path when the transfer completed with a 2xx
 * response and neither it nor the response's header fields hold a guard:
 * synced, closed and renamed over the path, whose directory is then
 * synced.  Otherwise the file is removed. */
static void commit_save(Job *j, bool complete, char *const *lines, size_t line_count,
                        bool *saved, bool *refused, int *error) {
    *saved=false; *refused=false; *error=0;
    bool keep=complete;
    if (keep && j->request.save_guard_count &&
        (lines_hold_guard(lines,line_count,j->request.save_guards,j->request.save_guard_count) ||
         save_holds_guard(j->save_fd,j->request.save_guards,j->request.save_guard_count))) {
        *refused=true; keep=false;
    }
    if (keep && fsync(j->save_fd)) { *error=errno; keep=false; }
    if (close(j->save_fd) && keep) { *error=errno; keep=false; }
    j->save_fd=-1;
    if (keep && rename(j->save_temp,j->request.save_path)) { *error=errno; keep=false; }
    if (!keep) unlink(j->save_temp);
    else {
        const char *slash=strrchr(j->request.save_path,'/');
        char *directory=slash?strndup(j->request.save_path,
            (size_t)(slash-j->request.save_path)+1u):strdup(".");
        int fd=directory?open(directory,O_RDONLY|O_DIRECTORY|O_CLOEXEC):-1;
        if (fd>=0) { (void)fsync(fd); close(fd); }
        free(directory);
        *saved=true;
    }
    free(j->save_temp); j->save_temp=NULL;
}

/* The final response's header fields, "Name: value" each, at most
 * CETTA_HTTP_RESPONSE_HEADERS_MAX of them. */
static void collect_headers(CURL *easy, char ***lines_out, size_t *count_out) {
    *lines_out=NULL; *count_out=0;
    char **lines=NULL; size_t count=0;
    struct curl_header *previous=NULL, *header;
    while (count<CETTA_HTTP_RESPONSE_HEADERS_MAX &&
           (header=curl_easy_nextheader(easy,CURLH_HEADER,-1,previous))) {
        previous=header;
        size_t size=strlen(header->name)+strlen(header->value)+3u;
        char *line=malloc(size);
        char **grown=line?realloc(lines,(count+1u)*sizeof(*lines)):NULL;
        if (!grown) { free(line); break; }
        lines=grown;
        snprintf(line,size,"%s: %s",header->name,header->value);
        lines[count++]=line;
    }
    *lines_out=lines; *count_out=count;
}

/* These functions execute only on the owner thread. */
static CURLcode configure(Job *j) {
    j->easy=curl_easy_init();
    if (!j->easy) return CURLE_OUT_OF_MEMORY;
    for (size_t i=0;i<j->request.header_count;++i) {
        struct curl_slist *next=curl_slist_append(j->headers,j->request.headers[i]);
        if (!next) return CURLE_OUT_OF_MEMORY;
        j->headers=next;
    }
#define SET(option, value) do { CURLcode c=curl_easy_setopt(j->easy,option,value); if (c!=CURLE_OK) return c; } while (0)
    SET(CURLOPT_URL,j->request.url);
    SET(CURLOPT_WRITEFUNCTION,receive); SET(CURLOPT_WRITEDATA,j); SET(CURLOPT_PRIVATE,j);
    SET(CURLOPT_NOSIGNAL,1L); SET(CURLOPT_FOLLOWLOCATION,j->request.follow_redirects?1L:0L);
    SET(CURLOPT_MAXREDIRS,8L);
    /* Curl may silently resend even a POST after a dead reused connection.
     * Opt into pooling only when repeating the operation is explicitly safe. */
    SET(CURLOPT_FRESH_CONNECT,j->request.idempotent?0L:1L);
    SET(CURLOPT_FORBID_REUSE,j->request.idempotent?0L:1L);
    /* A request that times out on a shared HTTP/2 connection leaves it in the
     * pool, and one that has gone silent would carry every repetition. Over
     * HTTP/1.1 curl closes it, and the next request opens another. */
    if (j->request.idempotent) SET(CURLOPT_HTTP_VERSION,(long)CURL_HTTP_VERSION_1_1);
    if (j->request.proxy) SET(CURLOPT_PROXY,j->request.proxy);
    if (j->request.ca_file) SET(CURLOPT_CAINFO,j->request.ca_file);
    SET(CURLOPT_PROTOCOLS_STR,"http,https"); SET(CURLOPT_REDIR_PROTOCOLS_STR,"http,https");
    SET(CURLOPT_ACCEPT_ENCODING,"");
    if (j->request.timeout_ms) {
        SET(CURLOPT_TIMEOUT_MS,(long)j->request.timeout_ms);
    }
    uint32_t connect=j->request.connect_timeout_ms?j->request.connect_timeout_ms:j->request.timeout_ms;
    if (connect) SET(CURLOPT_CONNECTTIMEOUT_MS,(long)connect);
    if (j->headers) SET(CURLOPT_HTTPHEADER,j->headers);
    if (j->request.part_count) {
        j->mime=curl_mime_init(j->easy);
        if (!j->mime) return CURLE_OUT_OF_MEMORY;
        for (size_t i=0;i<j->request.part_count;++i) {
            const CettaHttpPart *p=&j->request.parts[i];
            curl_mimepart *part=curl_mime_addpart(j->mime);
            if (!part) return CURLE_OUT_OF_MEMORY;
            CURLcode c=curl_mime_name(part,p->name);
            if (c==CURLE_OK)
                c=p->path?curl_mime_filedata(part,p->path)
                         :curl_mime_data(part,p->value?p->value:"",p->value_size);
            if (c==CURLE_OK && p->filename) c=curl_mime_filename(part,p->filename);
            if (c==CURLE_OK && p->content_type) c=curl_mime_type(part,p->content_type);
            if (c!=CURLE_OK) return c;
        }
        SET(CURLOPT_MIMEPOST,j->mime);
        if (strcmp(j->request.method,"POST")) SET(CURLOPT_CUSTOMREQUEST,j->request.method);
    } else if (!strcmp(j->request.method,"GET")) SET(CURLOPT_HTTPGET,1L);
    else {
        SET(CURLOPT_CUSTOMREQUEST,j->request.method);
        j->read_fragment=0; j->read_offset=0;
        SET(CURLOPT_POST,1L);
        SET(CURLOPT_READFUNCTION,send_body); SET(CURLOPT_READDATA,j);
        SET(CURLOPT_SEEKFUNCTION,seek_body); SET(CURLOPT_SEEKDATA,j);
        SET(CURLOPT_POSTFIELDSIZE_LARGE,(curl_off_t)j->body_size);
    }
#undef SET
    if (j->request.save_path) {
        int error=open_save_file(j->request.save_path,&j->save_temp,&j->save_fd);
        if (error) { j->result.save_errno=error; return CURLE_WRITE_ERROR; }
    }
    return CURLE_OK;
}

static void clear_easy(CettaHttpWorker *w, Job *j, bool added) {
    if (j->easy) {
        if (added) curl_multi_remove_handle(w->multi,j->easy);
        curl_easy_cleanup(j->easy); j->easy=NULL;
    }
    curl_mime_free(j->mime); j->mime=NULL;
    curl_slist_free_all(j->headers); j->headers=NULL;
}

static void finish(CettaHttpWorker *w, Job *j, CURLcode code, bool cancelled) {
    long response=0, request_size=0;
    curl_off_t retry_after=-1;
    bool known=false;
    char **lines=NULL; size_t line_count=0;
    if (j->easy) {
        curl_easy_getinfo(j->easy,CURLINFO_RESPONSE_CODE,&response);
        struct curl_header *retry_header=NULL;
        if (curl_easy_header(j->easy,"Retry-After",0,CURLH_HEADER,-1,&retry_header)==CURLHE_OK)
            curl_easy_getinfo(j->easy,CURLINFO_RETRY_AFTER,&retry_after);
        known=curl_easy_getinfo(j->easy,CURLINFO_REQUEST_SIZE,&request_size)==CURLE_OK && request_size>=0;
        collect_headers(j->easy,&lines,&line_count);
    }
    clear_easy(w,j,j->result.started);
    bool saved=false, refused=false; int save_error=0;
    if (j->save_fd>=0)
        commit_save(j,code==CURLE_OK && !cancelled && response>=200 && response<300,
                    lines,line_count,&saved,&refused,&save_error);
    pthread_mutex_lock(&w->mutex);
    for (size_t i=0;i<j->result.header_count;++i) free(j->result.header_lines[i]);
    free(j->result.header_lines);
    j->result.header_lines=lines; j->result.header_count=line_count;
    j->response_head_known = true;
    j->result.saved=saved; j->result.save_refused=refused;
    if (save_error) j->result.save_errno=save_error;
    j->result.transport_code=code; j->result.status=response; j->result.cancelled=cancelled;
    j->result.retry_after=(int64_t)retry_after;
    j->result.request_size_known=known; j->result.request_size=request_size;
    j->state=OBSERVING; j->retry_at=0;
    pthread_mutex_unlock(&w->mutex);
}

static bool persistence_pending(CettaHttpWorker *w) {
    if (w->hooks.observe)
        for (Job *j=w->jobs;j;j=j->next) if (j->state==OBSERVING) return true;
    return false;
}

static void process_observations(CettaHttpWorker *w, bool final) {
    /* Only the owner changes OBSERVING jobs. Pollers can remove READY jobs,
     * so select afresh under the mutex after every unlocked callback. */
    for (;;) {
        pthread_mutex_lock(&w->mutex);
        Job *j=NULL; uint64_t now=milliseconds();
        for (Job *p=w->jobs;p;p=p->next)
            if (p->state==OBSERVING && (final || p->retry_at<=now)) { j=p; break; }
        if (!j) { pthread_mutex_unlock(&w->mutex); return; }
        pthread_mutex_unlock(&w->mutex);
        CettaHttpResult minimal=j->result;
        minimal.body=NULL; minimal.body_size=0;
        CettaHttpRecord recorded=w->hooks.observe
            ? w->hooks.observe(w->hooks.context,
                j->record_mode==HTTP_RECORD_FULL?&j->result:&minimal,j->record_mode)
            : HTTP_RECORD_RETRY;
        pthread_mutex_lock(&w->mutex);
        bool stalled=false;
        if (recorded==HTTP_RECORD_ACK || j->abandon) retire(w,j);
        else if (w->hooks.observe) {
            if (recorded==HTTP_RECORD_USE_MINIMAL && j->record_mode==HTTP_RECORD_FULL) {
                j->record_mode=HTTP_RECORD_MINIMAL; j->record_attempts=0; j->retry_at=0;
            } else if (final) { ++w->unacknowledged; retire(w,j); }
            else if (++j->record_attempts>=w->hooks.record_attempts) {
                j->retry_at=UINT64_MAX; stalled=true; changed(w);
            } else {
                unsigned shift=j->record_attempts-1;
                j->retry_at=milliseconds()+(shift<4?(100u<<shift):1000u);
            }
        } else { j->state=READY; changed(w); }
        uint64_t stalled_id=stalled?j->request.id:0;
        CettaHttpRecordMode stalled_mode=stalled?j->record_mode:HTTP_RECORD_FULL;
        unsigned attempts=stalled?j->record_attempts:0;
        pthread_mutex_unlock(&w->mutex);
        if (stalled) w->hooks.recording_stalled(w->hooks.context,stalled_id,stalled_mode,attempts);
    }
}

static void process_jobs(CettaHttpWorker *w) {
    for (;;) {
        pthread_mutex_lock(&w->mutex);
        Job *j=NULL; uint64_t now=milliseconds();
        bool blocked=persistence_pending(w);
        for (Job *p=w->jobs;p;p=p->next) {
            if ((p->state==QUEUED && (p->cancel || (!blocked && p->retry_at<=now))) ||
                (p->state==RUNNING && p->cancel)) { j=p; break; }
        }
        if (!j || w->stopping) { pthread_mutex_unlock(&w->mutex); return; }
        bool cancel=j->cancel, running=j->state==RUNNING;
        j->state=PREPARING;
        pthread_mutex_unlock(&w->mutex);
        if (cancel) { finish(w,j,CURLE_ABORTED_BY_CALLBACK,true); continue; }
        if (running) abort();
        CettaHttpPrepare prepare=w->hooks.prepare
            ? w->hooks.prepare(w->hooks.context,j->request.id) : HTTP_PREPARE_READY;
        pthread_mutex_lock(&w->mutex);
        cancel=j->cancel || w->stopping;
        pthread_mutex_unlock(&w->mutex);
        if (cancel || (prepare!=HTTP_PREPARE_READY && prepare!=HTTP_PREPARE_DEFER)) {
            finish(w,j,CURLE_ABORTED_BY_CALLBACK,true); continue;
        }
        if (prepare==HTTP_PREPARE_DEFER) {
            pthread_mutex_lock(&w->mutex);
            j->state=QUEUED; j->retry_at=milliseconds()+100;
            pthread_mutex_unlock(&w->mutex); continue;
        }
        CURLcode code=configure(j);
        /* Serialize the last cancellation check and start admission. No
         * networking occurs until this owner later calls multi_perform. */
        pthread_mutex_lock(&w->mutex);
        cancel=j->cancel || w->stopping;
        if (!cancel && code==CURLE_OK && curl_multi_add_handle(w->multi,j->easy)!=CURLM_OK)
            code=CURLE_FAILED_INIT;
        if (!cancel && code==CURLE_OK) {
            j->result.started=true; j->state=RUNNING; j->started_at=milliseconds();
        }
        pthread_mutex_unlock(&w->mutex);
        if (cancel || code!=CURLE_OK) finish(w,j,cancel?CURLE_ABORTED_BY_CALLBACK:code,cancel);
    }
}

static void *owner(void *context) {
    CettaHttpWorker *w=context;
    sigset_t blocked; sigemptyset(&blocked); sigaddset(&blocked,SIGPIPE);
    pthread_sigmask(SIG_BLOCK,&blocked,NULL);
    CURLM *multi=curl_ready?curl_multi_init():NULL;
    pthread_mutex_lock(&w->mutex);
    w->multi=multi; w->available=multi!=NULL; w->initialized=true;
    pthread_cond_broadcast(&w->changed);
    pthread_mutex_unlock(&w->mutex);
    if (!multi) return NULL;
    for (;;) {
        process_observations(w,false);
        process_jobs(w);
        pthread_mutex_lock(&w->mutex); bool stop=w->stopping; pthread_mutex_unlock(&w->mutex);
        if (stop) break;
        int active;
        CURLMcode rc=curl_multi_perform(multi,&active);
        if (rc!=CURLM_OK) {
            /* Fail running handles into observations instead of spinning. */
            for (;;) {
                pthread_mutex_lock(&w->mutex);
                Job *j=w->jobs; while (j && j->state!=RUNNING) j=j->next;
                pthread_mutex_unlock(&w->mutex);
                if (!j) break;
                finish(w,j,CURLE_RECV_ERROR,false);
            }
        }
        int remaining; CURLMsg *message;
        while ((message=curl_multi_info_read(multi,&remaining))) {
            if (message->msg!=CURLMSG_DONE) continue;
            Job *j=NULL;
            curl_easy_getinfo(message->easy_handle,CURLINFO_PRIVATE,&j);
            if (j) finish(w,j,message->data.result,false);
        }
        /* A low-speed average is not an idle clock and can expire during
         * silent reasoning. First-byte and post-start silence are separate. */
        for (;;) {
            pthread_mutex_lock(&w->mutex);
            uint64_t now=milliseconds(); Job *expired=NULL;
            for (Job *j=w->jobs;j;j=j->next) if (j->state==RUNNING &&
                ((!j->first_byte_at && j->request.first_byte_timeout_ms &&
                  now-j->started_at>=j->request.first_byte_timeout_ms) ||
                 (j->first_byte_at && j->request.idle_timeout_ms &&
                  now-j->last_byte_at>=j->request.idle_timeout_ms))) { expired=j; break; }
            pthread_mutex_unlock(&w->mutex);
            if (!expired) break;
            finish(w,expired,CURLE_OPERATION_TIMEDOUT,false);
        }
        process_observations(w,false);
        pthread_mutex_lock(&w->mutex);
        bool retry=false, blocked=persistence_pending(w);
        for (Job *j=w->jobs;j;j=j->next)
            if ((j->state==QUEUED && !blocked) ||
                (j->state==OBSERVING && j->retry_at!=UINT64_MAX) ||
                (j->state==RUNNING && (j->request.first_byte_timeout_ms ||
                                      j->request.idle_timeout_ms))) { retry=true; break; }
        pthread_mutex_unlock(&w->mutex);
        int events;
        if (curl_multi_poll(multi,NULL,0,retry?100:10000,&events)!=CURLM_OK) {
            /* A broken polling backend must not spin or keep accepting work. */
            pthread_mutex_lock(&w->mutex); w->stopping=true; changed(w); pthread_mutex_unlock(&w->mutex);
        }
    }
    for (;;) {
        pthread_mutex_lock(&w->mutex);
        Job *j=w->jobs;
        while (j && (j->state==READY || j->state==OBSERVING)) j=j->next;
        pthread_mutex_unlock(&w->mutex);
        if (!j) break;
        finish(w,j,CURLE_ABORTED_BY_CALLBACK,true);
    }
    process_observations(w,true);
    pthread_mutex_lock(&w->mutex); w->multi=NULL; changed(w); pthread_mutex_unlock(&w->mutex);
    curl_multi_cleanup(multi);
    return NULL;
}

CettaHttpWorkerStatus cetta_http_worker_new(const CettaHttpWorkerLimits *limits,
        const CettaHttpWorkerHooks *hooks, CettaHttpWorker **out) {
    if (!out) return HTTP_WORKER_INVALID;
    *out=NULL;
    CettaHttpWorkerLimits l=limits?*limits:cetta_http_worker_default_limits();
    if (!l.jobs || l.jobs>65536 || !l.request_bytes || !l.response_bytes ||
        l.request_bytes>INT_MAX || l.response_bytes>INT_MAX ||
        (hooks && (!hooks->prepare || !hooks->observe || !hooks->recording_stalled ||
                   hooks->record_attempts>1000))) return HTTP_WORKER_INVALID;
    CettaHttpWorker *w=calloc(1,sizeof(*w));
    if (!w) return HTTP_WORKER_NOMEM;
    w->wakeup_fd = -1;
    w->limits=l; if (hooks) w->hooks=*hooks;
    if (!w->hooks.record_attempts) w->hooks.record_attempts=5;
    if (pthread_mutex_init(&w->mutex,NULL)) { free(w); return HTTP_WORKER_NOMEM; }
    pthread_condattr_t attr;
    if (pthread_condattr_init(&attr)) { pthread_mutex_destroy(&w->mutex); free(w); return HTTP_WORKER_NOMEM; }
    int rc=pthread_condattr_setclock(&attr,CLOCK_MONOTONIC);
    if (!rc) rc=pthread_cond_init(&w->changed,&attr);
    pthread_condattr_destroy(&attr);
    if (rc) { pthread_mutex_destroy(&w->mutex); free(w); return HTTP_WORKER_UNAVAILABLE; }
    pthread_once(&curl_once,init_curl);
    if (pthread_create(&w->thread,NULL,owner,w)) {
        pthread_cond_destroy(&w->changed); pthread_mutex_destroy(&w->mutex); free(w);
        return HTTP_WORKER_UNAVAILABLE;
    }
    pthread_mutex_lock(&w->mutex);
    while (!w->initialized) pthread_cond_wait(&w->changed,&w->mutex);
    bool available=w->available; pthread_mutex_unlock(&w->mutex);
    if (!available) { cetta_http_worker_free(w); return HTTP_WORKER_UNAVAILABLE; }
    *out=w; return HTTP_WORKER_OK;
}

/* A body's size, or SIZE_MAX when its fragments are not a valid body. */
static size_t body_bytes(const CettaHttpRequest *r) {
    if (!r->body_fragment_count) return r->body_fragments ? SIZE_MAX : r->body_size;
    if (!r->body_fragments || r->body || r->body_size ||
        r->body_fragment_count>CETTA_HTTP_BODY_FRAGMENTS_MAX) return SIZE_MAX;
    size_t total=0;
    for (size_t i=0;i<r->body_fragment_count;++i) {
        const CettaByteFragment *f=r->body_fragments[i];
        if (!f || f->size>INT_MAX-total) return SIZE_MAX;
        total+=f->size;
    }
    return total;
}

/* A text field of a part or a saved request: present when required, at most
 * `limit` bytes, and free of line breaks where it reaches a header. */
static bool text_ok(const char *text, size_t limit, bool required, bool header) {
    if (!text) return !required;
    size_t n=strnlen(text,limit+1u);
    return n<=limit && (n || !required) && (!header || !strpbrk(text,"\r\n"));
}

/* The bytes of a request's parts, save path and guards, or SIZE_MAX when
 * they are not valid. */
static size_t file_bytes(const CettaHttpRequest *r) {
    size_t total=0;
    if (r->part_count) {
        if (!r->parts || r->part_count>CETTA_HTTP_PARTS_MAX) return SIZE_MAX;
        for (size_t i=0;i<r->part_count;++i) {
            const CettaHttpPart *p=&r->parts[i];
            if (!text_ok(p->name,1024,true,true) || !text_ok(p->filename,1024,false,true) ||
                !text_ok(p->content_type,1024,false,true) ||
                (p->path ? !text_ok(p->path,4096,true,false) || p->value || p->value_size
                         : p->value_size && !p->value) ||
                p->value_size>INT_MAX-total) return SIZE_MAX;
            total+=sizeof(*p)+p->value_size+4u+strlen(p->name)+
                (p->path?strlen(p->path):0)+(p->filename?strlen(p->filename):0)+
                (p->content_type?strlen(p->content_type):0);
        }
    } else if (r->parts) return SIZE_MAX;
    if (!text_ok(r->save_path,4096,false,false) || (r->save_path && !*r->save_path) ||
        r->save_guard_count>16 || (r->save_guard_count && (!r->save_guards || !r->save_path)))
        return SIZE_MAX;
    if (r->save_path) total+=strlen(r->save_path)+1u;
    for (size_t i=0;i<r->save_guard_count;++i) {
        if (!text_ok(r->save_guards[i],8192,true,false)) return SIZE_MAX;
        total+=strlen(r->save_guards[i])+1u+sizeof(char *);
    }
    return total;
}

static CettaHttpWorkerStatus measure_request(const CettaHttpRequest *r, size_t *bytes) {
    size_t body_size=r?body_bytes(r):SIZE_MAX;
    size_t extra=r?file_bytes(r):SIZE_MAX;
    if (extra==SIZE_MAX || (r->part_count && (body_size || r->body_fragments))) return HTTP_WORKER_INVALID;
    if (!r || !r->id || !r->method || !*r->method || !r->url || body_size>INT_MAX ||
        (strncasecmp(r->url,"http://",7) && strncasecmp(r->url,"https://",8)) ||
        r->header_count>256 || (r->header_count && !r->headers) ||
        (r->body_size && !r->body) || r->max_response_bytes>=INT_MAX ||
        r->timeout_ms>INT_MAX || r->connect_timeout_ms>INT_MAX ||
        r->first_byte_timeout_ms>INT_MAX || r->idle_timeout_ms>INT_MAX ||
        r->body_size>INT_MAX) return HTTP_WORKER_INVALID;
    size_t method_size=strnlen(r->method,32), url_size=strnlen(r->url,8193);
    if (method_size>31 || url_size>8192) return HTTP_WORKER_INVALID;
    for (size_t i=0;i<method_size;++i) {
        unsigned char c=(unsigned char)r->method[i];
        if (c<=32 || c>=127 || strchr("()<>@,;:\\\"/[]?={}",c)) return HTTP_WORKER_INVALID;
    }
    size_t total=sizeof(Job)+extra+(r->header_count+1)*sizeof(char *)+method_size+url_size+body_size+3+
        (r->body_fragment_count?r->body_fragment_count:1)*(sizeof(CettaByteFragment *)+sizeof(CettaByteFragment));
    const char *options[]={r->proxy,r->ca_file};
    for (size_t i=0;i<2;++i) if (options[i]) {
        size_t n=strnlen(options[i],4097);
        if (n>4096 || strpbrk(options[i],"\r\n")) return HTTP_WORKER_INVALID;
        total+=n+1;
    }
    for (size_t i=0;i<r->header_count;++i) {
        const char *h=r->headers[i];
        size_t n=h?strnlen(h,8193):0u;
        /* "Name: value", or "Name;" for an empty value. */
        if (!n || n>8192 || (!strchr(h,':') && h[n-1u]!=';') || strpbrk(h,"\r\n")) return HTTP_WORKER_INVALID;
        total+=strlen(h)+1;
    }
    *bytes=total; return HTTP_WORKER_OK;
}

static CettaHttpWorkerStatus clone_request(const CettaHttpRequest *r, size_t bytes, Job **out) {
    *out=NULL;
    Job *j=calloc(1,sizeof(*j));
    if (!j) return HTTP_WORKER_NOMEM;
    j->request=*r; j->request.method=strdup(r->method); j->request.url=strdup(r->url);
    j->request.body=NULL; j->request.body_size=0;
    j->request.body_fragments=NULL; j->request.body_fragment_count=0;
    /* Owned below, once every field free_job reads is the job's own. */
    j->save_fd=-1;
    j->request.parts=NULL; j->request.part_count=0;
    j->request.save_path=NULL; j->request.save_guards=NULL; j->request.save_guard_count=0;
    j->request.proxy=r->proxy?strdup(r->proxy):NULL;
    j->request.ca_file=r->ca_file?strdup(r->ca_file):NULL;
    char **headers=calloc(r->header_count+1,sizeof(*headers)); j->request.headers=(const char *const *)headers;
    j->request.header_count=0;
    size_t count=r->body_fragment_count?r->body_fragment_count:1;
    j->fragments=calloc(count,sizeof(*j->fragments));
    if (j->fragments) j->fragment_count=count;
    if (!j->request.method || !j->request.url || !headers || !j->fragments ||
        (r->proxy && !j->request.proxy) || (r->ca_file && !j->request.ca_file)) {
        free_job(j); return HTTP_WORKER_NOMEM;
    }
    if (r->body_fragment_count)
        for (size_t i=0;i<count;++i) {
            j->fragments[i]=cetta_fragment_retain(r->body_fragments[i]);
            j->body_size+=j->fragments[i]->size;
        }
    else if (!(j->fragments[0]=cetta_fragment_copy(r->body,r->body_size))) {
        free_job(j); return HTTP_WORKER_NOMEM;
    } else j->body_size=r->body_size;
    for (size_t i=0;i<r->header_count;++i) {
        headers[i]=strdup(r->headers[i]);
        if (!headers[i]) { free_job(j); return HTTP_WORKER_NOMEM; }
        ++j->request.header_count;
    }
    if (r->part_count) {
        CettaHttpPart *parts=calloc(r->part_count,sizeof(*parts));
        j->request.parts=parts;
        if (!parts) { free_job(j); return HTTP_WORKER_NOMEM; }
        j->request.part_count=r->part_count;
        for (size_t i=0;i<r->part_count;++i) {
            const CettaHttpPart *from=&r->parts[i];
            CettaHttpPart *to=&parts[i];
            to->name=strdup(from->name);
            to->path=from->path?strdup(from->path):NULL;
            to->filename=from->filename?strdup(from->filename):NULL;
            to->content_type=from->content_type?strdup(from->content_type):NULL;
            to->value_size=from->value_size;
            if (from->value_size) {
                void *value=malloc(from->value_size);
                if (value) memcpy(value,from->value,from->value_size);
                to->value=value;
            }
            if (!to->name || (from->path && !to->path) || (from->filename && !to->filename) ||
                (from->content_type && !to->content_type) || (from->value_size && !to->value)) {
                free_job(j); return HTTP_WORKER_NOMEM;
            }
        }
    }
    if (r->save_path && !(j->request.save_path=strdup(r->save_path))) {
        free_job(j); return HTTP_WORKER_NOMEM;
    }
    if (r->save_guard_count) {
        char **guards=calloc(r->save_guard_count,sizeof(*guards));
        j->request.save_guards=(const char *const *)guards;
        if (!guards) { free_job(j); return HTTP_WORKER_NOMEM; }
        for (size_t i=0;i<r->save_guard_count;++i) {
            if (!(guards[i]=strdup(r->save_guards[i]))) { free_job(j); return HTTP_WORKER_NOMEM; }
            j->request.save_guard_count=i+1u;
        }
    }
    j->result.id=r->id; j->request_bytes=bytes;
    *out=j; return HTTP_WORKER_OK;
}

CettaHttpWorkerStatus cetta_http_worker_submit(CettaHttpWorker *w, const CettaHttpRequest *request) {
    if (!w) return HTTP_WORKER_INVALID;
    Job *j=NULL; size_t bytes=0;
    CettaHttpWorkerStatus status=measure_request(request,&bytes);
    if (status!=HTTP_WORKER_OK) return status;
    pthread_mutex_lock(&w->mutex);
    bool reserved=false;
    for (Reservation *r=w->reservations;r;r=r->next)
        if (r->id==request->id) { reserved=true; break; }
    if (w->stopping) status=HTTP_WORKER_CLOSED;
    else if (reserved || find_job(w,request->id)) status=HTTP_WORKER_DUPLICATE;
    else if (w->count>=w->limits.jobs || bytes>w->limits.request_bytes-w->request_bytes)
        status=HTTP_WORKER_FULL;
    if (status!=HTTP_WORKER_OK) { pthread_mutex_unlock(&w->mutex); return status; }
    Reservation reservation={request->id,w->reservations}; w->reservations=&reservation;
    ++w->count; w->request_bytes+=bytes;
    pthread_mutex_unlock(&w->mutex);
    /* Reserve bounds and identity before copying; do not block receive on a
     * potentially large allocation/copy. free excludes concurrent API users. */
    status=clone_request(request,bytes,&j);
    pthread_mutex_lock(&w->mutex);
    Reservation **link=&w->reservations;
    while (*link!=&reservation) link=&(*link)->next;
    *link=reservation.next;
    if (w->stopping) status=HTTP_WORKER_CLOSED;
    if (status==HTTP_WORKER_OK) {
        j->owner=w;
        if (w->tail) w->tail->next=j; else w->jobs=j;
        w->tail=j;
        wake(w);
    } else { --w->count; w->request_bytes-=bytes; if (j) free_job(j); changed(w); }
    pthread_mutex_unlock(&w->mutex);
    return status;
}

bool cetta_http_worker_abandon(CettaHttpWorker *w, uint64_t id) {
    if (!w) return false;
    pthread_mutex_lock(&w->mutex);
    Job *j=find_job(w,id);
    bool accepted=j && !w->hooks.observe;
    if (accepted) {
        j->cancel=true; j->abandon=true;
        if (j->state==READY) retire(w,j);
        wake(w);
    }
    pthread_mutex_unlock(&w->mutex); return accepted;
}

CettaHttpCancel cetta_http_worker_cancel(CettaHttpWorker *w,uint64_t id) {
    if (!w) return HTTP_CANCEL_UNKNOWN;
    pthread_mutex_lock(&w->mutex);
    Job *j=find_job(w,id);
    CettaHttpCancel result=HTTP_CANCEL_UNKNOWN;
    if (j) {
        if (j->state==OBSERVING || j->state==READY) result=HTTP_CANCEL_TOO_LATE;
        else {
            j->cancel=true;
            result=j->result.started?HTTP_CANCEL_REQUESTED:HTTP_CANCEL_NOT_STARTED;
            wake(w);
        }
    }
    pthread_mutex_unlock(&w->mutex); return result;
}

bool cetta_http_worker_resume_recording(CettaHttpWorker *w,uint64_t id) {
    if (!w) return false;
    pthread_mutex_lock(&w->mutex);
    Job *j=find_job(w,id);
    bool resumed=!w->stopping && j && j->state==OBSERVING && j->retry_at==UINT64_MAX;
    if (resumed) {
        j->record_mode=HTTP_RECORD_FULL;
        j->record_attempts=0; j->retry_at=0; wake(w);
    }
    pthread_mutex_unlock(&w->mutex); return resumed;
}

static bool take_matching(CettaHttpWorker *w, uint64_t id, CettaHttpResult *out) {
    if (!w || !out || w->hooks.observe) return false;
    pthread_mutex_lock(&w->mutex);
    Job *j=w->jobs;
    while (j && (j->state!=READY || (id && j->request.id!=id))) j=j->next;
    bool taken=j!=NULL;
    if (j) {
        *out=j->result; j->result.body=NULL; j->result.body_size=0;
        j->result.header_lines=NULL; j->result.header_count=0;
        retire(w,j);
    }
    pthread_mutex_unlock(&w->mutex); return taken;
}

bool cetta_http_worker_take(CettaHttpWorker *w, CettaHttpResult *out) {
    return take_matching(w,0,out);
}

bool cetta_http_worker_take_id(CettaHttpWorker *w, uint64_t id, CettaHttpResult *out) {
    return id && take_matching(w,id,out);
}

bool cetta_http_worker_progress(CettaHttpWorker *w, uint64_t id, CettaHttpProgress *out) {
    if (!w || !id || !out) return false;
    pthread_mutex_lock(&w->mutex);
    Job *j=find_job(w,id);
    if (j) {
        uint64_t now=milliseconds();
        *out=(CettaHttpProgress){.started=j->result.started,
            .terminal=j->state==OBSERVING || j->state==READY,
            .elapsed_ms=j->started_at?now-j->started_at:0,
            .quiet_ms=j->started_at?now-(j->last_byte_at?j->last_byte_at:j->started_at):0,
            .response_bytes=j->result.body_size+(size_t)j->result.saved_bytes};
    }
    pthread_mutex_unlock(&w->mutex); return j!=NULL;
}

CettaHttpReadStatus cetta_http_worker_read(CettaHttpWorker *w, uint64_t id,
        size_t offset, size_t max_bytes, CettaHttpRead *out) {
    if (out) memset(out,0,sizeof(*out));
    if (!w || !id || !out || max_bytes>CETTA_HTTP_READ_MAX_BYTES)
        return HTTP_READ_INVALID;
    unsigned char *copy=malloc(max_bytes+1u);
    if (!copy) return HTTP_READ_NOMEM;
    pthread_mutex_lock(&w->mutex);
    Job *j=find_job(w,id);
    CettaHttpReadStatus status=HTTP_READ_OK;
    if (!j) status=HTTP_READ_UNKNOWN;
    else if (offset>j->result.body_size) status=HTTP_READ_OFFSET;
    else {
        size_t n=j->result.body_size-offset;
        if (n>max_bytes) n=max_bytes;
        if (n) memcpy(copy,j->result.body+offset,n);
        copy[n]=0;
        bool terminal=j->state==OBSERVING || j->state==READY;
        *out=(CettaHttpRead){.id=id,.offset=offset,.bytes=copy,.bytes_size=n,
            .response_size=j->result.body_size,.terminal=terminal,
            .complete=terminal && j->result.transport_code==CURLE_OK &&
                !j->result.cancelled && !j->result.response_too_large &&
                !j->result.response_budget_exceeded && !j->result.allocation_failed};
        copy=NULL;
    }
    pthread_mutex_unlock(&w->mutex);
    free(copy); return status;
}

CettaHttpReadStatus cetta_http_worker_head(CettaHttpWorker *w, uint64_t id, CettaHttpHead *out) {
    if (out) memset(out, 0, sizeof(*out));
    if (!w || !id || !out) return HTTP_READ_INVALID;
    CettaHttpReadStatus status = HTTP_READ_OK;
    pthread_mutex_lock(&w->mutex);
    Job *j = find_job(w, id);
    if (!j) status = HTTP_READ_UNKNOWN;
    else {
        out->status = j->result.status; out->known = j->response_head_known;
        out->terminal = j->state == OBSERVING || j->state == READY;
        size_t count = j->result.header_count;
        out->lines = count ? calloc(count, sizeof(*out->lines)) : NULL;
        if (count && !out->lines) status = HTTP_READ_NOMEM;
        else for (size_t i=0;i<count;++i) {
            char *line = strdup(j->result.header_lines[i]);
            if (!line) { status = HTTP_READ_NOMEM; break; }
            out->lines[out->count++] = line;
        }
    }
    pthread_mutex_unlock(&w->mutex);
    if (status != HTTP_READ_OK) cetta_http_head_free(out);
    return status;
}
uint64_t cetta_http_worker_wait(CettaHttpWorker *w,uint64_t generation,uint32_t timeout_ms) {
    if (!w) return generation;
    struct timespec deadline; clock_gettime(CLOCK_MONOTONIC,&deadline);
    deadline.tv_sec+=timeout_ms/1000; deadline.tv_nsec+=(long)(timeout_ms%1000)*1000000;
    if (deadline.tv_nsec>=1000000000) { ++deadline.tv_sec; deadline.tv_nsec-=1000000000; }
    pthread_mutex_lock(&w->mutex);
    while (w->generation==generation)
        if (pthread_cond_timedwait(&w->changed,&w->mutex,&deadline)) break;
    uint64_t result=w->generation; pthread_mutex_unlock(&w->mutex); return result;
}

size_t cetta_http_worker_free(CettaHttpWorker *w) {
    if (!w) return 0;
    pthread_mutex_lock(&w->mutex); w->stopping=true; wake(w); changed(w); pthread_mutex_unlock(&w->mutex);
    pthread_join(w->thread,NULL);
    size_t unacknowledged=w->unacknowledged;
    Job *j=w->jobs; while (j) { Job *next=j->next; free_job(j); j=next; }
    pthread_cond_destroy(&w->changed); pthread_mutex_destroy(&w->mutex); free(w);
    return unacknowledged;
}
#else

void cetta_http_worker_set_wakeup_fd(CettaHttpWorker *w,int fd) { (void)w; (void)fd; }
CettaHttpReadStatus cetta_http_worker_head(CettaHttpWorker *w,uint64_t id,CettaHttpHead *out) {
    (void)w; if (out) memset(out,0,sizeof(*out));
    return id && out ? HTTP_READ_UNAVAILABLE : HTTP_READ_INVALID;
}
bool cetta_http_worker_progress(CettaHttpWorker *w,uint64_t id,CettaHttpProgress *out) {
    (void)w; (void)id; (void)out; return false;
}
CettaHttpReadStatus cetta_http_worker_read(CettaHttpWorker *w,uint64_t id,
        size_t offset,size_t max_bytes,CettaHttpRead *out) {
    (void)w; (void)id; (void)offset; (void)max_bytes;
    if (out) memset(out,0,sizeof(*out));
    return out && id && max_bytes<=CETTA_HTTP_READ_MAX_BYTES
        ? HTTP_READ_UNAVAILABLE : HTTP_READ_INVALID;
}
CettaHttpWorkerStatus cetta_http_worker_new(const CettaHttpWorkerLimits *l,
    const CettaHttpWorkerHooks *h,CettaHttpWorker **out) {
    (void)l; (void)h; if (out) *out=NULL; return HTTP_WORKER_UNAVAILABLE;
}
CettaHttpWorkerStatus cetta_http_worker_submit(CettaHttpWorker *w,const CettaHttpRequest *r) {
    (void)w; (void)r; return HTTP_WORKER_UNAVAILABLE;
}
CettaHttpCancel cetta_http_worker_cancel(CettaHttpWorker *w,uint64_t id) { (void)w; (void)id; return HTTP_CANCEL_UNKNOWN; }
bool cetta_http_worker_resume_recording(CettaHttpWorker *w,uint64_t id) { (void)w; (void)id; return false; }
bool cetta_http_worker_abandon(CettaHttpWorker *w,uint64_t id) { (void)w; (void)id; return false; }
bool cetta_http_worker_take(CettaHttpWorker *w,CettaHttpResult *r) { (void)w; (void)r; return false; }
bool cetta_http_worker_take_id(CettaHttpWorker *w,uint64_t id,CettaHttpResult *r) {
    (void)w; (void)id; (void)r; return false;
}
uint64_t cetta_http_worker_wait(CettaHttpWorker *w,uint64_t g,uint32_t ms) { (void)w; (void)ms; return g; }
size_t cetta_http_worker_free(CettaHttpWorker *w) { (void)w; return 0; }
#endif
