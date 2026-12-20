#define _POSIX_C_SOURCE 200809L
#include "recall_index.h"
#include "tensor_dense_v1.h"
#include <errno.h>
#include <fenv.h>
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>

static void check(bool valid, const char *why) { if (!valid) { fprintf(stderr,"recall: %s\n",why); exit(1); } }
static size_t number(const char *text) {
    char *end=NULL;
    errno=0; unsigned long long v=strtoull(text,&end,10);
    check(!errno && end!=text && !*end && *text!='-' && v && v<=SIZE_MAX,"positive count required");
    return (size_t)v;
}
static double now(void) {
    struct timespec t; check(clock_gettime(CLOCK_MONOTONIC,&t)==0,"clock"); return t.tv_sec+1e-9*t.tv_nsec;
}
static uint64_t state=1000037;
static double noise(void) {
    state ^= state<<13; state ^= state>>7; state ^= state<<17;
    return (double)(state>>11)*0x1p-53-.5;
}
static void read_file(const char *path, double *values,size_t n) {
    FILE *f=fopen(path,"rb"); check(f!=NULL,"open vector input");
    check(fread(values,sizeof(*values),n,f)==n && fgetc(f)==EOF,"input size");
    check(fclose(f)==0,"close vector input");
}
static bool subset(void *ctx,size_t i) { (void)ctx; return i%7==0; }
static int reverse_tie(void *ctx,size_t a,size_t b) { (void)ctx; return (a<b)-(a>b); }
static void borrowed(void *owner) { (void)owner; }

typedef struct { uint64_t comparisons, scores; } SelectionCounts;
static int counted_tie(void *arg, size_t a, size_t b) {
    SelectionCounts *counts=arg;
    counts->comparisons++;
    uint64_t left=(uint64_t)a*UINT64_C(11400714819323198485);
    uint64_t right=(uint64_t)b*UINT64_C(11400714819323198485);
    return (left>right)-(left<right);
}
static bool constant_score(void *arg, size_t row, CettaRecallHit *hit) {
    (void)row; ((SelectionCounts *)arg)->scores++; hit->distance=0; return true;
}
static void check_streaming_top_k(size_t n) {
    SelectionCounts counts={0};
    CettaRecallView view={.context=&counts,.tie=counted_tie};
    CettaRecallHit hits[5]; size_t count,bad; CettaRecallStats stats;
    check(!cetta_recall_rank(n,view,constant_score,5,hits,&count,&bad,&stats),"custom ranking");
    check(count==5 && counts.scores==n && counts.comparisons<3*n,"custom selection work");
    uint64_t last=0;
    for (size_t j=0;j<count;j++) {
        uint64_t key=hits[j].row*UINT64_C(11400714819323198485);
        check(!j || key>last,"custom tie order"); last=key;
    }
    size_t better=0;
    for (size_t i=0;i<n;i++) if (i*UINT64_C(11400714819323198485)<=last) better++;
    check(better==5,"custom exact top five");
}

static void check_boundary_ties(void) {
    double zero[]={0.,0.}, direction[]={1.,0.};
    CettaRecallIndex *ix=cetta_recall_create(8,2);
    check(ix!=NULL,"tie index allocation");
    for (size_t i=0;i<8;i++) check(cetta_recall_append(ix,zero),"zero row");
    CettaRecallView view={.tie=reverse_tie};
    CettaRecallHit hits[2]; CettaRecallStats stats; size_t count,bad;
    check(!cetta_recall_nearest(ix,view,RECALL_SQUARED_L2,zero,2,false,hits,&count,&bad,&stats),
          "zero distance");
    check(count==2 && hits[0].row==7 && hits[1].row==6 && stats.reranked==8,"inclusive boundary tie");
    check(cetta_recall_nearest(ix,view,RECALL_COSINE,direction,2,false,hits,&count,&bad,&stats)!=NULL
          && bad==0,"undefined eligible cosine");
    int previous=fegetround();
    if (previous>=0 && fesetround(FE_DOWNWARD)==0) {
        check(!cetta_recall_nearest(ix,view,RECALL_SQUARED_L2,direction,2,false,hits,&count,&bad,&stats),
              "rounding fallback");
        check(stats.code_bytes==0 && stats.reranked==8 && hits[0].row==7,"fallback completeness");
        check(fesetround(previous)==0,"restore rounding");
    }
    cetta_recall_free(ix);
}

/* Cross extension blocks repeatedly from a tiny initial snapshot. Compare
 * both the moved attachment and its actual score with the source model. */
static void check_incremental_slots(void) {
    enum { rows=400 };
    double data[rows][2], q[2]={0,0};
    size_t model[rows], used=0;
    CettaRecallIndex *ix=cetta_recall_create(1,2);
    check(ix!=NULL,"small initial index");
    for (size_t round=0;round<2;round++) {
        for (size_t i=0;i<rows;i++) {
            data[i][0]=(double)i; data[i][1]=1;
            check(cetta_recall_append(ix,data[i]),"incremental append");
            model[used]=i;
            cetta_recall_attach(ix,used++,&data[i]);
        }
        while (used) {
            CettaRecallHit hits[1]; CettaRecallStats stats; size_t n,bad;
            size_t best=0;
            for (size_t j=1;j<used;j++) if (model[j]<model[best]) best=j;
            check(!cetta_recall_nearest(ix,(CettaRecallView){0},RECALL_SQUARED_L2,q,1,false,hits,&n,&bad,&stats),
                  "incremental query");
            check(n==1 && hits[0].row==best && hits[0].distance==1.+data[model[best]][0]*data[model[best]][0],
                  "moved certificate and vector agree");
            size_t slot=used/3;
            cetta_recall_remove(ix,slot); model[slot]=model[--used];
            check(cetta_recall_preparations(ix)==(round+1)*rows,"deletion re-prepared vector rows");
            if (slot<used) check(cetta_recall_payload(ix,slot)==&data[model[slot]],"moved attachment");
        }
    }
    cetta_recall_free(ix);
}

int main(int argc,char **argv) {
    bool historical=argc==5 && strcmp(argv[4],"historical")==0;
    if (argc!=4 && argc!=6 && !historical) {
        fputs("usage: recall ROWS WIDTH QUERIES [historical | ROWS.f64 QUERIES.f64]\n",stderr); return 2;
    }
    const size_t n=number(argv[1]),d=number(argv[2]),queries=number(argv[3]),k=5;
    check(n>=k && n<=SIZE_MAX/d/sizeof(double) && queries<=SIZE_MAX/d/sizeof(double),"matrix size");
    double *wide=malloc(n*d*sizeof(*wide)), *q=malloc(queries*d*sizeof(*q));
    check(wide && q,"matrix allocation");
    if (argc==6) { read_file(argv[4],wide,n*d); read_file(argv[5],q,queries*d); }
    else if (historical) {
        state=UINT64_C(88172645463325252);
        for (size_t i=0;i<n*d;i++) wide[i]=2.*noise();
        for (size_t i=1;i<n;i++) for (size_t j=0;j<d;j++)
            wide[i*d+j]=.6*wide[(i/8)*d+j]+.4*wide[i*d+j];
        for (size_t i=0;i<n;i++) {
            double sum=0;
            for (size_t j=0;j<d;j++) sum+=wide[i*d+j]*wide[i*d+j];
            double norm=sqrt(sum);
            for (size_t j=0;j<d;j++) wide[i*d+j]/=norm;
        }
        for (size_t i=0;i<queries;i++) {
            double sum=0;
            for (size_t j=0;j<d;j++) {
                double x=wide[(i*37%n)*d+j]+.6*noise(); q[i*d+j]=x; sum+=x*x;
            }
            double norm=sqrt(sum);
            for (size_t j=0;j<d;j++) q[i*d+j]/=norm;
        }
    }
    else {
        const size_t clusters=64;
        check(d<=SIZE_MAX/clusters/sizeof(double),"centroid width");
        double *center=malloc(clusters*d*sizeof(*center)); check(center!=NULL,"centroids");
        for (size_t i=0;i<clusters*d;i++) center[i]=noise();
        for (size_t i=0;i<n;i++) {
            double gain=.8+(i%17)/40.;
            for (size_t j=0;j<d;j++) wide[i*d+j]=gain*(center[(i%clusters)*d+j]+.45*noise());
            if (i && i%79==0) memcpy(wide+i*d,wide+(i-1)*d,d*sizeof(*wide));
        }
        for (size_t i=0;i<queries;i++) for (size_t j=0;j<d;j++)
            q[i*d+j]=center[(i%clusters)*d+j]+.45*noise();
        memcpy(q,wide+(n>=80 ? 79 : 1)*d,d*sizeof(*q));
        free(center);
    }
    double start=now();
    CettaRecallIndex *ix=cetta_recall_create(n,d); check(ix!=NULL,"create");
    for (size_t i=0;i<n;i++) check(cetta_recall_append(ix,wide+i*d),"append");
    double build_seconds=now()-start;
    /* Exercise the candidate by itself before allocating a paired incumbent.
     * This high-water includes the query workspace and excludes its peer. */
    for (unsigned m=0;m<2;m++) {
        CettaRecallHit warm[5]; size_t count,bad; CettaRecallStats stats;
        CettaRecallView view={.tie=reverse_tie};
        check(!cetta_recall_nearest(ix,view,m ? RECALL_SQUARED_L2 : RECALL_COSINE,q,k,false,
                                    warm,&count,&bad,&stats),"candidate warmup");
    }
    struct rusage candidate;
    check(!getrusage(RUSAGE_SELF,&candidate),"candidate rss");
    printf("{\"build_seconds\":%.6f,\"rows\":%zu,\"dimensions\":%zu,\"candidate_rss_kib\":%ld}\n",
           build_seconds,n,d,candidate.ru_maxrss);
    CettaDenseTensorV1 *legacy_codes=NULL, *legacy_record=NULL;
    if (historical) {
        size_t shape[]={n,d};
        CettaDenseTensorV1 *source=NULL;
        check(!cetta_dense_tensor_v1_new_external(CETTA_DENSE_TENSOR_V1_F64,shape,2,wide,
            n*d*sizeof(double),borrowed,NULL,&source),"incumbent source");
        check(!cetta_dense_tensor_v1_int8_rows(source,&legacy_codes,&legacy_record),"incumbent preparation");
        cetta_dense_tensor_v1_release(source);
    }
    check_streaming_top_k(n);
    check_boundary_ties();
    check_incremental_slots();
    for (unsigned m=0;m<2;m++) {
        CettaRecallMetric metric=m ? RECALL_SQUARED_L2 : RECALL_COSINE;
        for (size_t qi=0;qi<queries;qi++) {
            CettaRecallView view={.tie=reverse_tie};
            CettaRecallStats stats[2]; CettaRecallHit hits[2][5];
            double ms[2]; size_t counts[2],bad=0;
            for (unsigned pass=0;pass<2;pass++) {
                unsigned ref=(pass+qi)%2; start=now();
                const char *err=cetta_recall_nearest(ix,view,metric,q+qi*d,k,ref,hits[ref],&counts[ref],&bad,&stats[ref]);
                ms[ref]=1000*(now()-start); check(err==NULL,err ? err : "query");
            }
            check(counts[0]==k && counts[1]==k,"result count");
            for (size_t j=0;j<k;j++)
                check(hits[0][j].row==hits[1][j].row && hits[0][j].distance==hits[1][j].distance,"reference mismatch");
            double best=ms[0], incumbent=0;
            if (historical) {
                CettaDenseTensorV1 *needle=NULL;
                check(!cetta_dense_tensor_v1_new(CETTA_DENSE_TENSOR_V1_F64,&d,1,q+qi*d,
                      d*sizeof(double),&needle),"incumbent query");
                incumbent=INFINITY;
                for (unsigned round=0;round<7;round++) {
                    for (unsigned pass=0;pass<(m ? 1u : 2u);pass++) {
                        if (!m && (round+qi+pass)%2) {
                            CettaDenseTensorV1 *selected=NULL; start=now();
                            check(!cetta_dense_tensor_v1_int8_candidates(legacy_codes,legacy_record,needle,NULL,k,
                                  &selected),"incumbent screen");
                            incumbent=fmin(incumbent,1000*(now()-start));
                            cetta_dense_tensor_v1_release(selected);
                        } else {
                            CettaRecallHit repeated[5]; CettaRecallStats counters;
                            size_t returned,bad_row; start=now();
                            check(!cetta_recall_nearest(ix,view,metric,q+qi*d,k,false,repeated,&returned,&bad_row,
                                &counters),"repeated native query");
                            best=fmin(best,1000*(now()-start));
                            check(returned==k,"repeat result count");
                            for (size_t j=0;j<k;j++)
                                check(repeated[j].row==hits[1][j].row && repeated[j].distance==hits[1][j].distance,
                                      "repeat reference mismatch");
                        }
                    }
                }
                if (m) incumbent=0;
                cetta_dense_tensor_v1_release(needle);
            }
            CettaRecallStats s=stats[0];
            struct rusage usage; check(!getrusage(RUSAGE_SELF,&usage),"rss");
            printf("{\"rows\":%zu,\"metric\":\"%s\",\"query\":%zu,\"ms\":%.6f,\"full_ms\":%.6f,"
                   "\"reranked\":%" PRIu64 ",\"code_bytes\":%" PRIu64 ",\"certificate_bytes\":%" PRIu64
                   ",\"wide_bytes\":%" PRIu64 ",\"full_bytes\":%" PRIu64 ",\"heap_peak\":%" PRIu64
                   ",\"best_ms\":%.6f,\"incumbent_candidates_best_ms\":%.6f,\"rss_kib\":%ld}\n",n,m ? "l2" : "cosine",qi,ms[0],ms[1],s.reranked,s.code_bytes,
                   s.certificate_bytes,s.exact_bytes,stats[1].exact_bytes,s.heap_peak,best,incumbent,usage.ru_maxrss);
            if (argc==4) {
                check(s.heap_peak==k && s.examined==n && s.eligible==n,"bounded selection");
                check(s.code_bytes==n*d && s.reranked<n/3 && s.exact_bytes < stats[1].exact_bytes/3,"screen growth");
            }
        }
        CettaRecallStats stats; CettaRecallHit hits[5]; size_t count,bad;
        CettaRecallView view={.eligible=subset,.tie=reverse_tie};
        check(!cetta_recall_nearest(ix,view,metric,q,k,false,hits,&count,&bad,&stats),"filtered query");
        check(stats.eligible==(n+6)/7 && stats.code_bytes==stats.eligible*d,"filter inside scan");
        for (size_t j=0;j<count;j++) check(hits[j].row%7==0,"filtered membership");
    }
    cetta_dense_tensor_v1_release(legacy_codes); cetta_dense_tensor_v1_release(legacy_record);
    cetta_recall_free(ix); free(q); free(wide); return 0;
}
