
#include "control.h"
#include "visitor.h"
#include <assert.h>
#include <stdint.h>
#include <string.h>

static Atom *copy(TraceContext *ctx,Atom *source) {
    if(!source)return NULL;
    if(source==&ctx->destination[0] || source==&ctx->destination[1])return source;
    assert(source==&ctx->source[0] || source==&ctx->source[1]);
    size_t at=source==&ctx->source[1];
    if(ctx->copied[at])return &ctx->destination[at];
    ctx->copied[at]=true;
    ctx->destination[at].value=source->value;
    ctx->destination[at].next=copy(ctx,source->next);
    return &ctx->destination[at];
}
bool move_atom(TraceContext *ctx,Atom **slot) {
    if(++ctx->calls==ctx->fail_at)return false;
    *slot=copy(ctx,*slot);return true;
}
bool move_span(TraceContext *ctx,Atom **slots,size_t count) {
    for(size_t i=0;i<count;++i)if(!move_atom(ctx,&slots[i]))return false;
    return true;
}
#if MACRO_STYLE
static bool invoke(TraceContext *context,Frame *frame) {
    TRACE_FRAME(context,frame,goto failed);
    return true;
failed:return false;
}
#else
#define invoke trace_frame
#endif
int main(void) {
    Atom source[2]={{7,NULL},{11,NULL}},destination[2]={{0}};
    source[0].next=&source[1];source[1].next=&source[0];
    Episode episode={91};
    Atom *slots[3]={&source[0],&source[1],&source[0]};
    TraceContext context={source,destination,{false,false},0,0};
    Frame frame={&source[0],&source[0],slots,3,&episode,true};
    assert(invoke(&context,&frame));
    assert(context.calls==5 && frame.left==&destination[0] && frame.right==frame.left);
    assert(destination[0].next==&destination[1] && destination[1].next==&destination[0]);
    assert(slots[0]==frame.left && slots[1]==&destination[1] && slots[2]==frame.left);
    assert(frame.episode==&episode && episode.identity==91);
    context.calls=0;frame.left=frame.right=&source[0];frame.items=NULL;frame.len=1;
    assert(!invoke(&context,&frame));assert(!context.calls && frame.left==&source[0]);
    frame.items=slots;frame.len=SIZE_MAX;
    assert(!invoke(&context,&frame));assert(!context.calls && frame.right==&source[0]);
    frame.items=NULL;frame.len=0;
    assert(invoke(&context,&frame) && context.calls==2);
    frame.active=false;frame.items=NULL;frame.len=SIZE_MAX;context.calls=0;
    assert(invoke(&context,&frame) && context.calls==2);
    frame.active=true;frame.len=0;frame.left=frame.right=&source[0];
    context.calls=0;context.fail_at=2;
    assert(!invoke(&context,&frame));
    assert(frame.left==&destination[0] && frame.right==&source[0]);
    return 0;
}
