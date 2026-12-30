typedef struct ReadContext {unsigned seen;} ReadContext;
typedef struct Holder {unsigned *item;} Holder;
_Bool observe(ReadContext *,const unsigned *);
