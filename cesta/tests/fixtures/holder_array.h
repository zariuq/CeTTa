typedef struct ReadContext {unsigned seen;} ReadContext;
typedef const unsigned ReadArray[2];
typedef struct Holder {ReadArray *item;} Holder;
_Bool observe(ReadContext *,const void *);
