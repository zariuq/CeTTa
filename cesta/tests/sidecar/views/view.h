typedef struct Store { int value; } Store;
typedef struct StoreView { const Store *store; } StoreView;
StoreView store_view(const Store *s);
int store_view_read(const StoreView *v);
void store_write(Store *s, int x);
