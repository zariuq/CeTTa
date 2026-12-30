#include "view.h"
int ok(Store *s) {
    StoreView v = store_view(s);
    int cur = store_view_read(&v);
    store_write(s, cur + 1);
    return cur;
}
