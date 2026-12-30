#include "view.h"
int bad_reuse(Store *s) {
    StoreView v = store_view(s);
    store_write(s, 7);
    return store_view_read(&v);
}
