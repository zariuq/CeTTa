#include "view.h"
int bad_addr(Store *s) {
    StoreView v = store_view(s);
    const StoreView *vp = &v;
    store_write(s, 7);
    return store_view_read(vp);
}
