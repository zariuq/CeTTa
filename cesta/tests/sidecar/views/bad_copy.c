#include "view.h"
int bad_copy(Store *s) {
    StoreView v = store_view(s);
    const Store *p = v.store;
    store_write(s, 7);
    return p->value;
}
