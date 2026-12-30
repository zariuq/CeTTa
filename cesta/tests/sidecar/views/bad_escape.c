#include "view.h"
StoreView bad_escape(Store *s) {
    Store local = *s;
    return store_view(&local);
}
