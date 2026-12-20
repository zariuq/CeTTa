/* mutstore_metta_decls.h - the heap operations of mutstore_metta_ops.h, declared for the module that
 * calls them (included before the generated C): the instance's own functions. */
#ifndef MUTSTORE_METTA_DECLS_H
#define MUTSTORE_METTA_DECLS_H

#include "native/rule_runtime/rc_rt.h"

static T *rc_host_heap_new_0(void);
static T *rc_host_heap_load_1(T *path);
static T *rc_host_heap_close_1(T *h);
static T *rc_host_heap_save_2(T *h, T *path);
static T *rc_host_heap_next_id_1(T *h);
static T *rc_host_heap_root_get_3(T *h, T *name, T *dflt);
static T *rc_host_heap_root_set_3(T *h, T *name, T *v);
static T *rc_host_heap_vec_filled_3(T *h, T *n, T *v);
static T *rc_host_heap_vec_from_list_2(T *h, T *items);
static T *rc_host_heap_vec_len_2(T *h, T *idv);
static T *rc_host_heap_vec_get_4(T *h, T *idv, T *iv, T *dflt);
static T *rc_host_heap_vec_set_4(T *h, T *idv, T *iv, T *v);
static T *rc_host_heap_vec_push_3(T *h, T *idv, T *v);
static T *rc_host_heap_vec_pop_3(T *h, T *idv, T *dflt);
static T *rc_host_heap_vec_reset_3(T *h, T *idv, T *items);
static T *rc_host_heap_vec_to_list_2(T *h, T *idv);
static T *rc_host_heap_omap_new_1(T *h);
static T *rc_host_heap_omap_len_2(T *h, T *idv);
static T *rc_host_heap_omap_get_4(T *h, T *idv, T *key, T *dflt);
static T *rc_host_heap_omap_get_orig_4(T *h, T *idv, T *key, T *dflt);
static T *rc_host_heap_omap_put_5(T *h, T *idv, T *key, T *orig, T *v);
static T *rc_host_heap_omap_set_4(T *h, T *idv, T *key, T *v);
static T *rc_host_heap_omap_del_3(T *h, T *idv, T *key);
static T *rc_host_heap_omap_clear_2(T *h, T *idv);
static T *rc_host_heap_omap_entries_3(T *h, T *idv, T *head);
static T *rc_host_heap_omap_keys_2(T *h, T *idv);
static T *rc_host_heap_omap_values_2(T *h, T *idv);
static T *rc_host_heap_omap_pop_last_4(T *h, T *idv, T *dflt, T *head);
static T *rc_host_heap_omap_bucket_4(T *h, T *idv, T *head, T *arg1);
static T *rc_host_heap_rec_new_1(T *h);
static T *rc_host_heap_rec_get_4(T *h, T *idv, T *field, T *dflt);
static T *rc_host_heap_rec_set_4(T *h, T *idv, T *field, T *v);
static T *rc_host_heap_rec_del_3(T *h, T *idv, T *field);
static T *rc_host_heap_cell_new_2(T *h, T *v);
static T *rc_host_heap_cell_get_3(T *h, T *idv, T *dflt);
static T *rc_host_heap_cell_set_3(T *h, T *idv, T *v);

#endif /* MUTSTORE_METTA_DECLS_H */
