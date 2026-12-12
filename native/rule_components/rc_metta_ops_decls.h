/* rc_metta_ops_decls.h - the operations of rc_metta_ops.h, declared for the module that calls them.
 *
 * A module instance includes this before its generated C: the module's rules call the operations by
 * these names (the blocks of its binding table), and rc_metta_ops.h, included after the generated C,
 * defines them.  Declared here first, they are the instance's own functions (internal linkage), so the
 * C compiler may put them in line at their calls. */
#ifndef RC_METTA_OPS_DECLS_H
#define RC_METTA_OPS_DECLS_H

#include "native/rule_runtime/rc_rt.h"

/* the atoms' structure */
static T *rc_metta_cons_atom(T *h, T *t);
static T *rc_metta_car_atom(T *e);
static T *rc_metta_cdr_atom(T *e);
static T *rc_metta_decons_atom(T *e);
static T *rc_metta_union_atom(T *a, T *b);
static T *rc_metta_size_atom(T *e);
static T *rc_metta_index_atom(T *e, T *i);
static T *rc_metta_get_metatype(T *x);
static T *rc_metta_get_type(T *x);
static T *rc_metta_is_member(T *x, T *list);
/* lib/list's prefix and suffix actions */
static T *rc_metta_list_take(T *n, T *xs);
static T *rc_metta_list_drop(T *n, T *xs);
static T *rc_metta_list_reverse(T *xs);
/* an expression read by a pattern of its N elements, and expressions built */
static T *rc_metta_tuple_1(T *e);
static T *rc_metta_tuple_2(T *e);
static T *rc_metta_tuple_3(T *e);
static T *rc_metta_tuple_4(T *e);
static T *rc_metta_tuple_5(T *e);
static T *rc_metta_tuple_6(T *e);
static T *rc_metta_tuple_7(T *e);
static T *rc_metta_tuple_8(T *e);
static T *rc_metta_tuple_9(T *e);
static T *rc_metta_tuple_10(T *e);
static T *rc_metta_tuple_11(T *e);
static T *rc_metta_tuple_12(T *e);
static T *rc_metta_expr_1(T *a);
static T *rc_metta_expr_2(T *a, T *b);
static T *rc_metta_expr_3(T *a, T *b, T *c);
static T *rc_metta_expr_4(T *a, T *b, T *c, T *d);
static T *rc_metta_expr_5(T *a, T *b, T *c, T *d, T *e);
static T *rc_metta_expr_6(T *a, T *b, T *c, T *d, T *e, T *f);
static T *rc_metta_value(T *x);
static T *rc_metta_tuple_view(T *e);
static T *rc_metta_truth_view(T *x);
/* booleans and truth */
static T *rc_metta_true(void);
static T *rc_metta_false(void);
static T *rc_metta_truth(T *x);
static T *rc_metta_same(T *a, T *b);
static T *rc_metta_same_truth(T *a, T *b);
/* numbers */
static T *rc_metta_add(T *a, T *b);
static T *rc_metta_sub(T *a, T *b);
static T *rc_metta_mul(T *a, T *b);
static T *rc_metta_less(T *a, T *b);
static T *rc_metta_less_equal(T *a, T *b);
static T *rc_metta_greater(T *a, T *b);
static T *rc_metta_greater_equal(T *a, T *b);
static T *rc_metta_float_literal(T *text);
static T *rc_metta_integer_literal(T *text);
/* the libraries' operations by name, and the rest of the grounded operations */
static T *rc_metta_str_0(T *op);
static T *rc_metta_str_1(T *op, T *a);
static T *rc_metta_str_2(T *op, T *a, T *b);
static T *rc_metta_str_3(T *op, T *a, T *b, T *c);
static T *rc_metta_float_0(T *op);
static T *rc_metta_float_1(T *op, T *a);
static T *rc_metta_float_2(T *op, T *a, T *b);
static T *rc_metta_float_3(T *op, T *a, T *b, T *c);
static T *rc_metta_integer_0(T *op);
static T *rc_metta_integer_1(T *op, T *a);
static T *rc_metta_integer_2(T *op, T *a, T *b);
static T *rc_metta_integer_3(T *op, T *a, T *b, T *c);
static T *rc_metta_binary_0(T *op);
static T *rc_metta_binary_1(T *op, T *a);
static T *rc_metta_binary_2(T *op, T *a, T *b);
static T *rc_metta_binary_3(T *op, T *a, T *b, T *c);
static T *rc_metta_grounded_0(T *op);
static T *rc_metta_grounded_1(T *op, T *a);
static T *rc_metta_grounded_2(T *op, T *a, T *b);
static T *rc_metta_grounded_3(T *op, T *a, T *b, T *c);

#endif /* RC_METTA_OPS_DECLS_H */
