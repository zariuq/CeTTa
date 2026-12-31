#ifndef CESTA_LEAN_H
#define CESTA_LEAN_H

#include <lean/lean.h>

/* What Lean's compiler knows of an owned result beyond lean_obj_res: that it is
   certainly a counted object, as the result of every IO function is, or never
   one, as that of a BaseIO function that only acts. */
typedef lean_object * lean_object_res;
typedef lean_object * lean_tagged_res;

/* A host with its own kernel may share some of Lean's C symbol names. */
#ifndef CESTA_LEAN_TYPES_ONLY
/* Functions that Lean's library reaches by their C names. The marks are those
   of the Lean declarations: a parameter written with @& is borrowed there. */

/* The kernel */
LEAN_EXPORT lean_object_res lean_add_decl(lean_obj_arg env, size_t max_heartbeats, size_t max_rec_depth,
                                          b_lean_obj_arg decl, b_lean_obj_arg cancel);
LEAN_EXPORT lean_object_res lean_add_decl_without_checking(lean_obj_arg env, b_lean_obj_arg decl);
LEAN_EXPORT lean_object_res lean_elab_add_decl(lean_obj_arg env, size_t max_heartbeats, size_t max_rec_depth,
                                               b_lean_obj_arg decl, b_lean_obj_arg cancel);
LEAN_EXPORT lean_object_res lean_elab_add_decl_without_checking(lean_obj_arg env, b_lean_obj_arg decl);
LEAN_EXPORT lean_object_res lean_kernel_is_def_eq(lean_obj_arg env, lean_obj_arg lctx, lean_obj_arg a, lean_obj_arg b);
LEAN_EXPORT lean_object_res lean_kernel_whnf(lean_obj_arg env, lean_obj_arg lctx, lean_obj_arg e);
LEAN_EXPORT lean_object_res lean_kernel_check(lean_obj_arg env, lean_obj_arg lctx, lean_obj_arg e);

/* The elaborator's reduction, inference and unification */
LEAN_EXPORT lean_object_res lean_whnf(lean_obj_arg e, lean_obj_arg meta_context, lean_obj_arg meta_state,
                                      lean_obj_arg core_context, lean_obj_arg core_state);
LEAN_EXPORT lean_object_res lean_infer_type(lean_obj_arg e, lean_obj_arg meta_context, lean_obj_arg meta_state,
                                            lean_obj_arg core_context, lean_obj_arg core_state);
LEAN_EXPORT lean_object_res lean_is_expr_def_eq(lean_obj_arg a, lean_obj_arg b, lean_obj_arg meta_context, lean_obj_arg meta_state,
                                                lean_obj_arg core_context, lean_obj_arg core_state);
LEAN_EXPORT lean_object_res lean_is_level_def_eq(lean_obj_arg a, lean_obj_arg b, lean_obj_arg meta_context, lean_obj_arg meta_state,
                                                 lean_obj_arg core_context, lean_obj_arg core_state);
LEAN_EXPORT lean_object_res lean_synth_pending(lean_obj_arg mvar, lean_obj_arg meta_context, lean_obj_arg meta_state,
                                               lean_obj_arg core_context, lean_obj_arg core_state);
LEAN_EXPORT lean_object_res lean_checked_assign(lean_obj_arg mvar, lean_obj_arg value, lean_obj_arg meta_context,
                                                lean_obj_arg meta_state, lean_obj_arg core_context, lean_obj_arg core_state);
LEAN_EXPORT lean_object_res lean_instantiate_level_mvars(lean_obj_arg mctx, lean_obj_arg level);
LEAN_EXPORT lean_object_res lean_instantiate_expr_mvars(lean_obj_arg mctx, lean_obj_arg e);

/* Expressions */
LEAN_EXPORT lean_object_res lean_expr_instantiate(b_lean_obj_arg e, b_lean_obj_arg subst);
LEAN_EXPORT lean_object_res lean_expr_instantiate1(b_lean_obj_arg e, b_lean_obj_arg subst);
LEAN_EXPORT lean_object_res lean_expr_instantiate_rev(b_lean_obj_arg e, b_lean_obj_arg subst);
LEAN_EXPORT lean_object_res lean_expr_instantiate_range(b_lean_obj_arg e, b_lean_obj_arg begin, b_lean_obj_arg end, b_lean_obj_arg subst);
LEAN_EXPORT lean_object_res lean_expr_instantiate_rev_range(b_lean_obj_arg e, b_lean_obj_arg begin, b_lean_obj_arg end, b_lean_obj_arg subst);
LEAN_EXPORT lean_object_res lean_expr_instantiate_level_params(b_lean_obj_arg e, b_lean_obj_arg names, b_lean_obj_arg levels);
LEAN_EXPORT lean_object_res lean_expr_abstract(b_lean_obj_arg e, b_lean_obj_arg xs);
LEAN_EXPORT lean_object_res lean_expr_abstract_range(b_lean_obj_arg e, b_lean_obj_arg n, b_lean_obj_arg xs);
LEAN_EXPORT lean_object_res lean_expr_lower_loose_bvars(b_lean_obj_arg e, b_lean_obj_arg from, b_lean_obj_arg by);
LEAN_EXPORT lean_object_res lean_expr_lift_loose_bvars(b_lean_obj_arg e, b_lean_obj_arg from, b_lean_obj_arg by);
LEAN_EXPORT uint8_t lean_expr_has_loose_bvar(b_lean_obj_arg e, b_lean_obj_arg index);
LEAN_EXPORT uint8_t lean_expr_eqv(b_lean_obj_arg a, b_lean_obj_arg b);
LEAN_EXPORT uint8_t lean_expr_equal(b_lean_obj_arg a, b_lean_obj_arg b);
LEAN_EXPORT uint8_t lean_expr_quick_lt(b_lean_obj_arg a, b_lean_obj_arg b);
LEAN_EXPORT uint8_t lean_expr_lt(b_lean_obj_arg a, b_lean_obj_arg b);
LEAN_EXPORT lean_obj_res lean_find_expr(b_lean_obj_arg p, b_lean_obj_arg e);
LEAN_EXPORT lean_object_res lean_replace_expr(b_lean_obj_arg f, b_lean_obj_arg e);
LEAN_EXPORT uint8_t lean_level_eq(b_lean_obj_arg a, b_lean_obj_arg b);

/* Functions that Lean's library gives to C. They consume all their arguments,
   also where they only read them. */
LEAN_EXPORT lean_object_res lean_init_search_path(void);
LEAN_EXPORT lean_tagged_res lean_enable_initializer_execution(void);
LEAN_EXPORT lean_object_res lean_shell_options_mk(lean_obj_arg unit);
LEAN_EXPORT lean_object_res lean_shell_options_process(lean_obj_arg options, uint32_t option, lean_obj_arg value);
LEAN_EXPORT uint8_t lean_shell_options_get_run(lean_obj_arg options);
LEAN_EXPORT uint32_t lean_shell_options_get_num_threads(lean_obj_arg options);
LEAN_EXPORT lean_object_res lean_shell_main(lean_obj_arg arguments, lean_obj_arg options);
LEAN_EXPORT lean_obj_res lean_name_mk_string(lean_obj_arg prefix, lean_obj_arg s);
LEAN_EXPORT lean_obj_res lean_name_mk_numeral(lean_obj_arg prefix, lean_obj_arg n);
LEAN_EXPORT lean_obj_res lean_level_mk_zero(lean_obj_arg unit);
LEAN_EXPORT lean_obj_res lean_level_mk_succ(lean_obj_arg level);
LEAN_EXPORT lean_obj_res lean_level_mk_max(lean_obj_arg a, lean_obj_arg b);
LEAN_EXPORT lean_obj_res lean_level_mk_imax(lean_obj_arg a, lean_obj_arg b);
LEAN_EXPORT lean_obj_res lean_level_mk_param(lean_obj_arg name);
LEAN_EXPORT lean_object_res lean_expr_mk_bvar(lean_obj_arg index);
LEAN_EXPORT lean_object_res lean_expr_mk_fvar(lean_obj_arg id);
LEAN_EXPORT lean_object_res lean_expr_mk_sort(lean_obj_arg level);
LEAN_EXPORT lean_object_res lean_expr_mk_const(lean_obj_arg name, lean_obj_arg levels);
LEAN_EXPORT lean_object_res lean_expr_mk_app(lean_obj_arg f, lean_obj_arg a);
LEAN_EXPORT lean_object_res lean_expr_mk_lambda(lean_obj_arg name, lean_obj_arg type, lean_obj_arg body, uint8_t binder_info);
LEAN_EXPORT lean_object_res lean_expr_mk_forall(lean_obj_arg name, lean_obj_arg type, lean_obj_arg body, uint8_t binder_info);
LEAN_EXPORT lean_object_res lean_expr_mk_let(lean_obj_arg name, lean_obj_arg type, lean_obj_arg value, lean_obj_arg body, uint8_t nondep);
LEAN_EXPORT lean_object_res lean_expr_mk_lit(lean_obj_arg literal);
LEAN_EXPORT lean_object_res lean_expr_mk_mdata(lean_obj_arg data, lean_obj_arg e);
LEAN_EXPORT lean_object_res lean_expr_mk_proj(lean_obj_arg structure, lean_obj_arg index, lean_obj_arg e);
LEAN_EXPORT uint32_t lean_expr_loose_bvar_range(lean_obj_arg e);
LEAN_EXPORT uint8_t lean_expr_has_fvar(lean_obj_arg e);
LEAN_EXPORT uint8_t lean_expr_has_level_param(lean_obj_arg e);
LEAN_EXPORT lean_object_res lean_lit_type(lean_obj_arg literal);
LEAN_EXPORT lean_obj_res lean_environment_find(lean_obj_arg env, lean_obj_arg name);
LEAN_EXPORT lean_object_res lean_environment_add(lean_obj_arg env, lean_obj_arg info);
LEAN_EXPORT lean_object_res lean_environment_mark_quot_init(lean_obj_arg env);
LEAN_EXPORT uint8_t lean_environment_quot_init(lean_obj_arg env);

#endif
#endif
