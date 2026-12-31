LEAN_EXPORT lean_object_res cetta_kernel_add_decl(lean_obj_arg, size_t, size_t, lean_obj_arg, lean_obj_arg);  /* CettaKernel.addDecl */
LEAN_EXPORT lean_object_res cetta_kernel_compare(b_lean_obj_arg, b_lean_obj_arg, uint64_t);  /* _private.CettaKernel.0.CettaKernel.compareForms */
LEAN_EXPORT lean_object_res cetta_kernel_judge(uint8_t, b_lean_obj_arg, uint64_t);  /* _private.CettaKernel.0.CettaKernel.judgeBlocks */
LEAN_EXPORT lean_object_res cetta_kernel_report(void);  /* CettaKernel.summary */
LEAN_EXPORT lean_object_res cetta_kernel_setup(lean_obj_arg);  /* CettaKernel.readSetup */
LEAN_EXPORT lean_object_res cetta_kernel_version(lean_obj_arg);  /* _private.CettaKernel.0.CettaKernel.version */
LEAN_EXPORT lean_object_res cetta_mentioned(b_lean_obj_arg);  /* _private.CettaKernel.0.CettaKernel.mentioned */
LEAN_EXPORT lean_object_res lean_elab_add_decl_stock(lean_obj_arg, size_t, size_t, b_lean_obj_arg, b_lean_obj_arg);  /* _private.CettaKernel.0.CettaKernel.addOfficial */
LEAN_EXPORT lean_object_res lean_elab_add_decl_without_checking(lean_obj_arg, b_lean_obj_arg);  /* _private.CettaKernel.0.CettaKernel.addUnchecked */
LEAN_EXPORT lean_object_res lean_environment_add(lean_obj_arg, lean_obj_arg);  /* _private.CettaKernel.0.CettaKernel.insert */
LEAN_EXPORT lean_tagged_res cetta_kernel_forget(uint8_t);  /* _private.CettaKernel.0.CettaKernel.forget */
LEAN_EXPORT lean_tagged_res cetta_kernel_leave(void);  /* _private.CettaKernel.0.CettaKernel.leaveKernel */
LEAN_EXPORT uint8_t cetta_kernel_enter(b_lean_obj_arg);  /* _private.CettaKernel.0.CettaKernel.enterKernel */
LEAN_EXPORT uint8_t cetta_kernel_is_cancelled(lean_obj_arg);  /* CettaKernel.isCancelled */
LEAN_EXPORT uint8_t cetta_record_open(b_lean_obj_arg);  /* _private.CettaKernel.0.CettaKernel.openRecord */
