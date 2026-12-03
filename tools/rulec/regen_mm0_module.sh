#!/bin/sh
# Regenerate native/mm0_module/generated/ from Mettapedia's MM0Kernel.module.
#
#   sh tools/rulec/regen_mm0_module.sh MODULE-FILE [CETTA-BINARY]
set -eu
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
MODULE=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
CETTA=${2:-$ROOT/cetta}
WORK=$ROOT/runtime/rulec-mm0
STAGE=$WORK/stage
GEN=$ROOT/native/mm0_module/generated
SG=$STAGE/native/mm0_module/generated
CC=${CC:-cc}
rm -rf "$STAGE"
mkdir -p "$WORK" "$GEN" "$SG"
$CC -O2 -o "$WORK/rulec" "$ROOT"/tools/rulec/compiler/*.c
$CC -O2 -o "$WORK/rulec_validate" "$ROOT/tools/rulec/rulec_validate.c"
printf '!(import! &self "%s")\n!(wire:dump "%s" "Kernel")\n' "$ROOT/tools/rulec/dump_wire.metta" "$MODULE" > "$WORK/dump.metta"
"$CETTA" "$WORK/dump.metta" | grep '^(' > "$WORK/MM0Kernel.wire"
SHA=$(sha256sum "$MODULE" | cut -d' ' -f1)
"$WORK/rulec" "$WORK/MM0Kernel.wire" --functional --cache-constants \
  --census "$SG/census.txt" --census-tsv "$WORK/census.tsv" --dag "$SG/MM0Kernel.dag" \
  --bindings "$ROOT/native/mm0_module/mm0k.bindings" \
  --include-rt ../../rule_runtime/rc_rt.h --component-prefix ../../rule_components/ --source-digest "$SHA" \
  --emit "$SG/mm0k_module.c" --emit-h "$SG/mm0k_module_ids.h"
"$WORK/rulec_validate" "$WORK/MM0Kernel.wire" "$SG/MM0Kernel.dag" "$SG/mm0k_module.c"
cp "$SG/mm0k_module.c" "$SG/mm0k_module_ids.h" "$SG/MM0Kernel.dag" "$SG/census.txt" "$WORK/MM0Kernel.wire" "$GEN/"
sh "$ROOT/tools/rulec/instance_names.sh" "$ROOT/native/mm0/mm0_kernel_instance.c" "$GEN/mm0k_instance_names.h" mmk_ \
  "mm0_load_mmb mm0_kernel_set_mode mm0_kernel_get_mode mm0_compiled_session_new mm0_compiled_session_free mm0_compiled_session_load_mmb mm0_compiled_session_thm_verdict mm0_compiled_session_admit_hole mm0_compiled_session_fill_hole mm0_compiled_theory_free mm0_add_sort mm0_decl_new mm0_decl_free mm0_decl_error mm0_decl_resume mm0_decl_binder mm0_decl_dummy mm0_decl_nbinders mm0_decl_var mm0_decl_app mm0_node_sort mm0_decl_hyp mm0_decl_concl mm0_conv_refl mm0_conv_symm mm0_conv_trans mm0_conv_cong mm0_conv_unfold mm0_conv_left mm0_conv_right mm0_row_hyp mm0_row_thm mm0_row_conv mm0_row_concl mm0_decl_finish_term mm0_decl_finish_def mm0_decl_finish_axiom mm0_decl_finish_theorem" \
  -O2 -std=c11 -pthread -I"$ROOT/src" -I"$ROOT" -I"$ROOT/native/mm0"
rm -rf "$STAGE"
echo "regenerated $GEN from module SHA-256 $SHA"
