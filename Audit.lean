/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lorenz96

/-!
# Axiom audit

`#assert_standard_axioms` fails the build if any listed theorem depends on an axiom other than
`propext`, `Classical.choice` and `Quot.sound`. A `sorry` would show up as `sorryAx` and fail.
-/

open Lean Elab Command in
/-- Fail unless every listed constant depends only on the three standard axioms. -/
elab "#assert_standard_axioms " ids:ident+ : command => do
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let axs ← liftCoreM <| Lean.collectAxioms name
    for a in axs do
      unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{name} depends on the non-standard axiom {a}"
    logInfo m!"{name}: {axs.toList}"

open Lorenz96

#assert_standard_axioms
  sum_shift sum_shift_symm C0_nonneg eq_zero_of_C0_eq_zero sum_adv sum_mul_adv
  sum_mul_symm_symm sum_field sum_mul_field C0_sub_const corr_shift
  upper_identity lower_identity corr_le neg_le_corr corr_le_shift neg_le_corr_shift
  C0_ge_shift symbol_le neg_two_le_symbol symbol_eq_iff symbol_lt_of_rat
  decay_of_deriv_le hasDeriv_C0_sub hasDeriv_C0 sum_dev_mul_field dev_rate_of_nonneg
  dev_rate_of_nonpos stable_of_nonneg stable_of_nonpos stable tendsto_uniform
  equilibrium_unique absorbing C0_le_max
  continuousOn_coord continuousOn_S continuousOn_C0 continuousOn_C1 continuousOn_C2
  hasDeriv_S continuousOn_dS continuousOn_dC0 sub_le_of_deriv_le le_sub_of_le_deriv
  mean_budget energy_budget card_pos' integral_S_eq energy_finite upper_finite lower_finite
  abs_S_le radius_nonneg energy_explicit upper_explicit lower_explicit mean_limit
  bounds_of_nonneg bounds_of_nonpos mean_bounds_of_nonneg mean_bounds_of_nonpos
  variance_bound
  field_uniform isSolution_const isSolution_uniform meanT_const field_twoState S_twoState
  exists_mean_neg_half field_ring isSolution_ring_iff parity_succ exists_mean_neg_half_ring
