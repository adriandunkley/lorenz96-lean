/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Audit

/-!
# Axiom audit, part 2

The theorems of `Lorenz96.Existence` and `Lorenz96.Main` were added after the register of the
numerical study was frozen. `Audit.lean` is one of the frozen files, so the audit of the new
theorems lives here. The command `#assert_standard_axioms` is defined in `Audit.lean`.
-/

open Lorenz96

#assert_standard_axioms
  contDiff_eval contDiff_field contDiff_C0 norm_le_of_C0_le cutoffField_of_le cutoffField_of_ge
  contDiff_cutoffField hasCompactSupport_cutoffField exists_lipschitzWith_cutoffField
  exists_lipschitzOnWith_field exists_local_cutoff isMIntegralCurveOn_of_isIntegralCurveOn
  hasDerivAt_of_isMIntegralCurve exists_global_of_uniform hasDerivAt_C0_comp C0_le_of_cutoff
  exists_hasDerivAt_solution isSolution_of_hasDerivAt IsSolution.hasDerivWithinAt
  exists_solution IsSolution.eqOn flow_zero hasDerivAt_flow isSolution_flow IsSolution.eq_flow
  flow_add wellposed
  abs_meanT_le exists_limit_point flow_mean_bounds_of_nonneg flow_mean_bounds_of_nonpos
  flow_tendsto_uniform
