/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lorenz96.Stability

/-!
# Global existence and uniqueness: the Lorenz-96 semiflow

For every forcing `F`, every finite set of sites and every initial state, the Lorenz-96
equations have a solution on `[0, ∞)`, and it is unique. The theorems of `Lorenz96.Stability`,
`Lorenz96.Climate` and `Lorenz96.Sharp` are statements about an arbitrary solution; this file
shows that there is exactly one for each initial state.

## Strategy

The vector field is quadratic, so the Picard–Lindelöf theorem gives local solutions only.

1. Multiply the field by a smooth cut-off `χ (c + 1 - C0)`. The cut-off field is `C¹` with
   compact support, hence bounded and globally Lipschitz.
2. Picard–Lindelöf then gives local solutions on a time interval whose length does not depend
   on the initial point, and Mathlib's `exists_isMIntegralCurve_of_isMIntegralCurveOn` extends
   them to global integral curves of the cut-off field.
3. A barrier argument shows that such a curve starting in `C0 ≤ c` stays there in forward time
   when `c > N F²`: on the level set `C0 = c` the energy budget gives `d C0 / dt < 0`. On
   `C0 ≤ c` the cut-off field equals the Lorenz-96 field.
4. Uniqueness follows from `ODE_solution_unique_of_mem_Icc_right`, because two solutions with
   the same initial state stay in a common sublevel set of `C0` (`C0_le_max`), on which the
   field is Lipschitz.

## Main results

* `exists_hasDerivAt_solution`, `exists_solution`: global existence in forward time.
* `IsSolution.eqOn`: uniqueness.
* `flow`, `flow_zero`, `hasDerivAt_flow`, `isSolution_flow`, `IsSolution.eq_flow`, `flow_add`:
  the solution semiflow.
* `wellposed`: existence and uniqueness in one statement.
-/

@[expose] public section

namespace Lorenz96

open Set Metric Filter Topology

open scoped Manifold ContDiff NNReal

variable {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (F : ℝ)

/-! ### Smoothness of the field and a smooth cut-off -/

theorem contDiff_eval {n : WithTop ℕ∞} (k : ι) : ContDiff ℝ n (fun x : ι → ℝ => x k) :=
  (contDiff_pi (Φ := fun x : ι → ℝ => x)).mp contDiff_id k

theorem contDiff_field {n : WithTop ℕ∞} : ContDiff ℝ n (field σ F) := by
  rw [contDiff_pi]
  intro k
  exact ((((contDiff_eval (σ k)).sub (contDiff_eval (σ.symm (σ.symm k)))).mul
    (contDiff_eval (σ.symm k))).sub (contDiff_eval k)).add contDiff_const

theorem contDiff_C0 {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : ι → ℝ => C0 x) :=
  ContDiff.sum fun k _ => (contDiff_eval k).pow 2

/-- A bound on the energy bounds the state. -/
theorem norm_le_of_C0_le {x : ι → ℝ} {r : ℝ} (h : C0 x ≤ r) : ‖x‖ ≤ Real.sqrt r := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg r)).mpr fun k => ?_
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  exact le_trans (Finset.single_le_sum (f := fun k => x k ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ k)) h

/-- The Lorenz-96 field multiplied by a smooth cut-off: it equals the field on `C0 ≤ c` and
vanishes on `C0 ≥ c + 1`. -/
noncomputable def cutoffField (c : ℝ) (x : ι → ℝ) : ι → ℝ :=
  Real.smoothTransition (c + 1 - C0 x) • field σ F x

theorem cutoffField_of_le {c : ℝ} {x : ι → ℝ} (h : C0 x ≤ c) :
    cutoffField σ F c x = field σ F x := by
  have h1 : Real.smoothTransition (c + 1 - C0 x) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [cutoffField, h1, one_smul]

theorem cutoffField_of_ge {c : ℝ} {x : ι → ℝ} (h : c + 1 ≤ C0 x) :
    cutoffField σ F c x = 0 := by
  have h1 : Real.smoothTransition (c + 1 - C0 x) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [cutoffField, h1, zero_smul]

theorem contDiff_cutoffField (c : ℝ) : ContDiff ℝ 1 (cutoffField σ F c) := by
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  exact (hs.comp (contDiff_const.sub contDiff_C0)).smul (contDiff_field σ F)

theorem hasCompactSupport_cutoffField (c : ℝ) : HasCompactSupport (cutoffField σ F c) := by
  refine HasCompactSupport.intro
    (isCompact_closedBall (0 : ι → ℝ) (Real.sqrt (c + 1))) ?_
  intro x hx
  apply cutoffField_of_ge
  by_contra hcon
  apply hx
  rw [mem_closedBall_zero_iff]
  exact norm_le_of_C0_le (not_le.mp hcon).le

/-- The cut-off field is globally Lipschitz. -/
theorem exists_lipschitzWith_cutoffField (c : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (cutoffField σ F c) :=
  ContDiff.lipschitzWith_of_hasCompactSupport (hasCompactSupport_cutoffField σ F c)
    (contDiff_cutoffField σ F c) one_ne_zero

/-- **Local Lipschitz bound.** The Lorenz-96 field is Lipschitz on every sublevel set of the
energy. -/
theorem exists_lipschitzOnWith_field (c : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (field σ F) {x | C0 x ≤ c} := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_cutoffField σ F c
  refine ⟨K, fun u hu v hv => ?_⟩
  have hu' : C0 u ≤ c := hu
  have hv' : C0 v ≤ c := hv
  rw [← cutoffField_of_le σ F hu', ← cutoffField_of_le σ F hv']
  exact hK u v

/-! ### Global integral curves of the cut-off field -/

/-- Picard–Lindelöf with a time step that is uniform in the initial point. -/
theorem exists_local_cutoff (c : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ι → ℝ, ∃ γ : ℝ → ι → ℝ, γ 0 = x ∧
      IsIntegralCurveOn γ (fun _ ↦ cutoffField σ F c) (Ioo (-ε) ε) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_cutoffField σ F c
  obtain ⟨C, hC⟩ := (contDiff_cutoffField σ F c).continuous.bounded_above_of_compact_support
    (hasCompactSupport_cutoffField σ F c)
  have hL0 : (0 : ℝ) ≤ max C 0 + 1 := by positivity
  set L : ℝ≥0 := ⟨max C 0 + 1, hL0⟩ with hL
  have hLcoe : (L : ℝ) = max C 0 + 1 := rfl
  have hLpos : (0 : ℝ) < L := by rw [hLcoe]; positivity
  refine ⟨1 / L, by positivity, fun x => ?_⟩
  have ht0 : (0 : ℝ) ∈ Icc (-(1 / (L : ℝ))) (1 / L) :=
    ⟨by have : (0 : ℝ) < 1 / L := by positivity
        linarith, by positivity⟩
  have hPL : IsPicardLindelof (fun _ ↦ cutoffField σ F c) (tmin := -(1 / (L : ℝ)))
      (tmax := 1 / L) ⟨0, ht0⟩ x 1 0 L K := by
    apply IsPicardLindelof.of_time_independent
    · intro y _
      rw [hLcoe]
      exact (hC y).trans ((le_max_left C 0).trans (by linarith))
    · exact hK.lipschitzOnWith
    · have h1 : (L : ℝ) * (1 / L) = 1 := mul_one_div_cancel hLpos.ne'
      simp only [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_one, NNReal.coe_zero]
      exact h1.le
  obtain ⟨γ, h0, hγ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨γ, h0, fun t ht => (hγ t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self⟩

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option backward.isDefEq.respectTransparency false in
/-- On a normed space, an integral curve in the sense of `IsIntegralCurveOn` is an integral
curve in the manifold sense. -/
theorem isMIntegralCurveOn_of_isIntegralCurveOn {γ : ℝ → E} {v : E → E}
    {s : Set ℝ} (h : IsIntegralCurveOn γ (fun _ ↦ v) s) :
    IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ v s := by
  intro t ht
  have h1 : HasFDerivWithinAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t))) s t := by
    rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    exact h t ht
  exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.mpr h1

set_option backward.isDefEq.respectTransparency false in
/-- On a normed space, a global integral curve in the manifold sense has the expected
derivative at every time. -/
theorem hasDerivAt_of_isMIntegralCurve {γ : ℝ → E} {v : E → E}
    (h : IsMIntegralCurve (I := 𝓘(ℝ, E)) γ v) (t : ℝ) : HasDerivAt γ (v (γ t)) t := by
  have h1 : HasFDerivAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t))) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp (h t)
  rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] at h1
  exact h1

set_option backward.isDefEq.respectTransparency false in
/-- **Uniform local existence implies global existence.** A `C¹` vector field on a complete
normed space whose local integral curves all live on a common interval `(-ε, ε)` has a
global integral curve through every point. -/
theorem exists_global_of_uniform [CompleteSpace E] {v : E → E} (hv : ContDiff ℝ 1 v) {ε : ℝ}
    (hε : 0 < ε)
    (h : ∀ x : E, ∃ γ : ℝ → E, γ 0 = x ∧ IsIntegralCurveOn γ (fun _ ↦ v) (Ioo (-ε) ε))
    (x : E) : ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t, HasDerivAt γ (v (γ t)) t := by
  have hv' :=
    (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := E) (V := v) (n := 1)).mpr hv
  obtain ⟨γ, h0, hγ⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn (I := 𝓘(ℝ, E))
    hv' hε (fun x => by
      obtain ⟨γ, h0, hγ⟩ := h x
      exact ⟨γ, h0, isMIntegralCurveOn_of_isIntegralCurveOn hγ⟩) x
  exact ⟨γ, h0, hasDerivAt_of_isMIntegralCurve hγ⟩

end VectorSpace

/-! ### The barrier argument -/

/-- The derivative of the energy along an arbitrary differentiable curve. -/
theorem hasDerivAt_C0_comp {γ : ℝ → ι → ℝ} {w : ι → ℝ} {t : ℝ} (h : HasDerivAt γ w t) :
    HasDerivAt (fun τ => C0 (γ τ)) (2 * ∑ k, γ t k * w k) t := by
  have hk : ∀ k ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun τ => γ τ k ^ 2) (2 * (γ t k * w k)) t := by
    intro k _
    have h1 := (hasDerivAt_pi.mp h k).fun_pow 2
    refine h1.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum hk

/-- **Barrier lemma.** A global integral curve of the cut-off field that starts in `C0 ≤ c`,
with `c > N F²`, stays in `C0 ≤ c` for all forward time. -/
theorem C0_le_of_cutoff {c : ℝ} (hc : Fintype.card ι * F ^ 2 < c) {γ : ℝ → ι → ℝ}
    (hγ : ∀ t, HasDerivAt γ (cutoffField σ F c (γ t)) t) (h0 : C0 (γ 0) ≤ c) :
    ∀ t, 0 ≤ t → C0 (γ t) ≤ c := by
  intro T hT
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hC0 : Continuous (fun x : ι → ℝ => C0 x) := (contDiff_C0 (n := 1)).continuous
  have key := image_le_of_deriv_right_lt_deriv_boundary' (f := fun t => C0 (γ t))
    (f' := fun t => 2 * ∑ k, γ t k * cutoffField σ F c (γ t) k)
    (a := 0) (b := T) (hC0.comp hcont).continuousOn
    (fun t _ => (hasDerivAt_C0_comp (hγ t)).hasDerivWithinAt)
    (B := fun _ => c) (B' := fun _ => 0) h0 continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _)
    (fun t _ heq => by
      have heq' : C0 (γ t) = c := heq
      have hge := C0_ge_shift (γ t) F
      rw [cutoffField_of_le σ F heq'.le, sum_mul_field]
      linarith)
  exact key ⟨hT, le_rfl⟩

/-! ### Global existence -/

/-- **Global existence.** For every initial state `x₀` the Lorenz-96 equations have a solution
`γ` with `γ 0 = x₀`, differentiable with `γ' = field ∘ γ` at every time `t ≥ 0`. -/
theorem exists_hasDerivAt_solution (x₀ : ι → ℝ) :
    ∃ γ : ℝ → ι → ℝ, γ 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivAt γ (field σ F (γ t)) t := by
  set c : ℝ := max (C0 x₀) (Fintype.card ι * F ^ 2) + 1 with hc
  obtain ⟨ε, hε, hloc⟩ := exists_local_cutoff σ F c
  obtain ⟨γ, h0, hγ⟩ := exists_global_of_uniform (contDiff_cutoffField σ F c) hε hloc x₀
  refine ⟨γ, h0, fun t ht => ?_⟩
  have hV : C0 (γ t) ≤ c :=
    C0_le_of_cutoff σ F
      (by have := le_max_right (C0 x₀) (Fintype.card ι * F ^ 2); linarith) hγ
      (by rw [h0]; have := le_max_left (C0 x₀) (Fintype.card ι * F ^ 2); linarith) t ht
  rw [← cutoffField_of_le σ F hV]
  exact hγ t

variable {σ F}

omit [Fintype ι] in
/-- A curve with the Lorenz-96 field as its derivative at every `t ≥ 0` is a solution in the
sense of `IsSolution`. -/
theorem isSolution_of_hasDerivAt {γ : ℝ → ι → ℝ}
    (h : ∀ t, 0 ≤ t → HasDerivAt γ (field σ F (γ t)) t) : IsSolution σ F γ :=
  fun t ht k => (hasDerivAt_pi.mp (h t ht) k).hasDerivWithinAt

omit [Fintype ι] in
/-- The vector-valued form of `IsSolution`. -/
theorem IsSolution.hasDerivWithinAt {x : ℝ → ι → ℝ} (hx : IsSolution σ F x) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt x (field σ F (x t)) (Ici 0) t :=
  hasDerivWithinAt_pi.mpr fun k => hx t ht k

variable (σ F)

/-- **Global existence**, stated with `IsSolution`. -/
theorem exists_solution (x₀ : ι → ℝ) : ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ IsSolution σ F x := by
  obtain ⟨γ, h0, hγ⟩ := exists_hasDerivAt_solution σ F x₀
  exact ⟨γ, h0, isSolution_of_hasDerivAt hγ⟩

variable {σ F}

/-! ### Uniqueness -/

/-- **Uniqueness.** Two solutions with the same initial state agree on `[0, ∞)`. -/
theorem IsSolution.eqOn {x y : ℝ → ι → ℝ} (hx : IsSolution σ F x) (hy : IsSolution σ F y)
    (h0 : x 0 = y 0) : EqOn x y (Ici 0) := by
  intro T hT
  have hT' : (0 : ℝ) ≤ T := hT
  set c : ℝ := max (C0 (x 0)) (Fintype.card ι * F ^ 2) with hc
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_field σ F c
  have key := ODE_solution_unique_of_mem_Icc_right (v := fun _ => field σ F)
    (s := fun _ => {u | C0 u ≤ c}) (K := K) (a := 0) (b := T) (fun _ _ => hK)
    (fun t ht => ((hx.hasDerivWithinAt ht.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun t ht => (hx.hasDerivWithinAt ht.1).mono (Ici_subset_Ici.mpr ht.1))
    (fun t ht => C0_le_max hx ht.1)
    (fun t ht => ((hy.hasDerivWithinAt ht.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun t ht => (hy.hasDerivWithinAt ht.1).mono (Ici_subset_Ici.mpr ht.1))
    (fun t ht => by
      have h := C0_le_max hy ht.1
      rw [← h0] at h
      exact h)
    h0
  exact key ⟨hT', le_rfl⟩

/-! ### The semiflow -/

variable (σ F)

/-- **The Lorenz-96 semiflow.** `flow σ F t u` is the state at time `t ≥ 0` of the unique
solution starting at `u`. (For `t < 0` the value is unspecified.) -/
noncomputable def flow (t : ℝ) (u : ι → ℝ) : ι → ℝ :=
  Classical.choose (exists_hasDerivAt_solution σ F u) t

theorem flow_zero (u : ι → ℝ) : flow σ F 0 u = u :=
  (Classical.choose_spec (exists_hasDerivAt_solution σ F u)).1

/-- The semiflow solves the Lorenz-96 equations. -/
theorem hasDerivAt_flow (u : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun τ => flow σ F τ u) (field σ F (flow σ F t u)) t :=
  (Classical.choose_spec (exists_hasDerivAt_solution σ F u)).2 t ht

theorem isSolution_flow (u : ι → ℝ) : IsSolution σ F (fun t => flow σ F t u) :=
  isSolution_of_hasDerivAt fun _ ht => hasDerivAt_flow σ F u ht

variable {σ F}

/-- Every solution is given by the semiflow. -/
theorem IsSolution.eq_flow {x : ℝ → ι → ℝ} (hx : IsSolution σ F x) {t : ℝ} (ht : 0 ≤ t) :
    x t = flow σ F t (x 0) :=
  hx.eqOn (isSolution_flow σ F (x 0)) (flow_zero σ F (x 0)).symm ht

variable (σ F)

/-- **Semigroup property.** `flow (s + t) = flow s ∘ flow t` for `s, t ≥ 0`. -/
theorem flow_add (u : ι → ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow σ F (s + t) u = flow σ F s (flow σ F t u) := by
  have hshift : IsSolution σ F (fun τ => flow σ F (τ + t) u) :=
    isSolution_of_hasDerivAt fun τ hτ =>
      (hasDerivAt_flow σ F u (add_nonneg hτ ht)).comp_add_const τ t
  have h := hshift.eq_flow hs
  simpa using h

/-- **Well-posedness.** For every initial state there is a solution on `[0, ∞)`, and every
solution with that initial state coincides with it there. -/
theorem wellposed (x₀ : ι → ℝ) :
    ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ IsSolution σ F x ∧
      ∀ y : ℝ → ι → ℝ, IsSolution σ F y → y 0 = x₀ → EqOn y x (Ici 0) := by
  refine ⟨fun t => flow σ F t x₀, flow_zero σ F x₀, isSolution_flow σ F x₀, fun y hy h0 => ?_⟩
  exact hy.eqOn (isSolution_flow σ F x₀) (h0.trans (flow_zero σ F x₀).symm)

end Lorenz96
