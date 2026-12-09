/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lorenz96.Spectral

/-!
# Global stability of the uniform state and the absorbing ball

* `decay_of_deriv_le`: comparison lemma for `V' ≤ -a V` on `[0, ∞)`.
* `stable_of_nonneg`, `stable_of_nonpos`: for every solution and every `t ≥ 0`,
  `‖x(t) - F‖² ≤ exp(-2 μ t) ‖x(0) - F‖²` with `μ = 1 - 9F/8` (`F ≥ 0`) or `μ = 1 + 2F`
  (`F ≤ 0`). The rate is positive exactly for `-1/2 < F < 8/9`.
* `tendsto_uniform`: convergence of every solution to the uniform state in that range.
* `equilibrium_unique`: no other equilibrium in that range.
* `absorbing`, `C0_le_max`: the absorbing ball `∑ x_k² ≤ N F²`.
-/

@[expose] public section

open Finset Set Filter Topology

namespace Lorenz96

variable {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι} {F : ℝ} {x : ℝ → ι → ℝ}

/-- Comparison lemma: `V' ≤ -a V` on `[0, ∞)` gives `V t ≤ exp (-a t) V 0`. -/
theorem decay_of_deriv_le {V V' : ℝ → ℝ} {a : ℝ}
    (hV : ∀ t, 0 ≤ t → HasDerivWithinAt V (V' t) (Ici 0) t)
    (hle : ∀ t, 0 ≤ t → V' t ≤ -a * V t) :
    ∀ t, 0 ≤ t → V t ≤ Real.exp (-a * t) * V 0 := by
  intro t ht
  have hg : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => Real.exp (a * s) * V s)
      (Real.exp (a * s) * a * V s + Real.exp (a * s) * V' s) (Ici 0) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (a * s)) (Real.exp (a * s) * a) s := by
      have := ((hasDerivAt_id s).const_mul a).exp
      simpa using this
    exact h1.hasDerivWithinAt.mul (hV s hs)
  have hanti : AntitoneOn (fun s => Real.exp (a * s) * V s) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro s hs; exact (hg s hs).continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      exact ((hg s hs.le).hasDerivAt (Ici_mem_nhds hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [((hg s hs.le).hasDerivAt (Ici_mem_nhds hs)).deriv]
      have h2 : Real.exp (a * s) * (a * V s + V' s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hle s hs.le])
      linarith
  have h3 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [mul_zero, Real.exp_zero, one_mul] at h3
  have hpos := Real.exp_pos (a * t)
  have h4 : Real.exp (-a * t) * Real.exp (a * t) = 1 := by
    rw [← Real.exp_add]; simp
  calc V t = Real.exp (-a * t) * (Real.exp (a * t) * V t) := by
        rw [← mul_assoc, h4, one_mul]
    _ ≤ Real.exp (-a * t) * V 0 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

/-- Time derivative of `∑ (x_k - c)²` along a solution. -/
theorem hasDeriv_C0_sub (hx : IsSolution σ F x) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => C0 (fun k => x s k - c))
      (2 * ∑ k, (x t k - c) * field σ F (x t) k) (Ici 0) t := by
  have h : ∀ k ∈ (univ : Finset ι), HasDerivWithinAt (fun s => (x s k - c) ^ 2)
      (2 * ((x t k - c) * field σ F (x t) k)) (Ici 0) t := by
    intro k _
    have h1 := ((hx t ht k).sub_const c).fun_pow 2
    refine h1.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  rw [Finset.mul_sum]
  exact HasDerivWithinAt.fun_sum h

/-- Time derivative of `∑ x_k²` along a solution. -/
theorem hasDeriv_C0 (hx : IsSolution σ F x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => C0 (x s)) (2 * (-C0 (x t) + F * S (x t))) (Ici 0) t := by
  have h := hasDeriv_C0_sub hx 0 ht
  simp only [sub_zero] at h
  rw [← sum_mul_field σ F (x t)]; exact h

/-- Energy budget of the deviation from the uniform state. -/
theorem sum_dev_mul_field (σ : Equiv.Perm ι) (F : ℝ) (x : ι → ℝ) :
    ∑ k, (x k - F) * field σ F x k
      = F * (C1 σ (fun k => x k - F) - C2 σ (fun k => x k - F)) - C0 (fun k => x k - F) := by
  have pt : ∀ k, (x k - F) * field σ F x k
      = (x k - F) * adv σ (fun k => x k - F) k + F * ((x k - F) * (x (σ k) - F))
        - F * ((x k - F) * (x (σ.symm (σ.symm k)) - F)) - (x k - F) ^ 2 := by
    intro k; simp only [field, adv]; ring
  have h1 := sum_mul_adv σ (fun k => x k - F)
  have h2 := sum_mul_symm_symm σ (fun k => x k - F)
  simp only [pt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, h2]; unfold C1 C0; ring

theorem dev_rate_of_nonneg (σ : Equiv.Perm ι) (hF : 0 ≤ F) (x : ι → ℝ) :
    2 * ∑ k, (x k - F) * field σ F x k ≤ -(2 * (1 - 9 / 8 * F)) * C0 (fun k => x k - F) := by
  rw [sum_dev_mul_field]
  have h := mul_le_mul_of_nonneg_left (corr_le σ (fun k => x k - F)) hF
  linarith

theorem dev_rate_of_nonpos (σ : Equiv.Perm ι) (hF : F ≤ 0) (x : ι → ℝ) :
    2 * ∑ k, (x k - F) * field σ F x k ≤ -(2 * (1 + 2 * F)) * C0 (fun k => x k - F) := by
  rw [sum_dev_mul_field]
  have h := mul_le_mul_of_nonpos_left (neg_le_corr σ (fun k => x k - F)) hF
  linarith

/-- **Global stability, `F ≥ 0`.** Every solution satisfies
`‖x(t) - F‖² ≤ exp(-2(1 - 9F/8) t) ‖x(0) - F‖²`. The rate is positive for `F < 8/9`. -/
theorem stable_of_nonneg (hx : IsSolution σ F x) (hF : 0 ≤ F) {t : ℝ} (ht : 0 ≤ t) :
    C0 (fun k => x t k - F)
      ≤ Real.exp (-(2 * (1 - 9 / 8 * F)) * t) * C0 (fun k => x 0 k - F) :=
  decay_of_deriv_le (fun _ hs => hasDeriv_C0_sub hx F hs)
    (fun s _ => dev_rate_of_nonneg σ hF (x s)) t ht

/-- **Global stability, `F ≤ 0`.** Every solution satisfies
`‖x(t) - F‖² ≤ exp(-2(1 + 2F) t) ‖x(0) - F‖²`. The rate is positive for `F > -1/2`. -/
theorem stable_of_nonpos (hx : IsSolution σ F x) (hF : F ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    C0 (fun k => x t k - F)
      ≤ Real.exp (-(2 * (1 + 2 * F)) * t) * C0 (fun k => x 0 k - F) :=
  decay_of_deriv_le (fun _ hs => hasDeriv_C0_sub hx F hs)
    (fun s _ => dev_rate_of_nonpos σ hF (x s)) t ht

/-- In the range `-1/2 < F < 8/9` there is a positive rate `μ` with
`‖x(t) - F‖² ≤ exp(-2 μ t) ‖x(0) - F‖²` for every solution. -/
theorem stable (hx : IsSolution σ F x) (h1 : -1 / 2 < F) (h2 : F < 8 / 9) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ t, 0 ≤ t →
      C0 (fun k => x t k - F) ≤ Real.exp (-(2 * μ) * t) * C0 (fun k => x 0 k - F) := by
  rcases le_total 0 F with hF | hF
  · exact ⟨1 - 9 / 8 * F, by linarith, fun t ht => stable_of_nonneg hx hF ht⟩
  · exact ⟨1 + 2 * F, by linarith, fun t ht => stable_of_nonpos hx hF ht⟩

/-- **Convergence.** For `-1/2 < F < 8/9` every solution tends to the uniform state. -/
theorem tendsto_uniform (hx : IsSolution σ F x) (h1 : -1 / 2 < F) (h2 : F < 8 / 9) (k : ι) :
    Tendsto (fun t => x t k) atTop (𝓝 F) := by
  obtain ⟨μ, hμ, hdec⟩ := stable hx h1 h2
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(2 * μ) * t) * C0 (fun k => x 0 k - F))
      atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => -(2 * μ) * t) atTop atBot := by
      have h0 : Tendsto (fun t : ℝ => 2 * μ * t) atTop atTop :=
        Tendsto.const_mul_atTop (show (0 : ℝ) < 2 * μ by linarith) tendsto_id
      simpa [neg_mul, Function.comp_def] using tendsto_neg_atTop_atBot.comp h0
    have h' := (Real.tendsto_exp_atBot.comp h).mul_const (C0 (fun k => x 0 k - F))
    simpa using h'
  have hsq : Tendsto (fun t => (x t k - F) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun t => sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    refine le_trans ?_ (hdec t ht)
    exact Finset.single_le_sum (f := fun k => (x t k - F) ^ 2)
      (fun i _ => sq_nonneg _) (mem_univ k)
  have habs : Tendsto (fun t => |x t k - F|) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using h
  have h0 : Tendsto (fun t => x t k - F) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
  simpa using h0.add_const F

/-- **Uniqueness of the equilibrium.** For `-1/2 < F < 8/9` the uniform state is the only
zero of the vector field. -/
theorem equilibrium_unique (σ : Equiv.Perm ι) (h1 : -1 / 2 < F) (h2 : F < 8 / 9)
    {x : ι → ℝ} (hx : ∀ k, field σ F x k = 0) (k : ι) : x k = F := by
  have hsum : ∑ k, (x k - F) * field σ F x k = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [hx k, mul_zero]
  have hC := C0_nonneg (fun k => x k - F)
  have hzero : C0 (fun k => x k - F) = 0 := by
    rcases le_total 0 F with hF | hF
    · have h := dev_rate_of_nonneg σ hF x
      rw [hsum] at h; nlinarith
    · have h := dev_rate_of_nonpos σ hF x
      rw [hsum] at h; nlinarith
  have := eq_zero_of_C0_eq_zero hzero k
  linarith

/-- **Absorbing ball.** `∑ x_k² - N F²` decays at least like `exp(-t)`. -/
theorem absorbing (hx : IsSolution σ F x) {t : ℝ} (ht : 0 ≤ t) :
    C0 (x t) - Fintype.card ι * F ^ 2
      ≤ Real.exp (-t) * (C0 (x 0) - Fintype.card ι * F ^ 2) := by
  have h := decay_of_deriv_le (V := fun s => C0 (x s) - Fintype.card ι * F ^ 2)
    (V' := fun s => 2 * (-C0 (x s) + F * S (x s))) (a := 1)
    (fun s hs => (hasDeriv_C0 hx hs).sub_const _)
    (fun s _ => by have := C0_ge_shift (x s) F; linarith) t ht
  simpa using h

/-- The energy never exceeds the larger of its initial value and `N F²`. -/
theorem C0_le_max (hx : IsSolution σ F x) {t : ℝ} (ht : 0 ≤ t) :
    C0 (x t) ≤ max (C0 (x 0)) (Fintype.card ι * F ^ 2) := by
  have h := absorbing hx ht
  have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp := Real.exp_pos (-t)
  rcases le_total (C0 (x 0)) (Fintype.card ι * F ^ 2) with h0 | h0
  · have : Real.exp (-t) * (C0 (x 0) - Fintype.card ι * F ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)
    exact le_trans (by linarith) (le_max_right _ _)
  · have : Real.exp (-t) * (C0 (x 0) - Fintype.card ι * F ^ 2)
        ≤ 1 * (C0 (x 0) - Fintype.card ι * F ^ 2) :=
      mul_le_mul_of_nonneg_right he (by linarith)
    exact le_trans (by linarith) (le_max_left _ _)

end Lorenz96
