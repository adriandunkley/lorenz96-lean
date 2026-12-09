/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lorenz96.Existence
public import Lorenz96.Sharp

/-!
# The main theorems for the trajectory through an arbitrary initial state

`Lorenz96.Climate` and `Lorenz96.Stability` prove their statements for an arbitrary solution.
`Lorenz96.Existence` shows that every initial state has exactly one. This file puts the two
together, so that the main theorems carry no hypothesis about solutions, and shows that the
space–time mean is bounded and therefore has limit points.

* `abs_meanT_le`, `exists_limit_point`: the mean is bounded and has limit points.
* `flow_mean_bounds_of_nonneg`, `flow_mean_bounds_of_nonpos`: the bound on the mean state.
* `flow_tendsto_uniform`: global convergence for `-1/2 < F < 8/9`.
-/

@[expose] public section

open Set Filter Topology

namespace Lorenz96

variable {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι} {F : ℝ} {x : ℝ → ι → ℝ}

/-- The space–time mean is bounded: `|m_T| ≤ (N + R) / (2 N)` for every `T > 0`, where
`R = max (∑ x_k(0)²) (N F²)`. -/
theorem abs_meanT_le [Nonempty ι] (hx : IsSolution σ F x) {T : ℝ} (hT : 0 < T) :
    |meanT x T| ≤ (Fintype.card ι + radius F x) / (2 * Fintype.card ι) := by
  have hN := card_pos' (ι := ι)
  have hbound : ∀ t ∈ Set.uIoc 0 T, ‖S (x t)‖ ≤ (Fintype.card ι + radius F x) / 2 := by
    intro t ht
    rw [Set.uIoc_of_le hT.le] at ht
    rw [Real.norm_eq_abs]
    have h1 := abs_S_le (x t)
    have h2 : C0 (x t) ≤ radius F x := C0_le_max hx ht.1.le
    linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hint
  unfold meanT
  rw [abs_div, abs_of_pos (mul_pos hN hT), div_le_div_iff₀ (mul_pos hN hT) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hint (show (0 : ℝ) ≤ 2 * Fintype.card ι by positivity)]

/-- **Limit points exist.** Along every sequence of positive times there is a subsequence on
which the space–time mean converges. -/
theorem exists_limit_point [Nonempty ι] (hx : IsSolution σ F x) {T : ℕ → ℝ}
    (hT : ∀ n, 0 < T n) :
    ∃ M : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => meanT x (T (φ n))) atTop (𝓝 M) := by
  obtain ⟨M, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_Icc (-((Fintype.card ι + radius F x) / (2 * Fintype.card ι)))
      ((Fintype.card ι + radius F x) / (2 * Fintype.card ι)))
    (x := fun n => meanT x (T n)) (fun n => abs_le.mp (abs_meanT_le hx (hT n)))
  exact ⟨M, φ, hφ, hlim⟩

variable (σ F)

/-- **The mean state is never subcritical, `F ≥ 0`.** For every initial state `u`, every limit
point `M` of the space–time mean of the trajectory through `u` satisfies
`min F (8/9) ≤ M ≤ F`. -/
theorem flow_mean_bounds_of_nonneg [Nonempty ι] (hF : 0 ≤ F) (u : ι → ℝ) {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) {M : ℝ}
    (hM : Tendsto (fun n => meanT (fun t => flow σ F t u) (T n)) atTop (𝓝 M)) :
    min F (8 / 9) ≤ M ∧ M ≤ F :=
  mean_bounds_of_nonneg (isSolution_flow σ F u) hF hT hM

/-- **The mean state is never subcritical, `F ≤ 0`.** For every initial state `u`, every limit
point `M` of the space–time mean of the trajectory through `u` satisfies
`F ≤ M ≤ max F (-1/2)`. -/
theorem flow_mean_bounds_of_nonpos [Nonempty ι] (hF : F ≤ 0) (u : ι → ℝ) {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) {M : ℝ}
    (hM : Tendsto (fun n => meanT (fun t => flow σ F t u) (T n)) atTop (𝓝 M)) :
    F ≤ M ∧ M ≤ max F (-1 / 2) :=
  mean_bounds_of_nonpos (isSolution_flow σ F u) hF hT hM

/-- **Global stability.** For `-1/2 < F < 8/9` the trajectory through every initial state
converges to the uniform state. -/
theorem flow_tendsto_uniform (h1 : -1 / 2 < F) (h2 : F < 8 / 9) (u : ι → ℝ) (k : ι) :
    Tendsto (fun t => flow σ F t u k) atTop (𝓝 F) :=
  tendsto_uniform (isSolution_flow σ F u) h1 h2 k

end Lorenz96
