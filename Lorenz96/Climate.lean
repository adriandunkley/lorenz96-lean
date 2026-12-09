/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lorenz96.Stability

/-!
# Time averages: exact budgets and the bound on the mean state

For a solution `x` and `T > 0` let `meanT x T` be the average of `x_k(t)` over all sites and
over `0 ≤ t ≤ T`.

* `mean_budget`, `energy_budget`: the two exact budget identities.
* `energy_finite`, `upper_finite`, `lower_finite`: three inequalities for `meanT x T` whose
  error terms are boundary terms of size `O(1/T)`.
* `energy_explicit`, `upper_explicit`, `lower_explicit`: the same with explicit constants.
* `mean_limit`: every limit point `M` of `meanT x T` as `T → ∞` satisfies
  `0 ≤ M (F - M)`, `(F - M)(1 - 9M/8) ≤ 0` and `0 ≤ (F - M)(1 + 2M)`.
* `mean_bounds_of_nonneg`: for `F ≥ 0`, `min F (8/9) ≤ M ≤ F`.
* `mean_bounds_of_nonpos`: for `F ≤ 0`, `F ≤ M ≤ max F (-1/2)`.
-/

@[expose] public section

open Finset Set Filter Topology MeasureTheory

namespace Lorenz96

variable {ι : Type*} [Fintype ι] {σ : Equiv.Perm ι} {F : ℝ} {x : ℝ → ι → ℝ}

/-! ### Continuity and the derivative of the site sum -/

omit [Fintype ι] in
theorem continuousOn_coord (hx : IsSolution σ F x) (k : ι) :
    ContinuousOn (fun s => x s k) (Ici 0) :=
  fun t ht => (hx t ht k).continuousWithinAt

theorem continuousOn_S (hx : IsSolution σ F x) : ContinuousOn (fun s => S (x s)) (Ici 0) :=
  continuousOn_finsetSum _ fun k _ => continuousOn_coord hx k

theorem continuousOn_C0 (hx : IsSolution σ F x) : ContinuousOn (fun s => C0 (x s)) (Ici 0) :=
  continuousOn_finsetSum _ fun k _ => (continuousOn_coord hx k).pow 2

theorem continuousOn_C1 (hx : IsSolution σ F x) :
    ContinuousOn (fun s => C1 σ (x s)) (Ici 0) :=
  continuousOn_finsetSum _ fun k _ =>
    (continuousOn_coord hx k).mul (continuousOn_coord hx (σ k))

theorem continuousOn_C2 (hx : IsSolution σ F x) :
    ContinuousOn (fun s => C2 σ (x s)) (Ici 0) :=
  continuousOn_finsetSum _ fun k _ =>
    (continuousOn_coord hx k).mul (continuousOn_coord hx (σ (σ k)))

/-- Time derivative of the site sum along a solution. -/
theorem hasDeriv_S (hx : IsSolution σ F x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => S (x s))
      (C2 σ (x t) - C1 σ (x t) - S (x t) + Fintype.card ι * F) (Ici 0) t := by
  rw [← sum_field]
  exact HasDerivWithinAt.fun_sum fun k _ => hx t ht k

theorem continuousOn_dS (hx : IsSolution σ F x) :
    ContinuousOn (fun s => C2 σ (x s) - C1 σ (x s) - S (x s) + Fintype.card ι * F) (Ici 0) :=
  (((continuousOn_C2 hx).sub (continuousOn_C1 hx)).sub (continuousOn_S hx)).add continuousOn_const

theorem continuousOn_dC0 (hx : IsSolution σ F x) :
    ContinuousOn (fun s => 2 * (-C0 (x s) + F * S (x s))) (Ici 0) :=
  continuousOn_const.mul ((continuousOn_C0 hx).neg.add (continuousOn_const.mul (continuousOn_S hx)))

/-! ### Integrating a differential inequality -/

/-- If `Φ' ≤ a + b g` on `[0, ∞)` then `Φ T - Φ 0 ≤ a T + b ∫₀ᵀ g`. -/
theorem sub_le_of_deriv_le {Φ Φ' g : ℝ → ℝ} {a b T : ℝ} (hT : 0 ≤ T)
    (hΦ : ∀ t, 0 ≤ t → HasDerivWithinAt Φ (Φ' t) (Ici 0) t)
    (hΦ' : ContinuousOn Φ' (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hle : ∀ t, 0 ≤ t → Φ' t ≤ a + b * g t) :
    Φ T - Φ 0 ≤ a * T + b * ∫ t in (0 : ℝ)..T, g t := by
  have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  have hΦ'i : IntervalIntegrable Φ' volume 0 T :=
    (hΦ'.mono hsub).intervalIntegrable_of_Icc hT
  have hgi : IntervalIntegrable g volume 0 T := (hg.mono hsub).intervalIntegrable_of_Icc hT
  have hftc : ∫ t in (0 : ℝ)..T, Φ' t = Φ T - Φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
      (fun t ht => ((hΦ t ht.1).continuousWithinAt).mono hsub)
      (fun t ht => (hΦ t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)) hΦ'i
  have hai : IntervalIntegrable (fun _ : ℝ => a) volume 0 T := intervalIntegrable_const
  have hmono : ∫ t in (0 : ℝ)..T, Φ' t ≤ ∫ t in (0 : ℝ)..T, (a + b * g t) :=
    intervalIntegral.integral_mono_on hT hΦ'i (hai.add (hgi.const_mul b))
      (fun t ht => hle t ht.1)
  have hlin : ∫ t in (0 : ℝ)..T, (a + b * g t) = a * T + b * ∫ t in (0 : ℝ)..T, g t := by
    rw [intervalIntegral.integral_add hai (hgi.const_mul b), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul]
    simp [mul_comm]
  linarith

/-- If `a + b g ≤ Φ'` on `[0, ∞)` then `a T + b ∫₀ᵀ g ≤ Φ T - Φ 0`. -/
theorem le_sub_of_le_deriv {Φ Φ' g : ℝ → ℝ} {a b T : ℝ} (hT : 0 ≤ T)
    (hΦ : ∀ t, 0 ≤ t → HasDerivWithinAt Φ (Φ' t) (Ici 0) t)
    (hΦ' : ContinuousOn Φ' (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hle : ∀ t, 0 ≤ t → a + b * g t ≤ Φ' t) :
    a * T + b * ∫ t in (0 : ℝ)..T, g t ≤ Φ T - Φ 0 := by
  have h := sub_le_of_deriv_le (Φ := fun t => -Φ t) (Φ' := fun t => -Φ' t) (g := g)
    (a := -a) (b := -b) hT (fun t ht => (hΦ t ht).neg) hΦ'.neg hg
    (fun t ht => by have := hle t ht; linarith)
  linarith

/-! ### Exact budgets -/

/-- **Mean budget**: `∫ (C1 - C2) = N F T - ∫ S - (S(T) - S(0))`. -/
theorem mean_budget (hx : IsSolution σ F x) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, (C1 σ (x t) - C2 σ (x t))
      = Fintype.card ι * F * T - (∫ t in (0 : ℝ)..T, S (x t)) - (S (x T) - S (x 0)) := by
  have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  have hD : IntervalIntegrable (fun t => C1 σ (x t) - C2 σ (x t)) volume 0 T :=
    (((continuousOn_C1 hx).sub (continuousOn_C2 hx)).mono hsub).intervalIntegrable_of_Icc hT
  have hS : IntervalIntegrable (fun t => S (x t)) volume 0 T :=
    ((continuousOn_S hx).mono hsub).intervalIntegrable_of_Icc hT
  have hc : IntervalIntegrable (fun _ : ℝ => (Fintype.card ι : ℝ) * F) volume 0 T :=
    intervalIntegrable_const
  have hftc : ∫ t in (0 : ℝ)..T, (C2 σ (x t) - C1 σ (x t) - S (x t) + Fintype.card ι * F)
      = S (x T) - S (x 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
      (fun t ht => ((hasDeriv_S hx ht.1).continuousWithinAt).mono hsub)
      (fun t ht => (hasDeriv_S hx ht.1.le).hasDerivAt (Ici_mem_nhds ht.1))
      (((continuousOn_dS hx).mono hsub).intervalIntegrable_of_Icc hT)
  have hftc' : ∫ t in (0 : ℝ)..T, ((-(C1 σ (x t) - C2 σ (x t)) - S (x t)) + Fintype.card ι * F)
      = S (x T) - S (x 0) := by
    rw [← hftc]; congr 1; funext t; ring
  have e2 : ∫ t in (0 : ℝ)..T, ((-(C1 σ (x t) - C2 σ (x t)) - S (x t)) + Fintype.card ι * F)
      = (∫ t in (0 : ℝ)..T, (-(C1 σ (x t) - C2 σ (x t)) - S (x t)))
        + ∫ _ in (0 : ℝ)..T, (Fintype.card ι : ℝ) * F :=
    intervalIntegral.integral_add (hD.neg.sub hS) hc
  have e3 : ∫ t in (0 : ℝ)..T, (-(C1 σ (x t) - C2 σ (x t)) - S (x t))
      = (∫ t in (0 : ℝ)..T, -(C1 σ (x t) - C2 σ (x t))) - ∫ t in (0 : ℝ)..T, S (x t) :=
    intervalIntegral.integral_sub hD.neg hS
  have e4 : ∫ t in (0 : ℝ)..T, -(C1 σ (x t) - C2 σ (x t))
      = -∫ t in (0 : ℝ)..T, (C1 σ (x t) - C2 σ (x t)) := intervalIntegral.integral_neg
  have e5 : ∫ _ in (0 : ℝ)..T, (Fintype.card ι : ℝ) * F = Fintype.card ι * F * T := by
    rw [intervalIntegral.integral_const]; simp [mul_comm]
  linarith

/-- **Energy budget**: `∫ C0 = F ∫ S - (C0(T) - C0(0)) / 2`. -/
theorem energy_budget (hx : IsSolution σ F x) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, C0 (x t)
      = F * (∫ t in (0 : ℝ)..T, S (x t)) - (C0 (x T) - C0 (x 0)) / 2 := by
  have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  have hC : IntervalIntegrable (fun t => C0 (x t)) volume 0 T :=
    ((continuousOn_C0 hx).mono hsub).intervalIntegrable_of_Icc hT
  have hS : IntervalIntegrable (fun t => S (x t)) volume 0 T :=
    ((continuousOn_S hx).mono hsub).intervalIntegrable_of_Icc hT
  have hftc : ∫ t in (0 : ℝ)..T, 2 * (-C0 (x t) + F * S (x t)) = C0 (x T) - C0 (x 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
      (fun t ht => ((hasDeriv_C0 hx ht.1).continuousWithinAt).mono hsub)
      (fun t ht => (hasDeriv_C0 hx ht.1.le).hasDerivAt (Ici_mem_nhds ht.1))
      (((continuousOn_dC0 hx).mono hsub).intervalIntegrable_of_Icc hT)
  have e1 : ∫ t in (0 : ℝ)..T, 2 * (-C0 (x t) + F * S (x t))
      = 2 * ∫ t in (0 : ℝ)..T, (-C0 (x t) + F * S (x t)) :=
    intervalIntegral.integral_const_mul 2 _
  have e2 : ∫ t in (0 : ℝ)..T, (-C0 (x t) + F * S (x t))
      = (∫ t in (0 : ℝ)..T, -C0 (x t)) + ∫ t in (0 : ℝ)..T, F * S (x t) :=
    intervalIntegral.integral_add hC.neg (hS.const_mul F)
  have e3 : ∫ t in (0 : ℝ)..T, -C0 (x t) = -∫ t in (0 : ℝ)..T, C0 (x t) :=
    intervalIntegral.integral_neg
  have e4 : ∫ t in (0 : ℝ)..T, F * S (x t) = F * ∫ t in (0 : ℝ)..T, S (x t) :=
    intervalIntegral.integral_const_mul F _
  linarith

/-! ### The mean over space and time -/

/-- Average of `x_k(t)` over all sites and over `0 ≤ t ≤ T`. -/
noncomputable def meanT (x : ℝ → ι → ℝ) (T : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, S (x t)) / (Fintype.card ι * T)

theorem card_pos' [Nonempty ι] : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos

theorem integral_S_eq [Nonempty ι] (x : ℝ → ι → ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T, S (x t) = Fintype.card ι * T * meanT x T := by
  have h : (Fintype.card ι : ℝ) * T ≠ 0 := (mul_pos card_pos' hT).ne'
  unfold meanT; field_simp

/-- Energy inequality: `C0(T) - C0(0) ≤ 2 N T · m (F - m)` with `m = meanT x T`. -/
theorem energy_finite [Nonempty ι] (hx : IsSolution σ F x) {T : ℝ} (hT : 0 < T) :
    C0 (x T) - C0 (x 0) ≤ 2 * (Fintype.card ι * T) * (meanT x T * (F - meanT x T)) := by
  have h := sub_le_of_deriv_le (Φ := fun s => C0 (x s))
    (Φ' := fun s => 2 * (-C0 (x s) + F * S (x s))) (g := fun s => S (x s))
    (a := 2 * Fintype.card ι * meanT x T ^ 2) (b := 2 * F - 4 * meanT x T) hT.le
    (fun t ht => hasDeriv_C0 hx ht) (continuousOn_dC0 hx) (continuousOn_S hx)
    (fun t _ => by have := C0_ge_shift (x t) (meanT x T); linarith)
  rw [integral_S_eq x hT] at h
  linarith

/-- **Upper-side inequality** for the mean `m = meanT x T`:
`N T (F - m)(1 - 9m/8) ≤ (S(T) - S(0)) - (9/16)(C0(T) - C0(0))`. -/
theorem upper_finite [Nonempty ι] (hx : IsSolution σ F x) {T : ℝ} (hT : 0 < T) :
    Fintype.card ι * T * ((F - meanT x T) * (1 - 9 / 8 * meanT x T))
      ≤ (S (x T) - S (x 0)) - 9 / 16 * (C0 (x T) - C0 (x 0)) := by
  have h := le_sub_of_le_deriv (Φ := fun s => S (x s) - 9 / 16 * C0 (x s))
    (Φ' := fun s => (C2 σ (x s) - C1 σ (x s) - S (x s) + Fintype.card ι * F)
      - 9 / 16 * (2 * (-C0 (x s) + F * S (x s)))) (g := fun s => S (x s))
    (a := Fintype.card ι * F - 9 / 8 * Fintype.card ι * meanT x T ^ 2)
    (b := 9 / 4 * meanT x T - 1 - 9 / 8 * F) hT.le
    (fun t ht => (hasDeriv_S hx ht).sub ((hasDeriv_C0 hx ht).const_mul (9 / 16)))
    ((continuousOn_dS hx).sub (continuousOn_const.mul (continuousOn_dC0 hx)))
    (continuousOn_S hx)
    (fun t _ => by have := corr_le_shift σ (x t) (meanT x T); linarith)
  rw [integral_S_eq x hT] at h
  linarith

/-- **Lower-side inequality** for the mean `m = meanT x T`:
`(S(T) - S(0)) + (C0(T) - C0(0)) ≤ N T (F - m)(1 + 2m)`. -/
theorem lower_finite [Nonempty ι] (hx : IsSolution σ F x) {T : ℝ} (hT : 0 < T) :
    (S (x T) - S (x 0)) + (C0 (x T) - C0 (x 0))
      ≤ Fintype.card ι * T * ((F - meanT x T) * (1 + 2 * meanT x T)) := by
  have h := sub_le_of_deriv_le (Φ := fun s => S (x s) + C0 (x s))
    (Φ' := fun s => (C2 σ (x s) - C1 σ (x s) - S (x s) + Fintype.card ι * F)
      + 2 * (-C0 (x s) + F * S (x s))) (g := fun s => S (x s))
    (a := Fintype.card ι * F + 2 * Fintype.card ι * meanT x T ^ 2)
    (b := 2 * F - 4 * meanT x T - 1) hT.le
    (fun t ht => (hasDeriv_S hx ht).add (hasDeriv_C0 hx ht))
    ((continuousOn_dS hx).add (continuousOn_dC0 hx)) (continuousOn_S hx)
    (fun t _ => by have := neg_le_corr_shift σ (x t) (meanT x T); linarith)
  rw [integral_S_eq x hT] at h
  linarith

/-! ### Explicit `O(1/T)` error terms -/

/-- `|S| ≤ (N + C0) / 2`. -/
theorem abs_S_le (x : ι → ℝ) : |S x| ≤ (Fintype.card ι + C0 x) / 2 := by
  have h1 := C0_ge_shift x 1
  have h2 := C0_ge_shift x (-1)
  rw [abs_le]; constructor <;> linarith

/-- The radius used in the explicit bounds: `max (∑ x_k(0)²) (N F²)`. -/
noncomputable def radius (F : ℝ) (x : ℝ → ι → ℝ) : ℝ :=
  max (C0 (x 0)) (Fintype.card ι * F ^ 2)

theorem radius_nonneg (F : ℝ) (x : ℝ → ι → ℝ) : 0 ≤ radius F x :=
  le_trans (C0_nonneg (x 0)) (le_max_left _ _)

theorem energy_explicit [Nonempty ι] (hx : IsSolution σ F x) {T : ℝ} (hT : 0 < T) :
    -radius F x ≤ 2 * (Fintype.card ι * T) * (meanT x T * (F - meanT x T)) := by
  have h := energy_finite hx hT
  have h0 : C0 (x 0) ≤ radius F x := le_max_left _ _
  have hTn := C0_nonneg (x T)
  linarith

theorem upper_explicit [Nonempty ι] (hx : IsSolution σ F x) {T : ℝ} (hT : 0 < T) :
    Fintype.card ι * T * ((F - meanT x T) * (1 - 9 / 8 * meanT x T))
      ≤ Fintype.card ι + 25 / 16 * radius F x := by
  have h := upper_finite hx hT
  have hR0 : C0 (x 0) ≤ radius F x := le_max_left _ _
  have hRT : C0 (x T) ≤ radius F x := C0_le_max hx hT.le
  have hST := abs_le.mp (abs_S_le (x T))
  have hS0 := abs_le.mp (abs_S_le (x 0))
  have hTn := C0_nonneg (x T)
  have h0n := C0_nonneg (x 0)
  linarith [hST.2, hS0.1]

theorem lower_explicit [Nonempty ι] (hx : IsSolution σ F x) {T : ℝ} (hT : 0 < T) :
    -(Fintype.card ι + 2 * radius F x)
      ≤ Fintype.card ι * T * ((F - meanT x T) * (1 + 2 * meanT x T)) := by
  have h := lower_finite hx hT
  have hR0 : C0 (x 0) ≤ radius F x := le_max_left _ _
  have hRT : C0 (x T) ≤ radius F x := C0_le_max hx hT.le
  have hST := abs_le.mp (abs_S_le (x T))
  have hS0 := abs_le.mp (abs_S_le (x 0))
  have hTn := C0_nonneg (x T)
  have h0n := C0_nonneg (x 0)
  linarith [hST.1, hS0.2]

/-! ### Limit points of the mean -/

private theorem tendsto_const_div_card_mul [Nonempty ι] {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) (K : ℝ) :
    Tendsto (fun n => K / (Fintype.card ι * T n)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (hT.const_mul_atTop card_pos')

/-- **Every limit point of the mean is constrained by three quadratic inequalities.** -/
theorem mean_limit [Nonempty ι] (hx : IsSolution σ F x) {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) {M : ℝ}
    (hM : Tendsto (fun n => meanT x (T n)) atTop (𝓝 M)) :
    0 ≤ M * (F - M) ∧ (F - M) * (1 - 9 / 8 * M) ≤ 0 ∧ 0 ≤ (F - M) * (1 + 2 * M) := by
  have hpos : ∀ᶠ n in atTop, 0 < T n := hT.eventually_gt_atTop 0
  have hFM : Tendsto (fun n => F - meanT x (T n)) atTop (𝓝 (F - M)) :=
    tendsto_const_nhds.sub hM
  refine ⟨?_, ?_, ?_⟩
  · have hL : Tendsto (fun n => meanT x (T n) * (F - meanT x (T n))) atTop
        (𝓝 (M * (F - M))) := hM.mul hFM
    have hR := tendsto_const_div_card_mul (ι := ι) hT (-radius F x / 2)
    refine le_of_tendsto_of_tendsto hR hL ?_
    filter_upwards [hpos] with n hn
    have h := energy_explicit hx hn
    have hNT : (0 : ℝ) < Fintype.card ι * T n := mul_pos card_pos' hn
    rw [div_le_iff₀ hNT]; linarith
  · have hL : Tendsto (fun n => (F - meanT x (T n)) * (1 - 9 / 8 * meanT x (T n))) atTop
        (𝓝 ((F - M) * (1 - 9 / 8 * M))) :=
      hFM.mul (tendsto_const_nhds.sub (hM.const_mul (9 / 8)))
    have hR := tendsto_const_div_card_mul (ι := ι) hT (Fintype.card ι + 25 / 16 * radius F x)
    refine le_of_tendsto_of_tendsto hL hR ?_
    filter_upwards [hpos] with n hn
    have h := upper_explicit hx hn
    have hNT : (0 : ℝ) < Fintype.card ι * T n := mul_pos card_pos' hn
    rw [le_div_iff₀ hNT]; linarith
  · have hL : Tendsto (fun n => (F - meanT x (T n)) * (1 + 2 * meanT x (T n))) atTop
        (𝓝 ((F - M) * (1 + 2 * M))) :=
      hFM.mul (tendsto_const_nhds.add (hM.const_mul 2))
    have hR := tendsto_const_div_card_mul (ι := ι) hT (-(Fintype.card ι + 2 * radius F x))
    refine le_of_tendsto_of_tendsto hR hL ?_
    filter_upwards [hpos] with n hn
    have h := lower_explicit hx hn
    have hNT : (0 : ℝ) < Fintype.card ι * T n := mul_pos card_pos' hn
    rw [div_le_iff₀ hNT]; linarith

/-- Arithmetic behind the bound for `F ≥ 0`. -/
theorem bounds_of_nonneg {F M : ℝ} (hF : 0 ≤ F) (h1 : 0 ≤ M * (F - M))
    (h2 : (F - M) * (1 - 9 / 8 * M) ≤ 0) : min F (8 / 9) ≤ M ∧ M ≤ F := by
  have hMF : M ≤ F := by
    by_contra h; push Not at h
    nlinarith
  refine ⟨?_, hMF⟩
  rcases eq_or_lt_of_le hMF with h | h
  · rw [h]; exact min_le_left _ _
  · have : 1 - 9 / 8 * M ≤ 0 := by
      by_contra h'; push Not at h'
      nlinarith
    exact le_trans (min_le_right _ _) (by linarith)

/-- Arithmetic behind the bound for `F ≤ 0`. -/
theorem bounds_of_nonpos {F M : ℝ} (hF : F ≤ 0) (h1 : 0 ≤ M * (F - M))
    (h3 : 0 ≤ (F - M) * (1 + 2 * M)) : F ≤ M ∧ M ≤ max F (-1 / 2) := by
  have hFM : F ≤ M := by
    by_contra h; push Not at h
    nlinarith
  refine ⟨hFM, ?_⟩
  rcases eq_or_lt_of_le hFM with h | h
  · rw [← h]; exact le_max_left _ _
  · have : 1 + 2 * M ≤ 0 := by
      by_contra h'; push Not at h'
      nlinarith
    exact le_trans (by linarith) (le_max_right _ _)

/-- **The mean state is never subcritical, `F ≥ 0`.** Every limit point `M` of the space–time
mean of every solution satisfies `min F (8/9) ≤ M ≤ F`. -/
theorem mean_bounds_of_nonneg [Nonempty ι] (hx : IsSolution σ F x) (hF : 0 ≤ F) {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) {M : ℝ}
    (hM : Tendsto (fun n => meanT x (T n)) atTop (𝓝 M)) : min F (8 / 9) ≤ M ∧ M ≤ F := by
  obtain ⟨h1, h2, _⟩ := mean_limit hx hT hM
  exact bounds_of_nonneg hF h1 h2

/-- **The mean state is never subcritical, `F ≤ 0`.** Every limit point `M` of the space–time
mean of every solution satisfies `F ≤ M ≤ max F (-1/2)`. -/
theorem mean_bounds_of_nonpos [Nonempty ι] (hx : IsSolution σ F x) (hF : F ≤ 0) {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) {M : ℝ}
    (hM : Tendsto (fun n => meanT x (T n)) atTop (𝓝 M)) : F ≤ M ∧ M ≤ max F (-1 / 2) := by
  obtain ⟨h1, _, h3⟩ := mean_limit hx hT hM
  exact bounds_of_nonpos hF h1 h3

/-- Variance bound just above onset: if `8/9 ≤ M` and `F ≤ 16/9` then
`M (F - M) ≤ (8/9)(F - 8/9)`. -/
theorem variance_bound {F M : ℝ} (h1 : 8 / 9 ≤ M) (h3 : F ≤ 16 / 9) :
    M * (F - M) ≤ 8 / 9 * (F - 8 / 9) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show (0 : ℝ) ≤ M + 8 / 9 - F by linarith)]

end Lorenz96
