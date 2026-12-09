/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lorenz96.Basic

/-!
# The two-sided bound `-2 C0 ≤ C1 - C2 ≤ (9/8) C0`

Both bounds are sums of squares with rational coefficients, valid on every ring.
The constants are the extreme values of the symbol `cos θ - cos 2θ`:
`9/8` at `cos θ = 1/4` and `-2` at `θ = π`.
-/

@[expose] public section

open Finset

namespace Lorenz96

variable {ι : Type*} [Fintype ι]

private theorem shifted_sums (σ : Equiv.Perm ι) (y : ι → ℝ) :
    (∑ k, y (σ k) ^ 2 = C0 y) ∧ (∑ k, y (σ (σ k)) ^ 2 = C0 y) ∧
    (∑ k, y (σ k) * y (σ (σ k)) = C1 σ y) := by
  have h1 : ∑ k, y (σ k) ^ 2 = C0 y := sum_shift σ (fun k => y k ^ 2)
  refine ⟨h1, ?_, sum_shift σ (fun k => y k * y (σ k))⟩
  rw [← h1]; exact sum_shift σ (fun k => y (σ k) ^ 2)

/-- Upper bound as an identity: the defect is one half of a sum of squares. -/
theorem upper_identity (σ : Equiv.Perm ι) (y : ι → ℝ) :
    9 / 8 * C0 y - (C1 σ y - C2 σ y)
      = 1 / 2 * ∑ k, (y k - 1 / 2 * y (σ k) + y (σ (σ k))) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := shifted_sums σ y
  have expand : ∑ k, (y k - 1 / 2 * y (σ k) + y (σ (σ k))) ^ 2
      = C0 y + 1 / 4 * ∑ k, y (σ k) ^ 2 + ∑ k, y (σ (σ k)) ^ 2 - C1 σ y
        - ∑ k, y (σ k) * y (σ (σ k)) + 2 * C2 σ y := by
    unfold C0 C1 C2
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [expand, h1, h2, h3]; ring

/-- Lower bound as an identity: the defect is a sum of squares. -/
theorem lower_identity (σ : Equiv.Perm ι) (y : ι → ℝ) :
    2 * C0 y + (C1 σ y - C2 σ y)
      = ∑ k, (3 / 4 * (y k + 1 / 3 * y (σ k) - 2 / 3 * y (σ (σ k))) ^ 2
          + 5 / 12 * (y (σ k) + y (σ (σ k))) ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := shifted_sums σ y
  have expand : ∑ k, (3 / 4 * (y k + 1 / 3 * y (σ k) - 2 / 3 * y (σ (σ k))) ^ 2
          + 5 / 12 * (y (σ k) + y (σ (σ k))) ^ 2)
      = 3 / 4 * C0 y + 1 / 2 * ∑ k, y (σ k) ^ 2 + 3 / 4 * ∑ k, y (σ (σ k)) ^ 2
        + 1 / 2 * C1 σ y + 1 / 2 * ∑ k, y (σ k) * y (σ (σ k)) - C2 σ y := by
    unfold C0 C1 C2
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [expand, h1, h2, h3]; ring

/-- **Upper spectral bound**: `C1 - C2 ≤ (9/8) C0`. -/
theorem corr_le (σ : Equiv.Perm ι) (y : ι → ℝ) : C1 σ y - C2 σ y ≤ 9 / 8 * C0 y := by
  have h := upper_identity σ y
  have hpos : 0 ≤ ∑ k, (y k - 1 / 2 * y (σ k) + y (σ (σ k))) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  linarith

/-- **Lower spectral bound**: `-2 C0 ≤ C1 - C2`. -/
theorem neg_le_corr (σ : Equiv.Perm ι) (y : ι → ℝ) : -2 * C0 y ≤ C1 σ y - C2 σ y := by
  have h := lower_identity σ y
  have hpos : 0 ≤ ∑ k, (3 / 4 * (y k + 1 / 3 * y (σ k) - 2 / 3 * y (σ (σ k))) ^ 2
          + 5 / 12 * (y (σ k) + y (σ (σ k))) ^ 2) :=
    Finset.sum_nonneg fun k _ => by positivity
  linarith

/-- Upper bound relative to an arbitrary constant background `c`. -/
theorem corr_le_shift (σ : Equiv.Perm ι) (x : ι → ℝ) (c : ℝ) :
    C1 σ x - C2 σ x ≤ 9 / 8 * (C0 x - 2 * c * S x + Fintype.card ι * c ^ 2) := by
  rw [← corr_shift σ x c, ← C0_sub_const]; exact corr_le σ _

/-- Lower bound relative to an arbitrary constant background `c`. -/
theorem neg_le_corr_shift (σ : Equiv.Perm ι) (x : ι → ℝ) (c : ℝ) :
    -2 * (C0 x - 2 * c * S x + Fintype.card ι * c ^ 2) ≤ C1 σ x - C2 σ x := by
  rw [← corr_shift σ x c, ← C0_sub_const]; exact neg_le_corr σ _

/-- Cauchy–Schwarz in the form used later: `2 c S - N c² ≤ C0`. -/
theorem C0_ge_shift (x : ι → ℝ) (c : ℝ) :
    2 * c * S x - Fintype.card ι * c ^ 2 ≤ C0 x := by
  have h := C0_nonneg (fun k => x k - c)
  rw [C0_sub_const] at h; linarith

/-! ### The symbol `cos θ - cos 2θ` -/

/-- The symbol is at most `9/8`. -/
theorem symbol_le (θ : ℝ) : Real.cos θ - Real.cos (2 * θ) ≤ 9 / 8 := by
  rw [Real.cos_two_mul]; nlinarith [sq_nonneg (Real.cos θ - 1 / 4)]

/-- The symbol is at least `-2`. -/
theorem neg_two_le_symbol (θ : ℝ) : -2 ≤ Real.cos θ - Real.cos (2 * θ) := by
  rw [Real.cos_two_mul]
  nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ]

/-- The value `9/8` is taken exactly when `cos θ = 1/4`. -/
theorem symbol_eq_iff (θ : ℝ) :
    Real.cos θ - Real.cos (2 * θ) = 9 / 8 ↔ Real.cos θ = 1 / 4 := by
  rw [Real.cos_two_mul]
  constructor
  · intro h
    have : (Real.cos θ - 1 / 4) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (two_ne_zero) |>.mp this
    linarith
  · intro h; rw [h]; norm_num

/-- **The classical threshold `8/9` is never attained on a ring.** At every rational multiple of
`π`, in particular at every wavenumber `2π m / N` of a ring of `N` sites, the symbol is strictly
below `9/8`. This is Niven's theorem: `1/4` is not the cosine of a rational multiple of `π`. -/
theorem symbol_lt_of_rat (r : ℚ) :
    Real.cos (r * Real.pi) - Real.cos (2 * (r * Real.pi)) < 9 / 8 := by
  refine lt_of_le_of_ne (symbol_le _) fun h => ?_
  have hc : Real.cos (r * Real.pi) = 1 / 4 := (symbol_eq_iff _).mp h
  have hn := niven ⟨r, rfl⟩ ⟨1 / 4, by rw [hc]; norm_num⟩
  rw [hc] at hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  norm_num at hn

end Lorenz96
