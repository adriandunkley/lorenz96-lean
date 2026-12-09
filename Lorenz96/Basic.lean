/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The Lorenz-96 model on a finite set of sites

The sites form a finite type `ι`; the map "next site to the east" is a permutation `σ` of `ι`.
The classical ring of `N` sites is `ι = ZMod N` with `σ k = k + 1` (see `Lorenz96.ring`).
Nothing below uses more than the fact that `σ` is a bijection, so every statement holds on any
disjoint union of rings.

Main definitions: `adv`, `field`, `C0`, `C1`, `C2`, `S`, `IsSolution`.
Main statements: `sum_adv`, `sum_mul_adv` (the advection term conserves energy),
`sum_field`, `sum_mul_field`, `corr_shift`.
-/

@[expose] public section

open Finset

namespace Lorenz96

variable {ι : Type*} [Fintype ι]

/-- Advection term `(x_{k+1} - x_{k-2}) x_{k-1}`. -/
def adv (σ : Equiv.Perm ι) (x : ι → ℝ) (k : ι) : ℝ :=
  (x (σ k) - x (σ.symm (σ.symm k))) * x (σ.symm k)

/-- Right-hand side of the Lorenz-96 equations with forcing `F`. -/
def field (σ : Equiv.Perm ι) (F : ℝ) (x : ι → ℝ) (k : ι) : ℝ :=
  adv σ x k - x k + F

/-- Twice the energy: `∑ x_k²`. -/
def C0 (x : ι → ℝ) : ℝ := ∑ k, x k ^ 2

/-- Lag-one correlation sum `∑ x_k x_{k+1}`. -/
def C1 (σ : Equiv.Perm ι) (x : ι → ℝ) : ℝ := ∑ k, x k * x (σ k)

/-- Lag-two correlation sum `∑ x_k x_{k+2}`. -/
def C2 (σ : Equiv.Perm ι) (x : ι → ℝ) : ℝ := ∑ k, x k * x (σ (σ k))

/-- Sum over the sites, `∑ x_k`. -/
def S (x : ι → ℝ) : ℝ := ∑ k, x k

/-- `x` solves the Lorenz-96 equations for all times `t ≥ 0` (one-sided derivative at `0`). -/
def IsSolution (σ : Equiv.Perm ι) (F : ℝ) (x : ℝ → ι → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ k, HasDerivWithinAt (fun s => x s k) (field σ F (x t) k) (Set.Ici 0) t

/-- A sum over the sites does not change when the summand is moved one site east. -/
theorem sum_shift (σ : Equiv.Perm ι) (g : ι → ℝ) : ∑ k, g (σ k) = ∑ k, g k :=
  Equiv.sum_comp σ g

/-- A sum over the sites does not change when the summand is moved one site west. -/
theorem sum_shift_symm (σ : Equiv.Perm ι) (g : ι → ℝ) : ∑ k, g (σ.symm k) = ∑ k, g k :=
  Equiv.sum_comp σ.symm g

theorem C0_nonneg (x : ι → ℝ) : 0 ≤ C0 x := Finset.sum_nonneg fun k _ => sq_nonneg (x k)

/-- `C0 x = 0` only for the zero state. -/
theorem eq_zero_of_C0_eq_zero {x : ι → ℝ} (h : C0 x = 0) (k : ι) : x k = 0 := by
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).mp h k (mem_univ k)
  exact pow_eq_zero_iff (two_ne_zero) |>.mp h'

/-- The sum of the advection term over the sites is `C2 - C1`. -/
theorem sum_adv (σ : Equiv.Perm ι) (x : ι → ℝ) : ∑ k, adv σ x k = C2 σ x - C1 σ x := by
  have h1 : ∑ k, x (σ k) * x (σ.symm k) = C2 σ x := by
    have h := sum_shift_symm σ (fun k => x (σ (σ k)) * x k)
    simp only [Equiv.apply_symm_apply] at h
    rw [h]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h2 : ∑ k, x (σ.symm (σ.symm k)) * x (σ.symm k) = C1 σ x := by
    have h := sum_shift_symm σ (fun k => x (σ.symm k) * x k)
    have h' := sum_shift_symm σ (fun k => x k * x (σ k))
    simp only [Equiv.apply_symm_apply] at h'
    rw [h, h']; rfl
  unfold adv
  simp only [sub_mul, Finset.sum_sub_distrib, h1, h2]

/-- **Energy conservation by advection**: `∑ x_k · adv_k = 0`. -/
theorem sum_mul_adv (σ : Equiv.Perm ι) (x : ι → ℝ) : ∑ k, x k * adv σ x k = 0 := by
  have h := sum_shift_symm σ (fun k => x (σ k) * (x (σ.symm k) * x k))
  simp only [Equiv.apply_symm_apply] at h
  have e : ∑ k, x k * adv σ x k
      = ∑ k, x k * (x (σ k) * x (σ.symm k))
        - ∑ k, x k * (x (σ.symm (σ.symm k)) * x (σ.symm k)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by unfold adv; ring
  rw [e, h, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun k _ => by ring

/-- The lag-two correlation written with the westward shift. -/
theorem sum_mul_symm_symm (σ : Equiv.Perm ι) (x : ι → ℝ) :
    ∑ k, x k * x (σ.symm (σ.symm k)) = C2 σ x := by
  have h := sum_shift_symm σ (fun k => x (σ k) * x (σ.symm k))
  have h' := sum_shift_symm σ (fun k => x (σ (σ k)) * x k)
  simp only [Equiv.apply_symm_apply] at h h'
  rw [h, h']; exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Budget of the site sum: `∑ field_k = C2 - C1 - S + N F`. -/
theorem sum_field (σ : Equiv.Perm ι) (F : ℝ) (x : ι → ℝ) :
    ∑ k, field σ F x k = C2 σ x - C1 σ x - S x + Fintype.card ι * F := by
  unfold field S
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_adv, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

/-- Budget of the energy: `∑ x_k · field_k = -C0 + F S`. -/
theorem sum_mul_field (σ : Equiv.Perm ι) (F : ℝ) (x : ι → ℝ) :
    ∑ k, x k * field σ F x k = -C0 x + F * S x := by
  have e : ∑ k, x k * field σ F x k
      = ∑ k, x k * adv σ x k - ∑ k, x k ^ 2 + F * ∑ k, x k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by unfold field; ring
  rw [e, sum_mul_adv]; unfold C0 S; ring

/-- `C0` of a state shifted by a constant. -/
theorem C0_sub_const (x : ι → ℝ) (c : ℝ) :
    C0 (fun k => x k - c) = C0 x - 2 * c * S x + Fintype.card ι * c ^ 2 := by
  have e : C0 (fun k => x k - c) = ∑ k, (x k ^ 2 - 2 * c * x k + c ^ 2) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rfl

/-- The difference `C1 - C2` does not see a constant shift of the state. -/
theorem corr_shift (σ : Equiv.Perm ι) (x : ι → ℝ) (c : ℝ) :
    C1 σ (fun k => x k - c) - C2 σ (fun k => x k - c) = C1 σ x - C2 σ x := by
  have s1 : ∑ k, x (σ k) = S x := sum_shift σ x
  have s2 : ∑ k, x (σ (σ k)) = S x := by
    rw [← s1]; exact sum_shift σ (fun k => x (σ k))
  have e1 : C1 σ (fun k => x k - c)
      = C1 σ x - c * S x - c * ∑ k, x (σ k) + Fintype.card ι * c ^ 2 := by
    have : C1 σ (fun k => x k - c) = ∑ k, (x k * x (σ k) - c * x k - c * x (σ k) + c ^ 2) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rfl
  have e2 : C2 σ (fun k => x k - c)
      = C2 σ x - c * S x - c * ∑ k, x (σ (σ k)) + Fintype.card ι * c ^ 2 := by
    have : C2 σ (fun k => x k - c)
        = ∑ k, (x k * x (σ (σ k)) - c * x k - c * x (σ (σ k)) + c ^ 2) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rfl
  rw [e1, e2, s1, s2]; ring

end Lorenz96
