/-
Copyright (c) 2026 Adrian Dunkley. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lorenz96.Climate

/-!
# Explicit solutions, sharpness for `F ≤ -1/2`, and the classical ring

* `isSolution_uniform`: the uniform state is a solution, so the hypotheses of every theorem
  in this development can be met.
* `field_twoState`, `S_twoState`: on a ring with an alternating colouring, the state taking
  the values `a` and `b = -1 - a` on the two colour classes, with `2a² + 2a + 1 + F = 0`, is an
  equilibrium whose mean is exactly `-1/2`.
* `exists_mean_neg_half`: such an equilibrium exists for every `F ≤ -1/2`. The bound
  `M ≤ max F (-1/2)` of `mean_bounds_of_nonpos` is therefore attained.
* `ring`, `field_ring`: the ring `ZMod N` with the textbook form of the equations.
* `parity_succ`: rings with an even number of sites carry an alternating colouring.
-/

@[expose] public section

open Finset Set

namespace Lorenz96

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The uniform state `x_k = F` is an equilibrium. -/
theorem field_uniform (σ : Equiv.Perm ι) (F : ℝ) (k : ι) : field σ F (fun _ => F) k = 0 := by
  simp [field, adv]

omit [Fintype ι] in
/-- An equilibrium is a (constant) solution. -/
theorem isSolution_const (σ : Equiv.Perm ι) (F : ℝ) {x₀ : ι → ℝ}
    (h : ∀ k, field σ F x₀ k = 0) : IsSolution σ F (fun _ => x₀) := by
  intro t _ k
  rw [h k]
  exact hasDerivWithinAt_const _ _ _

omit [Fintype ι] in
/-- The uniform state is a solution: the notion of solution is not vacuous. -/
theorem isSolution_uniform (σ : Equiv.Perm ι) (F : ℝ) :
    IsSolution σ F (fun _ _ => F) :=
  isSolution_const σ F (field_uniform σ F)

/-- The space–time mean of a constant solution is its site mean. -/
theorem meanT_const [Nonempty ι] (x₀ : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    meanT (fun _ => x₀) T = S x₀ / Fintype.card ι := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := card_pos'.ne'
  unfold meanT
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  field_simp

/-- State with the value `a` on one colour class and `b` on the other. -/
def twoState (p : ι → Bool) (a b : ℝ) (k : ι) : ℝ := if p k then a else b

omit [Fintype ι] in
/-- The two-valued state is an equilibrium when `a + b = -1` and `2a² + 2a + 1 + F = 0`. -/
theorem field_twoState (σ : Equiv.Perm ι) {p : ι → Bool} (hp : ∀ k, p (σ k) = !p k)
    {a b F : ℝ} (hab : a + b = -1) (ha : 2 * a ^ 2 + 2 * a + 1 + F = 0) (k : ι) :
    field σ F (twoState p a b) k = 0 := by
  have hp' : ∀ k, p (σ.symm k) = !p k := by
    intro k
    have h := hp (σ.symm k)
    rw [Equiv.apply_symm_apply] at h
    rw [h, Bool.not_not]
  have hb : b = -1 - a := by linarith
  unfold field adv twoState
  rw [hp, hp' (σ.symm k), hp' k]
  cases h : p k <;> simp <;> (subst hb; linear_combination ha)

/-- The site sum of the two-valued state is `N (a + b) / 2`. -/
theorem S_twoState (σ : Equiv.Perm ι) {p : ι → Bool} (hp : ∀ k, p (σ k) = !p k) (a b : ℝ) :
    S (twoState p a b) = Fintype.card ι * (a + b) / 2 := by
  have h1 : ∑ k, twoState p a b (σ k) = S (twoState p a b) := sum_shift σ _
  have h2 : ∑ k, (twoState p a b k + twoState p a b (σ k)) = Fintype.card ι * (a + b) := by
    have h : ∀ k, twoState p a b k + twoState p a b (σ k) = a + b := by
      intro k
      unfold twoState
      rw [hp]
      cases p k <;> simp [add_comm]
    simp [h]; ring
  rw [Finset.sum_add_distrib, h1] at h2
  have h3 : ∑ k, twoState p a b k = S (twoState p a b) := rfl
  linarith

/-- **Sharpness for `F ≤ -1/2`.** On a ring with an alternating colouring there is, for every
`F ≤ -1/2`, a steady solution whose mean is exactly `-1/2`. -/
theorem exists_mean_neg_half [Nonempty ι] (σ : Equiv.Perm ι) {p : ι → Bool}
    (hp : ∀ k, p (σ k) = !p k) {F : ℝ} (hF : F ≤ -1 / 2) :
    ∃ x₀ : ι → ℝ, IsSolution σ F (fun _ => x₀) ∧
      ∀ T, 0 < T → meanT (fun _ => x₀) T = -1 / 2 := by
  have hd : 0 ≤ -1 - 2 * F := by linarith
  set r := Real.sqrt (-1 - 2 * F) with hr
  have hr2 : r ^ 2 = -1 - 2 * F := Real.sq_sqrt hd
  refine ⟨twoState p ((-1 + r) / 2) (-1 - (-1 + r) / 2), ?_, ?_⟩
  · exact isSolution_const σ F (field_twoState σ hp (by ring) (by nlinarith))
  · intro T hT
    have hN : (Fintype.card ι : ℝ) ≠ 0 := card_pos'.ne'
    rw [meanT_const _ hT, S_twoState σ hp]
    field_simp
    ring

/-! ### The classical ring -/

/-- The ring of `N` sites: `σ k = k + 1` on `ZMod N`. -/
def ring (N : ℕ) : Equiv.Perm (ZMod N) := Equiv.addRight 1

/-- On the ring the vector field has its textbook form. -/
theorem field_ring (N : ℕ) (F : ℝ) (x : ZMod N → ℝ) (k : ZMod N) :
    field (ring N) F x k = (x (k + 1) - x (k - 2)) * x (k - 1) - x k + F := by
  have h : k - 1 - 1 = k - 2 := by ring
  simp [field, adv, ring, Equiv.addRight, ← sub_eq_add_neg, h]

/-- On the ring, `IsSolution` is the textbook system
`x_k' = (x_{k+1} - x_{k-2}) x_{k-1} - x_k + F` for `t ≥ 0`. -/
theorem isSolution_ring_iff (N : ℕ) (F : ℝ) (x : ℝ → ZMod N → ℝ) :
    IsSolution (ring N) F x ↔ ∀ t, 0 ≤ t → ∀ k, HasDerivWithinAt (fun s => x s k)
      ((x t (k + 1) - x t (k - 2)) * x t (k - 1) - x t k + F) (Set.Ici 0) t := by
  unfold IsSolution
  simp only [field_ring]

/-- Parity of a site on a ring with `2n` sites. -/
def parity (n : ℕ) (k : ZMod (2 * n)) : Bool :=
  decide (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) k = 0)

/-- Rings with an even number of sites carry an alternating colouring. -/
theorem parity_succ (n : ℕ) (k : ZMod (2 * n)) :
    parity n (ring (2 * n) k) = !parity n k := by
  unfold parity ring
  simp only [Equiv.coe_addRight, map_add, map_one]
  generalize ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) k = z
  revert z; decide

/-- **Sharpness on even rings.** For every `n ≥ 1` and every `F ≤ -1/2` the ring of `2n` sites
has a steady solution whose mean is exactly `-1/2`. -/
theorem exists_mean_neg_half_ring (n : ℕ) [NeZero (2 * n)] {F : ℝ} (hF : F ≤ -1 / 2) :
    ∃ x₀ : ZMod (2 * n) → ℝ, IsSolution (ring (2 * n)) F (fun _ => x₀) ∧
      ∀ T, 0 < T → meanT (fun _ => x₀) T = -1 / 2 :=
  exists_mean_neg_half (ring (2 * n)) (p := parity n) (parity_succ n) hF

end Lorenz96
