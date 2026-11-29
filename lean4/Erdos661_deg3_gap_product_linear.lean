import Mathlib

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

/-!
# Theorem 3.1 core: degree-3 GAP product, algebraic and combinatorial kernel

This file formalizes the purely algebraic/combinatorial core of Theorem 3.1:
1. the exact Gram-triple injection for `1, alpha, alpha^2` Q-linearly independent;
2. the Gaussian norm/determinant bridge;
3. the Cauchy-Schwarz distance-set lower bound from a Gram-energy bound.

No analytic zeta estimates; Mathlib only.
-/

namespace OMA.Erdos661

open Finset

/-- **Theorem 3.1.1 (Gram-triple injection).**
If `1, alpha, alpha^2` are Q-linearly independent, then equality of the
squared norms of `(a1 + alpha*a2, b1 + alpha*b2)` and
`(a1' + alpha*a2', b1' + alpha*b2')` forces equality of the three
integer Gram invariants
`a1^2+b1^2`, `a1*a2+b1*b2`, `a2^2+b2^2`. -/
theorem gram_triple_injective
    (alpha : ℝ)
    (halpha : ∀ c0 c1 c2 : ℚ,
      (c0 : ℝ) + (c1 : ℝ) * alpha + (c2 : ℝ) * alpha ^ 2 = 0 →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0)
    (a1 a2 b1 b2 a1' a2' b1' b2' : ℤ)
    (h : ((a1 : ℝ) + alpha * (a2 : ℝ)) ^ 2
          + ((b1 : ℝ) + alpha * (b2 : ℝ)) ^ 2
        = ((a1' : ℝ) + alpha * (a2' : ℝ)) ^ 2
          + ((b1' : ℝ) + alpha * (b2' : ℝ)) ^ 2) :
    ((a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2
        = (a1' : ℝ) ^ 2 + (b1' : ℝ) ^ 2) ∧
    ((a1 : ℝ) * (a2 : ℝ) + (b1 : ℝ) * (b2 : ℝ)
        = (a1' : ℝ) * (a2' : ℝ) + (b1' : ℝ) * (b2' : ℝ)) ∧
    ((a2 : ℝ) ^ 2 + (b2 : ℝ) ^ 2
        = (a2' : ℝ) ^ 2 + (b2' : ℝ) ^ 2) := by
  classical
  let c0 : ℚ := a1 ^ 2 + b1 ^ 2 - (a1' ^ 2 + b1' ^ 2)
  let c1 : ℚ := 2 * (a1 * a2 + b1 * b2 - (a1' * a2' + b1' * b2'))
  let c2 : ℚ := a2 ^ 2 + b2 ^ 2 - (a2' ^ 2 + b2' ^ 2)
  have hc : (c0 : ℝ) + (c1 : ℝ) * alpha + (c2 : ℝ) * alpha ^ 2 = 0 := by
    simp only [c0, c1, c2]
    push_cast
    nlinarith [h]
  obtain ⟨h0, h1, h2⟩ := halpha c0 c1 c2 hc
  constructor
  · have h0' : (c0 : ℝ) = 0 := by exact_mod_cast h0
    simp only [c0] at h0'
    push_cast at h0'
    linarith
  constructor
  · have h1' : (c1 : ℝ) = 0 := by exact_mod_cast h1
    simp only [c1] at h1'
    push_cast at h1'
    linarith
  · have h2' : (c2 : ℝ) = 0 := by exact_mod_cast h2
    simp only [c2] at h2'
    push_cast at h2'
    linarith

/-- **Theorem 3.1.1, invariant form.**
The three Gram invariants are the coefficients of the quadratic
polynomial in `alpha`; the preceding theorem is the exact injection. -/
theorem gram_triple_injective_int
    (alpha : ℝ)
    (halpha : ∀ c0 c1 c2 : ℚ,
      (c0 : ℝ) + (c1 : ℝ) * alpha + (c2 : ℝ) * alpha ^ 2 = 0 →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0)
    (a1 a2 b1 b2 a1' a2' b1' b2' : ℤ)
    (h : ((a1 : ℝ) + alpha * (a2 : ℝ)) ^ 2
          + ((b1 : ℝ) + alpha * (b2 : ℝ)) ^ 2
        = ((a1' : ℝ) + alpha * (a2' : ℝ)) ^ 2
          + ((b1' : ℝ) + alpha * (b2' : ℝ)) ^ 2) :
    (a1 ^ 2 + b1 ^ 2 = a1' ^ 2 + b1' ^ 2) ∧
    (a1 * a2 + b1 * b2 = a1' * a2' + b1' * b2') ∧
    (a2 ^ 2 + b2 ^ 2 = a2' ^ 2 + b2' ^ 2) := by
  have h' := gram_triple_injective alpha halpha a1 a2 b1 b2 a1' a2' b1' b2' h
  constructor
  · exact_mod_cast h'.1
  constructor
  · exact_mod_cast h'.2.1
  · exact_mod_cast h'.2.2

/-- **Theorem 3.1.2 (Gaussian norm/determinant bridge).**
For `z1 = a1 + i b1`, `z2 = a2 + i b2`, the three Gram invariants
determine `z1 * conj z2` up to the sign of the imaginary part:
```
(a1^2+b1^2)*(a2^2+b2^2) - (a1*a2+b1*b2)^2 = (a1*b2-a2*b1)^2.
```
-/
theorem gaussian_norm_det_bridge
    (a1 a2 b1 b2 a1' a2' b1' b2' : ℤ)
    (h0 : a1 ^ 2 + b1 ^ 2 = a1' ^ 2 + b1' ^ 2)
    (h1 : a1 * a2 + b1 * b2 = a1' * a2' + b1' * b2')
    (h2 : a2 ^ 2 + b2 ^ 2 = a2' ^ 2 + b2' ^ 2) :
    (a1 * a2 + b1 * b2 = a1' * a2' + b1' * b2') ∧
    ((a1 * b2 - a2 * b1) ^ 2 = (a1' * b2' - a2' * b1') ^ 2) ∧
    ((a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2)
        - (a1 * a2 + b1 * b2) ^ 2
      = (a1 * b2 - a2 * b1) ^ 2) := by
  refine ⟨h1, ?_, by ring⟩
  have e1 : (a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2)
      - (a1 * a2 + b1 * b2) ^ 2 = (a1 * b2 - a2 * b1) ^ 2 := by ring
  have e2 : (a1' ^ 2 + b1' ^ 2) * (a2' ^ 2 + b2' ^ 2)
      - (a1' * a2' + b1' * b2') ^ 2 = (a1' * b2' - a2' * b1') ^ 2 := by ring
  rw [← e1, ← e2, h0, h1, h2]

/-- **Theorem 3.1.3 (distance-set lower bound from Gram energy).**
If the collision energy of the distance map on `A × B` is at most
`C0 * n^3`, then Cauchy-Schwarz gives
`|D(A,B)| >= beta^4 * n / C0` for `|A|, |B| >= beta * n`. -/
theorem distance_set_card_lower_of_energy
    {X : Type*} [DecidableEq X]
    (dist : X → X → ℝ) (A B : Finset X) (n : ℕ) (C0 beta : ℝ)
    (hbeta : 0 ≤ beta) (hC0 : 0 < C0)
    (hA : (A.card : ℝ) ≥ beta * (n : ℝ))
    (hB : (B.card : ℝ) ≥ beta * (n : ℝ))
    (hQ : (Finset.sum ((A ×ˢ B).image (fun p => dist p.1 p.2))
            (fun d =>
              (((A ×ˢ B).filter (fun p => dist p.1 p.2 = d)).card : ℝ) ^ 2))
          ≤ C0 * (n : ℝ) ^ 3) :
    (((A ×ˢ B).image (fun p => dist p.1 p.2)).card : ℝ)
      ≥ beta ^ 4 * (n : ℝ) / C0 := by
  classical
  let D : Finset ℝ := (A ×ˢ B).image (fun p => dist p.1 p.2)
  let r : ℝ → ℕ := fun d =>
    ((A ×ˢ B).filter (fun p => dist p.1 p.2 = d)).card
  have hcard : (∑ d ∈ D, (r d : ℝ)) = (A.card : ℝ) * (B.card : ℝ) := by
    have h := Finset.card_eq_sum_card_image
      (s := A ×ˢ B) (f := fun p => dist p.1 p.2)
    have h' : ((A ×ˢ B).card : ℝ) =
        ∑ d ∈ D, (r d : ℝ) := by
      simpa only [D, r, Nat.cast_sum] using
        congrArg (fun k : ℕ => (k : ℝ)) h
    rw [← h']
    simp [Finset.card_product]
  have hcs : ((A.card : ℝ) * (B.card : ℝ)) ^ 2
      ≤ (D.card : ℝ) * (∑ d ∈ D, (r d : ℝ) ^ 2) := by
    rw [← hcard]
    exact sq_sum_le_card_mul_sum_sq
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnn : (0 : ℝ) ≤ beta * (n : ℝ) := mul_nonneg hbeta hn0
  have hpair : (beta * (n : ℝ)) ^ 2
      ≤ (A.card : ℝ) * (B.card : ℝ) := by
    calc (beta * (n : ℝ)) ^ 2
        = (beta * (n : ℝ)) * (beta * (n : ℝ)) := by ring
      _ ≤ (A.card : ℝ) * (B.card : ℝ) := by
          exact mul_le_mul hA hB hnn (Nat.cast_nonneg A.card)
  have hD : ((beta * (n : ℝ)) ^ 2) ^ 2
      ≤ (D.card : ℝ) * (C0 * (n : ℝ) ^ 3) := by
    calc ((beta * (n : ℝ)) ^ 2) ^ 2
        ≤ ((A.card : ℝ) * (B.card : ℝ)) ^ 2 := by
          exact pow_le_pow_left₀ (sq_nonneg (beta * (n : ℝ))) hpair 2
      _ ≤ (D.card : ℝ) * (∑ d ∈ D, (r d : ℝ) ^ 2) := hcs
      _ ≤ (D.card : ℝ) * (C0 * (n : ℝ) ^ 3) := by
          nlinarith [hQ]
  have hgoal : (D.card : ℝ) * C0 ≥ beta ^ 4 * (n : ℝ) := by
    by_cases hn : n = 0
    · simpa [hn] using mul_nonneg (Nat.cast_nonneg D.card) hC0.le
    · have hnpos : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hn
      have hdiv : ((beta * (n : ℝ)) ^ 2) ^ 2 / ((n : ℝ) ^ 3)
          ≤ ((D.card : ℝ) * (C0 * (n : ℝ) ^ 3)) / ((n : ℝ) ^ 3) := by
        exact div_le_div_of_nonneg_right hD (by positivity)
      field_simp [hnpos.ne'] at hdiv
      nlinarith [hdiv]
  have hfinal : beta ^ 4 * (n : ℝ) / C0 ≤ (D.card : ℝ) := by
    rw [div_le_iff₀ hC0]
    nlinarith [hgoal]
  simpa [D] using hfinal

end OMA.Erdos661

theorem OMA.solution :
    (∀ (alpha : ℝ) (halpha : ∀ c0 c1 c2 : ℚ,
        (c0 : ℝ) + (c1 : ℝ) * alpha + (c2 : ℝ) * alpha ^ 2 = 0 →
        c0 = 0 ∧ c1 = 0 ∧ c2 = 0)
      (a1 a2 b1 b2 a1' a2' b1' b2' : ℤ),
      ((a1 : ℝ) + alpha * (a2 : ℝ)) ^ 2
          + ((b1 : ℝ) + alpha * (b2 : ℝ)) ^ 2
        = ((a1' : ℝ) + alpha * (a2' : ℝ)) ^ 2
          + ((b1' : ℝ) + alpha * (b2' : ℝ)) ^ 2 →
      (a1 ^ 2 + b1 ^ 2 = a1' ^ 2 + b1' ^ 2) ∧
      (a1 * a2 + b1 * b2 = a1' * a2' + b1' * b2') ∧
      (a2 ^ 2 + b2 ^ 2 = a2' ^ 2 + b2' ^ 2)) ∧
    (∀ (a1 a2 b1 b2 a1' a2' b1' b2' : ℤ),
      a1 ^ 2 + b1 ^ 2 = a1' ^ 2 + b1' ^ 2 →
      a1 * a2 + b1 * b2 = a1' * a2' + b1' * b2' →
      a2 ^ 2 + b2 ^ 2 = a2' ^ 2 + b2' ^ 2 →
      (a1 * b2 - a2 * b1) ^ 2 = (a1' * b2' - a2' * b1') ^ 2) ∧
    (∀ {X : Type*} [DecidableEq X]
      (dist : X → X → ℝ) (A B : Finset X) (n : ℕ) (C0 beta : ℝ),
      0 ≤ beta → 0 < C0 →
      (A.card : ℝ) ≥ beta * (n : ℝ) →
      (B.card : ℝ) ≥ beta * (n : ℝ) →
      (Finset.sum ((A ×ˢ B).image (fun p => dist p.1 p.2))
          (fun d =>
            (((A ×ˢ B).filter (fun p => dist p.1 p.2 = d)).card : ℝ) ^ 2))
        ≤ C0 * (n : ℝ) ^ 3 →
      (((A ×ˢ B).image (fun p => dist p.1 p.2)).card : ℝ)
        ≥ beta ^ 4 * (n : ℝ) / C0) := by
  constructor
  · intro alpha halpha a1 a2 b1 b2 a1' a2' b1' b2' h
    exact OMA.Erdos661.gram_triple_injective_int
      alpha halpha a1 a2 b1 b2 a1' a2' b1' b2' h
  constructor
  · intro a1 a2 b1 b2 a1' a2' b1' b2' h0 h1 h2
    exact (OMA.Erdos661.gaussian_norm_det_bridge
      a1 a2 b1 b2 a1' a2' b1' b2' h0 h1 h2).2.1
  · intro X _ dist A B n C0 beta hbeta hC0 hA hB hQ
    exact OMA.Erdos661.distance_set_card_lower_of_energy
      dist A B n C0 beta hbeta hC0 hA hB hQ
