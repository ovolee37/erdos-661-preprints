import Mathlib

set_option maxHeartbeats 2000000

open Finset
open scoped BigOperators

namespace OMA.Erdos661

/-- Cardinality of the symmetric interval `[-M, M]` in `ℤ`. -/
lemma int_card_Icc_neg (M : ℕ) :
    (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
  rw [Int.card_Icc]
  have h : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by
    rw [show (M : ℤ) + 1 - -(M : ℤ) = ((2 * M + 1 : ℕ) : ℤ) by
      push_cast; ring]
    exact Int.toNat_natCast (2 * M + 1)
  exact h

/-- Theorem 3: the parallelogram map is injective on the box and the target
box has cardinality at most `9 * d1 * d2 * |box|`. -/
theorem superlattice_parallelogram_card_le
    (d1 d2 r L1 L2 : ℕ) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hr : r < d1)
    (hL2 : L2 ≤ L1) (hL2pos : 1 ≤ L2) :
    Set.InjOn (fun p : ℤ × ℤ => ((d1 : ℤ) * p.1 + (r : ℤ) * p.2, (d2 : ℤ) * p.2))
      (↑(Finset.Icc (-(L1 : ℤ)) (L1 : ℤ) ×ˢ
          Finset.Icc (-(L2 : ℤ)) (L2 : ℤ)) : Set (ℤ × ℤ)) ∧
    (Finset.Icc (-(2 * d1 * L1 : ℤ)) (2 * d1 * L1 : ℤ) ×ˢ
        Finset.Icc (-(d2 * L2 : ℤ)) (d2 * L2 : ℤ)).card
      ≤ 9 * d1 * d2 * ((2 * L1 + 1) * (2 * L2 + 1)) := by
  constructor
  · intro p hp q hq hpq
    have h1 : (d1 : ℤ) * p.1 + (r : ℤ) * p.2
        = (d1 : ℤ) * q.1 + (r : ℤ) * q.2 := congrArg Prod.fst hpq
    have h2 : (d2 : ℤ) * p.2 = (d2 : ℤ) * q.2 := congrArg Prod.snd hpq
    have hd2z : (0 : ℤ) < (d2 : ℤ) := by exact_mod_cast hd2
    have hy : p.2 = q.2 := by nlinarith
    have hd1z : (0 : ℤ) < (d1 : ℤ) := by exact_mod_cast hd1
    have hx : p.1 = q.1 := by nlinarith
    exact Prod.ext hx hy
  · have hcard : (Finset.Icc (-(2 * d1 * L1 : ℤ)) (2 * d1 * L1 : ℤ) ×ˢ
        Finset.Icc (-(d2 * L2 : ℤ)) (d2 * L2 : ℤ)).card
        = (4 * d1 * L1 + 1) * (2 * d2 * L2 + 1) := by
      rw [Finset.card_product]
      have e1 : (-(2 * (d1 : ℤ) * (L1 : ℤ))) = -(((2 * d1 * L1 : ℕ) : ℤ)) := by
        push_cast; ring
      have e2 : (2 * (d1 : ℤ) * (L1 : ℤ)) = (((2 * d1 * L1 : ℕ) : ℤ)) := by
        push_cast; ring
      have e3 : (-((d2 : ℤ) * (L2 : ℤ))) = -(((d2 * L2 : ℕ) : ℤ)) := by
        push_cast; ring
      have e4 : ((d2 : ℤ) * (L2 : ℤ)) = (((d2 * L2 : ℕ) : ℤ)) := by
        push_cast; ring
      rw [e1, e2, e3, e4, int_card_Icc_neg (2 * d1 * L1), int_card_Icc_neg (d2 * L2)]
      ring
    rw [hcard]
    have h1 : 4 * d1 * L1 + 1 ≤ 3 * d1 * (2 * L1 + 1) := by
      nlinarith [hd1]
    have h2 : 2 * d2 * L2 + 1 ≤ d2 * (2 * L2 + 1) := by
      nlinarith [hd2]
    have h1pos : (0 : ℕ) ≤ 4 * d1 * L1 + 1 := by positivity
    have h2pos : (0 : ℕ) ≤ 2 * d2 * L2 + 1 := by positivity
    have hmul : (4 * d1 * L1 + 1) * (2 * d2 * L2 + 1)
        ≤ (3 * d1 * (2 * L1 + 1)) * (d2 * (2 * L2 + 1)) :=
      Nat.mul_le_mul h1 h2
    have hfinal : (3 * d1 * (2 * L1 + 1)) * (d2 * (2 * L2 + 1))
        ≤ 9 * d1 * d2 * ((2 * L1 + 1) * (2 * L2 + 1)) := by
      nlinarith
    exact le_trans hmul hfinal

/-- Theorem 2: a rank-3 Gram configuration cannot have all Gram products
rational up to one common scale when `v₃` is not in the `ℚ`-span of
`v₁, v₂`. -/
theorem higher_rank_gram_irrational
    (v1 v2 v3 : ℝ × ℝ)
    (hdet : v1.1 * v2.2 - v1.2 * v2.1 ≠ 0)
    (hv3 : ¬ ∃ r s : ℚ,
      v3 = ((r : ℝ) * v1.1 + (s : ℝ) * v2.1,
            (r : ℝ) * v1.2 + (s : ℝ) * v2.2)) :
    ¬ ∃ (lam : ℝ) (g11 g12 g22 g13 g23 : ℚ), lam ≠ 0 ∧
      v1.1 ^ 2 + v1.2 ^ 2 = lam * (g11 : ℝ) ∧
      v1.1 * v2.1 + v1.2 * v2.2 = lam * (g12 : ℝ) ∧
      v2.1 ^ 2 + v2.2 ^ 2 = lam * (g22 : ℝ) ∧
      v1.1 * v3.1 + v1.2 * v3.2 = lam * (g13 : ℝ) ∧
      v2.1 * v3.1 + v2.2 * v3.2 = lam * (g23 : ℝ) := by
  rintro ⟨lam, g11, g12, g22, g13, g23, hlam, h11, h12, h22, h13, h23⟩
  let D : ℝ := v1.1 * v2.2 - v1.2 * v2.1
  have hD : D ≠ 0 := hdet
  let r : ℝ := (v3.1 * v2.2 - v3.2 * v2.1) / D
  let s : ℝ := (v1.1 * v3.2 - v1.2 * v3.1) / D
  have hD' : v2.2 * v1.1 - v2.1 * v1.2 ≠ 0 := by
    intro h
    apply hD
    simp only [D]
    linarith
  have hv3rep : v3 = (r * v1.1 + s * v2.1, r * v1.2 + s * v2.2) := by
    ext <;> simp only [r, s, D] <;> field_simp [hD'] <;> ring
  have hg11 : (g11 : ℝ) = (v1.1 ^ 2 + v1.2 ^ 2) / lam := by
    rw [h11]
    field_simp [hlam]
  have hg12 : (g12 : ℝ) = (v1.1 * v2.1 + v1.2 * v2.2) / lam := by
    rw [h12]
    field_simp [hlam]
  have hg22 : (g22 : ℝ) = (v2.1 ^ 2 + v2.2 ^ 2) / lam := by
    rw [h22]
    field_simp [hlam]
  have hLag : lam ^ 2 * ((g11 : ℝ) * (g22 : ℝ) - (g12 : ℝ) ^ 2) = D ^ 2 := by
    rw [hg11, hg12, hg22]
    field_simp [hlam]
    simp only [D]
    ring
  have hdetG_real : (g11 : ℝ) * (g22 : ℝ) - (g12 : ℝ) ^ 2 ≠ 0 := by
    intro h0
    have hzero : D ^ 2 = 0 := by rw [← hLag, h0]; ring
    exact (pow_ne_zero 2 hD) hzero
  have hdetG : (g11 : ℚ) * (g22 : ℚ) - (g12 : ℚ) ^ 2 ≠ 0 := by
    intro h0
    apply hdetG_real
    exact_mod_cast h0
  have h1 : (g11 : ℝ) * r + (g12 : ℝ) * s = (g13 : ℝ) := by
    have hv : v1.1 * v3.1 + v1.2 * v3.2
        = r * (v1.1 ^ 2 + v1.2 ^ 2)
          + s * (v1.1 * v2.1 + v1.2 * v2.2) := by
      rw [hv3rep]
      ring
    rw [h11, h12, h13] at hv
    have hv2 : lam * ((g11 : ℝ) * r + (g12 : ℝ) * s) = lam * (g13 : ℝ) := by
      have h := hv
      ring_nf at h ⊢
      linarith
    exact mul_left_cancel₀ hlam hv2
  have h2 : (g12 : ℝ) * r + (g22 : ℝ) * s = (g23 : ℝ) := by
    have hv : v2.1 * v3.1 + v2.2 * v3.2
        = r * (v1.1 * v2.1 + v1.2 * v2.2)
          + s * (v2.1 ^ 2 + v2.2 ^ 2) := by
      rw [hv3rep]
      ring
    rw [h12, h22, h23] at hv
    have hv2 : lam * ((g12 : ℝ) * r + (g22 : ℝ) * s) = lam * (g23 : ℝ) := by
      have h := hv
      ring_nf at h ⊢
      linarith
    exact mul_left_cancel₀ hlam hv2
  have hr_eq : r = (((g22 * g13 - g12 * g23) / (g11 * g22 - g12 ^ 2) : ℚ) : ℝ) := by
    have key : r * ((g11 : ℝ) * (g22 : ℝ) - (g12 : ℝ) ^ 2)
        = (g22 : ℝ) * (g13 : ℝ) - (g12 : ℝ) * (g23 : ℝ) := by
      linear_combination (g22 : ℝ) * h1 - (g12 : ℝ) * h2
    have hden : ((g11 : ℝ) * (g22 : ℝ) - (g12 : ℝ) ^ 2) ≠ 0 := by
      intro h0
      exact hdetG (by exact_mod_cast h0)
    push_cast
    rw [eq_div_iff hden]
    exact key
  have hs_eq : s = (((g11 * g23 - g12 * g13) / (g11 * g22 - g12 ^ 2) : ℚ) : ℝ) := by
    have key : s * ((g11 : ℝ) * (g22 : ℝ) - (g12 : ℝ) ^ 2)
        = (g11 : ℝ) * (g23 : ℝ) - (g12 : ℝ) * (g13 : ℝ) := by
      linear_combination (g11 : ℝ) * h2 - (g12 : ℝ) * h1
    have hden : ((g11 : ℝ) * (g22 : ℝ) - (g12 : ℝ) ^ 2) ≠ 0 := by
      intro h0
      exact hdetG (by exact_mod_cast h0)
    push_cast
    rw [eq_div_iff hden]
    exact key
  obtain ⟨rq, hrq⟩ : ∃ q : ℚ, r = (q : ℝ) :=
    ⟨(g22 * g13 - g12 * g23) / (g11 * g22 - g12 ^ 2), hr_eq⟩
  obtain ⟨sq, hsq⟩ : ∃ q : ℚ, s = (q : ℝ) :=
    ⟨(g11 * g23 - g12 * g13) / (g11 * g22 - g12 ^ 2), hs_eq⟩
  exact hv3 ⟨rq, sq, by rw [hv3rep, ← hrq, ← hsq]⟩

/-- A nondegenerate real quadratic has at most two roots. -/
theorem quad_roots_card_le_two (a b c : ℝ) (ha : a ≠ 0) (S : Finset ℝ)
    (hS : ∀ x ∈ S, a * x ^ 2 + b * x + c = 0) : S.card ≤ 2 := by
  classical
  let T : Finset ℝ := S.image (fun x => 2 * a * x + b)
  have hT : ∀ z ∈ T, z ^ 2 = b ^ 2 - 4 * a * c := by
    intro z hz
    have hz' : z ∈ S.image (fun x => 2 * a * x + b) := by simpa [T] using hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz'
    have hx' := hS x hx
    have h4 : (2 * a * x + b) ^ 2 = 4 * a * (a * x ^ 2 + b * x + c) + (b ^ 2 - 4 * a * c) := by
      ring
    rw [hx'] at h4
    linarith
  have hinj : Set.InjOn (fun x : ℝ => 2 * a * x + b) ↑S := by
    intro x1 hx1 x2 hx2 heq
    have h2a : (2 * a : ℝ) ≠ 0 := by
      intro h; exact ha (by linarith)
    have : 2 * a * x1 = 2 * a * x2 := by linarith
    exact mul_left_cancel₀ h2a this
  have hcard : S.card = T.card := (Finset.card_image_of_injOn hinj).symm
  have hTle : T.card ≤ 2 := by
    by_cases hd : 0 ≤ b ^ 2 - 4 * a * c
    · let s : ℝ := Real.sqrt (b ^ 2 - 4 * a * c)
      have hs : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hd
      have hsub : T ⊆ ({s, -s} : Finset ℝ) := by
        intro z hz
        have hz2 := hT z hz
        have hzz : z ^ 2 = s ^ 2 := by rw [hz2, hs]
        have := sq_eq_sq_iff_eq_or_eq_neg.mp hzz
        simp [this]
      calc T.card ≤ ({s, -s} : Finset ℝ).card := card_le_card hsub
        _ ≤ 2 := by
          have := Finset.card_insert_le s ({-s} : Finset ℝ)
          simpa using this
    · have hempty : T = ∅ := by
        ext z
        constructor
        · intro hz
          have hz2 := hT z hz
          nlinarith [sq_nonneg z]
        · intro hz; simp at hz
      rw [hempty]; simp
  omega

/-- If `β` is irrational and `β * d = r` with `d : ℤ` and `r : ℚ`, then `d = 0`. -/
lemma int_mul_irrational_eq_rat (β : ℝ) (hβ : ¬ ∃ q : ℚ, β = (q : ℝ))
    (r : ℚ) (d : ℤ) (h : β * (d : ℝ) = (r : ℝ)) : d = 0 := by
  by_contra hd
  apply hβ
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  refine ⟨r / d, ?_⟩
  have hcast : ((r / d : ℚ) : ℝ) = (r : ℝ) / (d : ℝ) := by push_cast; ring
  rw [hcast]
  field_simp [hdr]
  linarith

/-- A rational plus an irrational multiple of a rational vanishes only trivially. -/
lemma irrational_rat_add_rat_mul (α : ℝ) (hα : ¬ ∃ q : ℚ, α = (q : ℝ))
    (r k : ℚ) (h : (r : ℝ) + α * (k : ℝ) = 0) : r = 0 ∧ k = 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Rat.cast_zero, mul_zero, add_zero] at h
    exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    apply hα
    have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    refine ⟨-r / k, ?_⟩
    have hcast : ((-r / k : ℚ) : ℝ) = -(r : ℝ) / (k : ℝ) := by push_cast; ring
    rw [hcast]
    field_simp [hkr]
    linarith

/-- The positive definite quadratic form is strictly positive at every rational. -/
lemma quad_form_pos (a b c q : ℚ) (ha : 0 < a) (hpos : 0 < 4 * a * c - b ^ 2) :
    0 < a * q ^ 2 - b * q + c := by
  have har : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hposr : (0 : ℝ) < ((4 * a * c - b ^ 2 : ℚ) : ℝ) := by exact_mod_cast hpos
  have hqr : ((a * q ^ 2 - b * q + c : ℚ) : ℝ)
      = (a : ℝ) * (q : ℝ) ^ 2 - (b : ℝ) * (q : ℝ) + (c : ℝ) := by push_cast; ring
  have hmain : (0 : ℝ) < (a : ℝ) * (q : ℝ) ^ 2 - (b : ℝ) * (q : ℝ) + (c : ℝ) := by
    have h4 : (0 : ℝ) < 4 * (a : ℝ) * (c : ℝ) - (b : ℝ) ^ 2 := by
      have := hposr
      push_cast at this
      linarith
    have hident : 4 * (a : ℝ) * ((a : ℝ) * (q : ℝ) ^ 2 - (b : ℝ) * (q : ℝ) + (c : ℝ))
        = (2 * (a : ℝ) * (q : ℝ) - (b : ℝ)) ^ 2 + (4 * (a : ℝ) * (c : ℝ) - (b : ℝ) ^ 2) := by ring
    have h4a : (0 : ℝ) < 4 * (a : ℝ) := by linarith
    have hprod : 0 < 4 * (a : ℝ) * ((a : ℝ) * (q : ℝ) ^ 2 - (b : ℝ) * (q : ℝ) + (c : ℝ)) := by
      rw [hident]
      nlinarith [sq_nonneg (2 * (a : ℝ) * (q : ℝ) - (b : ℝ))]
    nlinarith
  have hmain' : ((0 : ℚ) : ℝ) < ((a * q ^ 2 - b * q + c : ℚ) : ℝ) := by
    rw [hqr]
    simpa using hmain
  exact_mod_cast hmain'

/-- Rational values of both linear forms force a rational shift. -/
lemma rational_shift_of_rational_linear_forms
    (a b c : ℚ) (hpos : 0 < 4 * a * c - b ^ 2)
    (u1 u2 α β : ℝ)
    (hα : α = 2 * (a : ℝ) * u1 + (b : ℝ) * u2)
    (hβ : β = (b : ℝ) * u1 + 2 * (c : ℝ) * u2)
    (hαq : ∃ q : ℚ, α = (q : ℝ)) (hβq : ∃ q : ℚ, β = (q : ℝ)) :
    ∃ q1 q2 : ℚ, u1 = (q1 : ℝ) ∧ u2 = (q2 : ℝ) := by
  obtain ⟨qα, rfl⟩ := hαq
  obtain ⟨qβ, rfl⟩ := hβq
  have hDq : (4 * a * c - b ^ 2 : ℚ) ≠ 0 := ne_of_gt hpos
  have hDr : (4 * (a : ℝ) * (c : ℝ) - (b : ℝ) ^ 2) ≠ 0 := by
    have h : ((4 * a * c - b ^ 2 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hDq
    intro h0
    exact h (by push_cast; linarith)
  have h1 : 2 * (a : ℝ) * u1 + (b : ℝ) * u2 = (qα : ℝ) := hα.symm
  have h2 : (b : ℝ) * u1 + 2 * (c : ℝ) * u2 = (qβ : ℝ) := hβ.symm
  refine ⟨(2 * c * qα - b * qβ) / (4 * a * c - b ^ 2),
    (2 * a * qβ - b * qα) / (4 * a * c - b ^ 2), ?_, ?_⟩
  · have hcast : (((2 * c * qα - b * qβ) / (4 * a * c - b ^ 2) : ℚ) : ℝ)
        = (2 * (c : ℝ) * (qα : ℝ) - (b : ℝ) * (qβ : ℝ)) / (4 * (a : ℝ) * (c : ℝ) - (b : ℝ) ^ 2) := by
      push_cast; ring
    rw [hcast]
    rw [eq_div_iff hDr]
    linear_combination (2 * (c : ℝ)) * h1 - (b : ℝ) * h2
  · have hcast : (((2 * a * qβ - b * qα) / (4 * a * c - b ^ 2) : ℚ) : ℝ)
        = (2 * (a : ℝ) * (qβ : ℝ) - (b : ℝ) * (qα : ℝ)) / (4 * (a : ℝ) * (c : ℝ) - (b : ℝ) ^ 2) := by
      push_cast; ring
    rw [hcast]
    rw [eq_div_iff hDr]
    linear_combination (2 * (a : ℝ)) * h2 - (b : ℝ) * h1

/-- If `1, α, β` are `ℚ`-linearly independent, a rational combination vanishes trivially. -/
lemma rat_relation_force_pair_zero (α β : ℝ)
    (hα : ¬ ∃ q : ℚ, α = (q : ℝ))
    (hβ : ¬ ∃ q0 q1 : ℚ, β = (q0 : ℝ) + (q1 : ℝ) * α)
    (r : ℚ) (d1 d2 : ℤ) (h : (r : ℝ) + α * (d1 : ℝ) + β * (d2 : ℝ) = 0) :
    d1 = 0 ∧ d2 = 0 := by
  by_cases hd2 : d2 = 0
  · subst hd2
    simp only [Int.cast_zero, mul_zero, add_zero] at h
    by_cases hd1 : d1 = 0
    · exact ⟨hd1, rfl⟩
    · exfalso
      apply hα
      have hd1r : (d1 : ℝ) ≠ 0 := by exact_mod_cast hd1
      refine ⟨-r / d1, ?_⟩
      have hcast : ((-r / d1 : ℚ) : ℝ) = -(r : ℝ) / (d1 : ℝ) := by push_cast; ring
      rw [hcast]
      field_simp [hd1r]
      linarith
  · exfalso
    apply hβ
    have hd2r : (d2 : ℝ) ≠ 0 := by exact_mod_cast hd2
    refine ⟨-r / d2, -d1 / d2, ?_⟩
    have h1 : ((-r / d2 : ℚ) : ℝ) = -(r : ℝ) / (d2 : ℝ) := by push_cast; ring
    have h2 : ((-d1 / d2 : ℚ) : ℝ) = -(d1 : ℝ) / (d2 : ℝ) := by push_cast; ring
    rw [h1, h2]
    field_simp [hd2r]
    linarith


/-- The shifted positive definite binary quadratic form. -/
def shiftQuad (a b c : ℚ) (u1 u2 : ℝ) (x y : ℝ) : ℝ :=
  (a : ℝ) * (x + u1) ^ 2 + (b : ℝ) * (x + u1) * (y + u2) + (c : ℝ) * (y + u2) ^ 2

/-- For an irrational shift, every level set of the shifted positive definite
quadratic form meets the integer lattice in at most two points. -/
theorem irrational_shift_fiber_le_two
    (a b c : ℚ) (ha : 0 < a) (hpos : 0 < 4 * a * c - b ^ 2)
    (u1 u2 : ℝ) (hu : ¬ ∃ q1 q2 : ℚ, u1 = (q1 : ℝ) ∧ u2 = (q2 : ℝ))
    (S : Finset (ℤ × ℤ)) (t : ℝ) :
    (S.filter (fun z => shiftQuad a b c u1 u2 (z.1 : ℝ) (z.2 : ℝ) = t)).card ≤ 2 := by
  classical
  let F : ℤ × ℤ → ℝ := fun z => shiftQuad a b c u1 u2 (z.1 : ℝ) (z.2 : ℝ)
  let Fz : Finset (ℤ × ℤ) := S.filter (fun z => F z = t)
  change Fz.card ≤ 2
  by_cases hFz : Fz = ∅
  · rw [hFz]; simp
  obtain ⟨z0, hz0⟩ := Finset.nonempty_iff_ne_empty.mpr hFz
  have hz0val : F z0 = t := (mem_filter.mp hz0).2
  let α : ℝ := 2 * (a : ℝ) * u1 + (b : ℝ) * u2
  let β : ℝ := (b : ℝ) * u1 + 2 * (c : ℝ) * u2
  let A0 : ℚ := 2 * a * (z0.1 : ℚ) + b * (z0.2 : ℚ)
  let B0 : ℚ := b * (z0.1 : ℚ) + 2 * c * (z0.2 : ℚ)
  have hαdef : α = 2 * (a : ℝ) * u1 + (b : ℝ) * u2 := rfl
  have hβdef : β = (b : ℝ) * u1 + 2 * (c : ℝ) * u2 := rfl
  have hkey : ∀ z ∈ Fz,
      ((A0 : ℝ) + α) * ((z.1 : ℝ) - (z0.1 : ℝ))
        + ((B0 : ℝ) + β) * ((z.2 : ℝ) - (z0.2 : ℝ))
        + ((a : ℝ) * ((z.1 : ℝ) - (z0.1 : ℝ)) ^ 2
          + (b : ℝ) * ((z.1 : ℝ) - (z0.1 : ℝ)) * ((z.2 : ℝ) - (z0.2 : ℝ))
          + (c : ℝ) * ((z.2 : ℝ) - (z0.2 : ℝ)) ^ 2) = 0 := by
    intro z hz
    have hzv : F z = t := (mem_filter.mp hz).2
    have hzz : F z = F z0 := by rw [hzv, hz0val]
    have hexp : ((A0 : ℝ) + α) * ((z.1 : ℝ) - (z0.1 : ℝ))
        + ((B0 : ℝ) + β) * ((z.2 : ℝ) - (z0.2 : ℝ))
        + ((a : ℝ) * ((z.1 : ℝ) - (z0.1 : ℝ)) ^ 2
          + (b : ℝ) * ((z.1 : ℝ) - (z0.1 : ℝ)) * ((z.2 : ℝ) - (z0.2 : ℝ))
          + (c : ℝ) * ((z.2 : ℝ) - (z0.2 : ℝ)) ^ 2) = F z - F z0 := by
      simp only [F, shiftQuad, α, β, A0, B0]
      push_cast
      ring
    linarith
  by_cases hA : ∃ q : ℚ, α = (q : ℝ)
  · obtain ⟨q, hq⟩ := hA
    have hβirr : ¬ ∃ q' : ℚ, β = (q' : ℝ) := by
      rintro ⟨q', hq'⟩
      exact hu (rational_shift_of_rational_linear_forms a b c hpos u1 u2 α β hαdef hβdef
        ⟨q, hq⟩ ⟨q', hq'⟩)
    have hd2all : ∀ z ∈ Fz, ((z.2 - z0.2 : ℤ) : ℝ) = 0 := by
      intro z hz
      have hk := hkey z hz
      rw [hq] at hk
      let d1 : ℚ := ((z.1 - z0.1 : ℤ) : ℚ)
      let d2 : ℚ := ((z.2 - z0.2 : ℤ) : ℚ)
      have hβd2 : β * ((z.2 - z0.2 : ℤ) : ℝ)
          = ((-((A0 + q) * d1 + B0 * d2 + (a * d1 ^ 2 + b * d1 * d2 + c * d2 ^ 2)) : ℚ) : ℝ) := by
        simp only [d1, d2]
        push_cast
        linarith [hk]
      have hd2zero : z.2 - z0.2 = 0 := int_mul_irrational_eq_rat β hβirr
        (-((A0 + q) * d1 + B0 * d2 + (a * d1 ^ 2 + b * d1 * d2 + c * d2 ^ 2)))
        (z.2 - z0.2) hβd2
      exact_mod_cast hd2zero
    let X : Finset ℝ := Fz.image (fun z => (z.1 : ℝ) - (z0.1 : ℝ))
    have hXle : X.card ≤ 2 := by
      apply quad_roots_card_le_two (a : ℝ) ((A0 : ℝ) + (q : ℝ)) 0
        (by exact_mod_cast (ne_of_gt ha)) X
      intro x hx
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      have hk := hkey z hz
      rw [hq] at hk
      have hd2 := hd2all z hz
      push_cast at hd2
      have hgoal : (a : ℝ) * ((z.1 : ℝ) - (z0.1 : ℝ)) ^ 2
          + ((A0 : ℝ) + (q : ℝ)) * ((z.1 : ℝ) - (z0.1 : ℝ)) = 0 := by
        rw [hd2] at hk
        linear_combination hk
      simpa using hgoal
    have hinj : Set.InjOn (fun z : ℤ × ℤ => (z.1 : ℝ) - (z0.1 : ℝ)) ↑Fz := by
      intro z hz z' hz' heq
      have h2r : (z.2 : ℝ) = (z'.2 : ℝ) := by
        have hz2 := hd2all z hz
        have hz2' := hd2all z' hz'
        push_cast at hz2 hz2'
        linarith
      have h1r : (z.1 : ℝ) = (z'.1 : ℝ) := by linarith
      exact Prod.ext (by exact_mod_cast h1r) (by exact_mod_cast h2r)
    have hcard : Fz.card = X.card := (Finset.card_image_of_injOn hinj).symm
    omega
  · by_cases hB : ∃ q0 q1 : ℚ, β = (q0 : ℝ) + (q1 : ℝ) * α
    · obtain ⟨q0, q1, hqβ⟩ := hB
      let Qq : ℚ := a * q1 ^ 2 - b * q1 + c
      let K0 : ℚ := -q1 * A0 + B0 + q0
      have hQpos : 0 < Qq := quad_form_pos a b c q1 ha hpos
      have hQne : ((Qq : ℚ) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hQpos)
      have hconseq : ∀ z ∈ Fz,
          (((z.1 - z0.1 : ℤ) : ℚ) + q1 * ((z.2 - z0.2 : ℤ) : ℚ) = 0) ∧
          (((z.2 - z0.2 : ℤ) : ℚ) * (K0 + ((z.2 - z0.2 : ℤ) : ℚ) * Qq) = 0) := by
        intro z hz
        have hk := hkey z hz
        rw [hqβ] at hk
        let d1 : ℚ := ((z.1 - z0.1 : ℤ) : ℚ)
        let d2 : ℚ := ((z.2 - z0.2 : ℤ) : ℚ)
        have hcomb : ((A0 * d1 + (B0 + q0) * d2 + (a * d1 ^ 2 + b * d1 * d2 + c * d2 ^ 2) : ℚ) : ℝ)
            + α * ((d1 + q1 * d2 : ℚ) : ℝ) = 0 := by
          simp only [d1, d2]
          push_cast at hk ⊢
          linear_combination hk
        obtain ⟨hR, hK⟩ := irrational_rat_add_rat_mul α hA _ _ hcomb
        refine ⟨?_, ?_⟩
        · simpa only [d1, d2] using hK
        · have hd1 : d1 = -q1 * d2 := by linarith [hK]
          have hfac : d2 * (K0 + d2 * Qq)
              = A0 * d1 + (B0 + q0) * d2 + (a * d1 ^ 2 + b * d1 * d2 + c * d2 ^ 2) := by
            simp only [K0, Qq]
            rw [hd1]
            ring
          have hgoal : d2 * (K0 + d2 * Qq) = 0 := by rw [hfac, hR]
          simpa only [d1, d2] using hgoal
      let Y : Finset ℝ := Fz.image (fun z => (z.2 : ℝ) - (z0.2 : ℝ))
      have hYle : Y.card ≤ 2 := by
        apply quad_roots_card_le_two (Qq : ℝ) (K0 : ℝ) 0 hQne Y
        intro y hy
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
        have hfac := (hconseq z hz).2
        have hfacr : ((z.2 : ℝ) - (z0.2 : ℝ))
            * ((K0 : ℝ) + ((z.2 : ℝ) - (z0.2 : ℝ)) * (Qq : ℝ)) = 0 := by
          have h' : ((((z.2 - z0.2 : ℤ) : ℚ) : ℝ))
              * ((K0 : ℝ) + ((((z.2 - z0.2 : ℤ) : ℚ) : ℝ)) * (Qq : ℝ)) = 0 := by
            exact_mod_cast hfac
          push_cast at h'
          simpa using h'
        linear_combination hfacr
      have hinj : Set.InjOn (fun z : ℤ × ℤ => (z.2 : ℝ) - (z0.2 : ℝ)) ↑Fz := by
        intro z hz z' hz' heq
        have heqz : z.2 = z'.2 := by
          have : (z.2 : ℝ) = (z'.2 : ℝ) := by linarith
          exact_mod_cast this
        have hKz := (hconseq z hz).1
        have hKz' := (hconseq z' hz').1
        have hd2q : ((z.2 - z0.2 : ℤ) : ℚ) = ((z'.2 - z0.2 : ℤ) : ℚ) := by
          have : z.2 - z0.2 = z'.2 - z0.2 := by omega
          rw [this]
        have hd1q : ((z.1 - z0.1 : ℤ) : ℚ) = ((z'.1 - z0.1 : ℤ) : ℚ) := by
          rw [← hd2q] at hKz'
          linarith
        have h1 : z.1 = z'.1 := by
          have : (z.1 - z0.1 : ℤ) = (z'.1 - z0.1 : ℤ) := by exact_mod_cast hd1q
          omega
        exact Prod.ext h1 heqz
      have hcard : Fz.card = Y.card := (Finset.card_image_of_injOn hinj).symm
      omega
    · have hsingle : ∀ z ∈ Fz, z = z0 := by
        intro z hz
        have hk := hkey z hz
        let d1 : ℚ := ((z.1 - z0.1 : ℤ) : ℚ)
        let d2 : ℚ := ((z.2 - z0.2 : ℤ) : ℚ)
        have hcomb : ((A0 * d1 + B0 * d2 + (a * d1 ^ 2 + b * d1 * d2 + c * d2 ^ 2) : ℚ) : ℝ)
            + α * (d1 : ℝ) + β * (d2 : ℝ) = 0 := by
          simp only [d1, d2]
          push_cast at hk ⊢
          linear_combination hk
        obtain ⟨hd1, hd2⟩ := rat_relation_force_pair_zero α β hA hB
          (A0 * d1 + B0 * d2 + (a * d1 ^ 2 + b * d1 * d2 + c * d2 ^ 2))
          (z.1 - z0.1) (z.2 - z0.2) hcomb
        exact Prod.ext (by omega) (by omega)
      have hsub : Fz ⊆ {z0} := by
        intro z hz
        rw [hsingle z hz]
        simp
      calc Fz.card ≤ ({z0} : Finset (ℤ × ℤ)).card := card_le_card hsub
        _ = 1 := by simp
        _ ≤ 2 := by norm_num

/-- The shifted quadratic form evaluated on a lattice difference. -/
def shiftDistFun (a b c : ℚ) (u1 u2 : ℝ) (p : (ℤ × ℤ) × (ℤ × ℤ)) : ℝ :=
  shiftQuad a b c u1 u2 (((p.1.1 - p.2.1 : ℤ)) : ℝ) (((p.1.2 - p.2.2 : ℤ)) : ℝ)

/-- Counting step: if every fiber of `g` on `B` has at most two elements,
then `B` has at most twice as many elements as its image. -/
lemma card_le_two_mul_card_image {α : Type*} (B : Finset α) (g : α → ℝ)
    (hg : ∀ t : ℝ, (B.filter (fun b => g b = t)).card ≤ 2) :
    B.card ≤ 2 * (B.image g).card := by
  classical
  calc B.card = ∑ t ∈ B.image g, (B.filter (fun b => g b = t)).card :=
        Finset.card_eq_sum_card_image g B
    _ ≤ ∑ _t ∈ B.image g, 2 := Finset.sum_le_sum (fun t _ => hg t)
    _ = 2 * (B.image g).card := by simp [Finset.sum_const, mul_comm]

/-- A fiber bound for any set mapped injectively into the lattice. -/
lemma card_le_two_mul_image_of_shift_fiber
    (a b c : ℚ) (ha : 0 < a) (hpos : 0 < 4 * a * c - b ^ 2)
    (u1 u2 : ℝ) (hu : ¬ ∃ q1 q2 : ℚ, u1 = (q1 : ℝ) ∧ u2 = (q2 : ℝ))
    (B : Finset (ℤ × ℤ)) (psi : ℤ × ℤ → ℤ × ℤ) (hpsi : Set.InjOn psi ↑B) :
    B.card ≤ 2 * (B.image (fun z => shiftQuad a b c u1 u2
      ((psi z).1 : ℝ) ((psi z).2 : ℝ))).card := by
  classical
  let F : ℤ × ℤ → ℝ := fun z => shiftQuad a b c u1 u2 (z.1 : ℝ) (z.2 : ℝ)
  let g : ℤ × ℤ → ℝ := fun z => F (psi z)
  have hg : ∀ t : ℝ, (B.filter (fun z => g z = t)).card ≤ 2 := by
    intro t
    let S : Finset (ℤ × ℤ) := B.image psi
    have himg : (B.filter (fun z => g z = t)).image psi = S.filter (fun z => F z = t) := by
      ext z
      constructor
      · intro hz
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
        exact mem_filter.mpr ⟨mem_image_of_mem psi (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
      · intro hz
        obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_filter.mp hz).1
        exact mem_image_of_mem psi (mem_filter.mpr ⟨hb, (mem_filter.mp hz).2⟩)
    have hcard : (B.filter (fun z => g z = t)).card = (S.filter (fun z => F z = t)).card := by
      rw [← himg]
      exact (Finset.card_image_of_injOn (s := B.filter (fun z => g z = t)) (f := psi)
        (fun x hx y hy h => hpsi (mem_filter.mp hx).1 (mem_filter.mp hy).1 h)).symm
    rw [hcard]
    exact irrational_shift_fiber_le_two a b c ha hpos u1 u2 hu S t
  have hle := card_le_two_mul_card_image B g hg
  simpa only [g, F] using hle

/-- Theorem 1: the irrational-shift lemma.  For a positive definite rational
quadratic form shifted by an irrational vector, the number of distinct values on
`A × B` is at least half the size of either set. -/
theorem irrational_shift_rational_form_linear
    (a b c : ℚ) (ha : 0 < a) (hpos : 0 < 4 * a * c - b ^ 2)
    (u1 u2 : ℝ) (hu : ¬ ∃ q1 q2 : ℚ, u1 = (q1 : ℝ) ∧ u2 = (q2 : ℝ))
    (A B : Finset (ℤ × ℤ)) :
    (A.Nonempty → B.card ≤ 2 * ((A ×ˢ B).image (shiftDistFun a b c u1 u2)).card) ∧
    (B.Nonempty → A.card ≤ 2 * ((A ×ˢ B).image (shiftDistFun a b c u1 u2)).card) := by
  classical
  constructor
  · intro hA
    obtain ⟨a0, ha0⟩ := hA
    have hpsi : Set.InjOn (fun z : ℤ × ℤ => (a0.1 - z.1, a0.2 - z.2)) ↑B := by
      intro z _ z' _ h
      have h1 : a0.1 - z.1 = a0.1 - z'.1 := (Prod.ext_iff.mp h).1
      have h2 : a0.2 - z.2 = a0.2 - z'.2 := (Prod.ext_iff.mp h).2
      exact Prod.ext (by omega) (by omega)
    have hmain := card_le_two_mul_image_of_shift_fiber a b c ha hpos u1 u2 hu B
      (fun z => (a0.1 - z.1, a0.2 - z.2)) hpsi
    have hsub : B.image (fun z => shiftQuad a b c u1 u2
        ((a0.1 - z.1 : ℤ) : ℝ) ((a0.2 - z.2 : ℤ) : ℝ)) ⊆
        (A ×ˢ B).image (shiftDistFun a b c u1 u2) := by
      intro s hs
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hs
      exact mem_image.mpr ⟨(a0, z), mem_product.mpr ⟨ha0, hz⟩, rfl⟩
    exact le_trans hmain (Nat.mul_le_mul_left 2 (card_le_card hsub))
  · intro hB
    obtain ⟨b0, hb0⟩ := hB
    have hpsi : Set.InjOn (fun z : ℤ × ℤ => (z.1 - b0.1, z.2 - b0.2)) ↑A := by
      intro z _ z' _ h
      have h1 : z.1 - b0.1 = z'.1 - b0.1 := (Prod.ext_iff.mp h).1
      have h2 : z.2 - b0.2 = z'.2 - b0.2 := (Prod.ext_iff.mp h).2
      exact Prod.ext (by omega) (by omega)
    have hmain := card_le_two_mul_image_of_shift_fiber a b c ha hpos u1 u2 hu A
      (fun z => (z.1 - b0.1, z.2 - b0.2)) hpsi
    have hsub : A.image (fun z => shiftQuad a b c u1 u2
        ((z.1 - b0.1 : ℤ) : ℝ) ((z.2 - b0.2 : ℤ) : ℝ)) ⊆
        (A ×ˢ B).image (shiftDistFun a b c u1 u2) := by
      intro s hs
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hs
      exact mem_image.mpr ⟨(z, b0), mem_product.mpr ⟨hz, hb0⟩, rfl⟩
    exact le_trans hmain (Nat.mul_le_mul_left 2 (card_le_card hsub))

/-- The Euclidean corollary: for the shifted squared distance in `ℤ[i]`, the
number of distinct values is at least half the size of either set. -/
theorem euclid_irrational_shift_distinct_distances
    (u1 u2 : ℝ) (hu : ¬ ∃ q1 q2 : ℚ, u1 = (q1 : ℝ) ∧ u2 = (q2 : ℝ))
    (A B : Finset (ℤ × ℤ)) (hA : A.Nonempty) :
    B.card ≤ 2 * ((A ×ˢ B).image (fun p =>
      ((((p.1.1 - p.2.1 : ℤ)) : ℝ) + u1) ^ 2
        + ((((p.1.2 - p.2.2 : ℤ)) : ℝ) + u2) ^ 2)).card := by
  have h := (irrational_shift_rational_form_linear 1 0 1
    (by norm_num) (by norm_num) u1 u2 hu A B).1 hA
  have himg : (A ×ˢ B).image (shiftDistFun 1 0 1 u1 u2)
      = (A ×ˢ B).image (fun p =>
          ((((p.1.1 - p.2.1 : ℤ)) : ℝ) + u1) ^ 2
            + ((((p.1.2 - p.2.2 : ℤ)) : ℝ) + u2) ^ 2) := by
    apply Finset.image_congr
    intro p _
    simp only [shiftDistFun, shiftQuad]
    norm_num
  rw [himg] at h
  exact h

end OMA.Erdos661
