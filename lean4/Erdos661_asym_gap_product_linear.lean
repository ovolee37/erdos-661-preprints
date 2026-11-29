import Mathlib

open Finset
open scoped BigOperators

namespace OMA.Erdos661

lemma lin_extract (α β : ℝ)
    (hlin : LinearIndependent ℚ ![1, α, β, α^2, β^2])
    (a0 a1 a2 a3 a4 : ℚ)
    (h : a0 + a1*α + a2*β + a3*α^2 + a4*β^2 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 := by
  let g : Fin 5 → ℚ := ![a0, a1, a2, a3, a4]
  let v : Fin 5 → ℝ := ![1, α, β, α^2, β^2]
  have hterm : ∀ i, g i • v i = (g i : ℝ) * v i := by
    intro i
    rw [Algebra.smul_def]
    simp
  have hsum : (∑ i : Fin 5, g i • v i) = 0 := by
    simp only [hterm]
    simp only [g, v, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one, mul_one, add_zero]
    ring_nf at h ⊢
    exact h
  have hall := (Fintype.linearIndependent_iff.mp hlin) g hsum
  exact ⟨hall 0, hall 1, hall 2, hall 3, hall 4⟩


/-- Integer tuple (r1,r2,s1,s2) of gap coefficients. -/
@[ext]
structure Quad where
  r1 : ℤ
  r2 : ℤ
  s1 : ℤ
  s2 : ℤ
deriving DecidableEq

/-- The five integer invariants of a difference vector. -/
@[ext]
structure Invs where
  I0 : ℤ
  I1 : ℤ
  I2 : ℤ
  I3 : ℤ
  I4 : ℤ
deriving DecidableEq

/-- The five integer invariants of a difference vector. -/
def Inv (q : Quad) : Invs :=
  ⟨q.r1 ^ 2 + q.s1 ^ 2, q.r1 * q.r2, q.s1 * q.s2, q.r2 ^ 2, q.s2 ^ 2⟩

/-- Squared distance in P_1(alpha) x P_2(beta) for coefficient tuple q. -/
noncomputable def dist2 (α β : ℝ) (q : Quad) : ℝ :=
  (q.r1 : ℝ) ^ 2 + (q.s1 : ℝ) ^ 2
    + 2 * α * ((q.r1 : ℝ) * (q.r2 : ℝ))
    + 2 * β * ((q.s1 : ℝ) * (q.s2 : ℝ))
    + α ^ 2 * (q.r2 : ℝ) ^ 2 + β ^ 2 * (q.s2 : ℝ) ^ 2

/-- Integer-coefficient extraction from the five Q-independent monomials. -/
lemma lin_extract_int (α β : ℝ)
    (hlin : LinearIndependent ℚ ![1, α, β, α ^ 2, β ^ 2])
    (a0 a1 a2 a3 a4 : ℤ)
    (h : (a0 : ℝ) + (a1 : ℝ) * α + (a2 : ℝ) * β
      + (a3 : ℝ) * α ^ 2 + (a4 : ℝ) * β ^ 2 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 := by
  have h' : ((a0 : ℚ) : ℝ) + ((a1 : ℚ) : ℝ) * α + ((a2 : ℚ) : ℝ) * β
      + ((a3 : ℚ) : ℝ) * α ^ 2 + ((a4 : ℚ) : ℝ) * β ^ 2 = 0 := by
    push_cast
    exact h
  have hq := lin_extract α β hlin (a0 : ℚ) (a1 : ℚ) (a2 : ℚ) (a3 : ℚ) (a4 : ℚ) h'
  exact ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2.1, by exact_mod_cast hq.2.2.1,
    by exact_mod_cast hq.2.2.2.1, by exact_mod_cast hq.2.2.2.2⟩

/-- Five-invariant injection: equal squared distances force equal invariants. -/
theorem Inv_eq_of_dist2_eq (α β : ℝ)
    (hlin : LinearIndependent ℚ ![1, α, β, α ^ 2, β ^ 2])
    {q q' : Quad} (h : dist2 α β q = dist2 α β q') : Inv q = Inv q' := by
  let d0 : ℤ := (q.r1 ^ 2 + q.s1 ^ 2) - (q'.r1 ^ 2 + q'.s1 ^ 2)
  let d1 : ℤ := q.r1 * q.r2 - q'.r1 * q'.r2
  let d2 : ℤ := q.s1 * q.s2 - q'.s1 * q'.s2
  let d3 : ℤ := q.r2 ^ 2 - q'.r2 ^ 2
  let d4 : ℤ := q.s2 ^ 2 - q'.s2 ^ 2
  have hzero : (d0 : ℝ) + (2 * d1 : ℤ) * α + (2 * d2 : ℤ) * β
      + (d3 : ℝ) * α ^ 2 + (d4 : ℝ) * β ^ 2 = 0 := by
    dsimp [dist2] at h
    dsimp [d0, d1, d2, d3, d4]
    push_cast
    linarith
  have hc := lin_extract_int α β hlin d0 (2 * d1) (2 * d2) d3 d4 hzero
  have hd0 : d0 = 0 := hc.1
  have hd1 : d1 = 0 := by omega
  have hd2 : d2 = 0 := by omega
  have hd3 : d3 = 0 := hc.2.2.2.1
  have hd4 : d4 = 0 := hc.2.2.2.2
  simp only [d0, d1, d2, d3, d4] at hd0 hd1 hd2 hd3 hd4
  refine Invs.ext ?_ ?_ ?_ ?_ ?_ <;> simp only [Inv] <;>
    linarith [hd0, hd1, hd2, hd3, hd4]


/-- Generic fiber bound: if r2^2 and s2^2 are both nonzero, at most
four coefficient tuples share the same five invariants. -/
lemma fiber_le_four_both (S : Finset Quad) (I : Invs)
    (hS : ∀ q ∈ S, Inv q = I) (h3 : I.I3 ≠ 0) (h4 : I.I4 ≠ 0) :
    S.card ≤ 4 := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨q0, hq0⟩ := hne
    have hq0I := hS q0 hq0
    let f : Quad → ℤ × ℤ := fun q => (q.r2, q.s2)
    have hinj : Set.InjOn f ↑S := by
      intro q hq q' hq' heq
      have hxx : q.r2 = q'.r2 := congrArg Prod.fst heq
      have hyy : q.s2 = q'.s2 := congrArg Prod.snd heq
      have hqI := hS q hq
      have hq'I := hS q' hq'
      have hI1 : q.r1 * q.r2 = q'.r1 * q'.r2 := by
        have h1 := congrArg Invs.I1 hqI
        have h2 := congrArg Invs.I1 hq'I
        simpa [Inv] using h1.trans h2.symm
      have hI2 : q.s1 * q.s2 = q'.s1 * q'.s2 := by
        have h1 := congrArg Invs.I2 hqI
        have h2 := congrArg Invs.I2 hq'I
        simpa [Inv] using h1.trans h2.symm
      have hr2ne : q'.r2 ≠ 0 := by
        rw [← hxx]
        intro h0
        have hq3 : q.r2 ^ 2 = I.I3 := by simpa [Inv] using congrArg Invs.I3 hqI
        rw [h0] at hq3
        exact h3 (by simpa using hq3.symm)
      have hs2ne : q'.s2 ≠ 0 := by
        rw [← hyy]
        intro h0
        have hq4 : q.s2 ^ 2 = I.I4 := by simpa [Inv] using congrArg Invs.I4 hqI
        rw [h0] at hq4
        exact h4 (by simpa using hq4.symm)
      have h1 : q.r1 = q'.r1 := by
        apply mul_right_cancel₀ hr2ne
        rw [← hxx] at hI1 ⊢
        exact hI1
      have h2 : q.s1 = q'.s1 := by
        apply mul_right_cancel₀ hs2ne
        rw [← hyy] at hI2 ⊢
        exact hI2
      exact Quad.ext h1 hxx h2 hyy
    have himage : S.image f ⊆
        ({q0.r2, -q0.r2} : Finset ℤ) ×ˢ ({q0.s2, -q0.s2} : Finset ℤ) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hqI := hS q hq
      have hx : q.r2 ^ 2 = q0.r2 ^ 2 := by
        have h1 := congrArg Invs.I3 hqI
        have h2 := congrArg Invs.I3 hq0I
        simpa [Inv] using h1.trans h2.symm
      have hy : q.s2 ^ 2 = q0.s2 ^ 2 := by
        have h1 := congrArg Invs.I4 hqI
        have h2 := congrArg Invs.I4 hq0I
        simpa [Inv] using h1.trans h2.symm
      have hx' := eq_or_eq_neg_of_sq_eq_sq q.r2 q0.r2 hx
      have hy' := eq_or_eq_neg_of_sq_eq_sq q.s2 q0.s2 hy
      rw [Finset.mem_product]
      constructor
      · dsimp [f]
        rcases hx' with h | h <;> simp [h]
      · dsimp [f]
        rcases hy' with h | h <;> simp [h]
    have hcard : S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    rw [hcard]
    calc (S.image f).card ≤
        (({q0.r2, -q0.r2} : Finset ℤ) ×ˢ ({q0.s2, -q0.s2} : Finset ℤ)).card :=
          Finset.card_le_card himage
      _ = ({q0.r2, -q0.r2} : Finset ℤ).card *
          ({q0.s2, -q0.s2} : Finset ℤ).card := Finset.card_product ..
      _ ≤ 2 * 2 := by
        apply Nat.mul_le_mul
        · simpa using Finset.card_insert_le q0.r2 ({-q0.r2} : Finset ℤ)
        · simpa using Finset.card_insert_le q0.s2 ({-q0.s2} : Finset ℤ)
      _ = 4 := by norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp


/-- Half-boundary fiber bound: r2 = 0, s2 != 0. -/
lemma fiber_le_four_r2_zero (S : Finset Quad) (I : Invs)
    (hS : ∀ q ∈ S, Inv q = I) (h3 : I.I3 = 0) (h4 : I.I4 ≠ 0) :
    S.card ≤ 4 := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨q0, hq0⟩ := hne
    have hq0I := hS q0 hq0
    have hq0_4 : q0.s2 ^ 2 = I.I4 := by
      simpa [Inv] using congrArg Invs.I4 hq0I
    have hs2ne : q0.s2 ≠ 0 := by
      intro h0
      rw [h0] at hq0_4
      exact h4 (by simpa using hq0_4.symm)
    let f : Quad → ℤ × ℤ := fun q => (q.r1, q.s2)
    have hinj : Set.InjOn f ↑S := by
      intro q hq q' hq' heq
      have hx : q.r1 = q'.r1 := congrArg Prod.fst heq
      have hy : q.s2 = q'.s2 := congrArg Prod.snd heq
      have hqI := hS q hq
      have hq'I := hS q' hq'
      have hr2 : q.r2 = 0 := by
        have h : q.r2 ^ 2 = I.I3 := by simpa [Inv] using congrArg Invs.I3 hqI
        rw [h3] at h
        simpa [pow_two] using h
      have hr2' : q'.r2 = 0 := by
        have h : q'.r2 ^ 2 = I.I3 := by simpa [Inv] using congrArg Invs.I3 hq'I
        rw [h3] at h
        simpa [pow_two] using h
      have hI2 : q.s1 * q.s2 = q'.s1 * q'.s2 := by
        have h1 := congrArg Invs.I2 hqI
        have h2 := congrArg Invs.I2 hq'I
        simpa [Inv] using h1.trans h2.symm
      have hs2ne_q : q.s2 ≠ 0 := by
        intro h0
        have h4q : q.s2 ^ 2 = I.I4 := by simpa [Inv] using congrArg Invs.I4 hqI
        rw [h0] at h4q
        exact h4 (by simpa using h4q.symm)
      have h1 : q.s1 = q'.s1 := by
        apply mul_right_cancel₀ hs2ne_q
        rw [← hy] at hI2
        exact hI2
      have hr2eq : q.r2 = q'.r2 := by rw [hr2, hr2']
      exact Quad.ext hx hr2eq h1 hy
    have himage : S.image f ⊆
        ({q0.r1, -q0.r1} : Finset ℤ) ×ˢ ({q0.s2, -q0.s2} : Finset ℤ) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hqI := hS q hq
      have hy : q.s2 ^ 2 = q0.s2 ^ 2 := by
        have h1 := congrArg Invs.I4 hqI
        have h2 := congrArg Invs.I4 hq0I
        simpa [Inv] using h1.trans h2.symm
      have hI2 : q.s1 * q.s2 = q0.s1 * q0.s2 := by
        have h1 := congrArg Invs.I2 hqI
        have h2 := congrArg Invs.I2 hq0I
        simpa [Inv] using h1.trans h2.symm
      have hs1sq : q.s1 ^ 2 = q0.s1 ^ 2 := by
        have hsq : q.s1 ^ 2 * q.s2 ^ 2 = q0.s1 ^ 2 * q0.s2 ^ 2 := by
          calc q.s1 ^ 2 * q.s2 ^ 2 = (q.s1 * q.s2) ^ 2 := by ring
            _ = (q0.s1 * q0.s2) ^ 2 := by rw [hI2]
            _ = q0.s1 ^ 2 * q0.s2 ^ 2 := by ring
        rw [hy] at hsq
        exact mul_right_cancel₀ (pow_ne_zero 2 hs2ne) hsq
      have hI0 : q.r1 ^ 2 + q.s1 ^ 2 = q0.r1 ^ 2 + q0.s1 ^ 2 := by
        have h1 := congrArg Invs.I0 hqI
        have h2 := congrArg Invs.I0 hq0I
        simpa [Inv] using h1.trans h2.symm
      have hr1sq : q.r1 ^ 2 = q0.r1 ^ 2 := by linarith
      have hx' := eq_or_eq_neg_of_sq_eq_sq q.r1 q0.r1 hr1sq
      have hy' := eq_or_eq_neg_of_sq_eq_sq q.s2 q0.s2 hy
      rw [Finset.mem_product]
      constructor
      · dsimp [f]
        rcases hx' with h | h <;> simp [h]
      · dsimp [f]
        rcases hy' with h | h <;> simp [h]
    have hcard : S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    rw [hcard]
    calc (S.image f).card ≤
        (({q0.r1, -q0.r1} : Finset ℤ) ×ˢ ({q0.s2, -q0.s2} : Finset ℤ)).card :=
          Finset.card_le_card himage
      _ = ({q0.r1, -q0.r1} : Finset ℤ).card *
          ({q0.s2, -q0.s2} : Finset ℤ).card := Finset.card_product ..
      _ ≤ 2 * 2 := by
        apply Nat.mul_le_mul
        · simpa using Finset.card_insert_le q0.r1 ({-q0.r1} : Finset ℤ)
        · simpa using Finset.card_insert_le q0.s2 ({-q0.s2} : Finset ℤ)
      _ = 4 := by norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp


/-- Half-boundary fiber bound: r2 != 0, s2 = 0 (symmetric). -/
lemma fiber_le_four_s2_zero (S : Finset Quad) (I : Invs)
    (hS : ∀ q ∈ S, Inv q = I) (h3 : I.I3 ≠ 0) (h4 : I.I4 = 0) :
    S.card ≤ 4 := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨q0, hq0⟩ := hne
    have hq0I := hS q0 hq0
    have hq0_3 : q0.r2 ^ 2 = I.I3 := by
      simpa [Inv] using congrArg Invs.I3 hq0I
    have hr2ne : q0.r2 ≠ 0 := by
      intro h0
      rw [h0] at hq0_3
      exact h3 (by simpa using hq0_3.symm)
    let f : Quad → ℤ × ℤ := fun q => (q.r2, q.s1)
    have hinj : Set.InjOn f ↑S := by
      intro q hq q' hq' heq
      have hx : q.r2 = q'.r2 := congrArg Prod.fst heq
      have hy : q.s1 = q'.s1 := congrArg Prod.snd heq
      have hqI := hS q hq
      have hq'I := hS q' hq'
      have hs2 : q.s2 = 0 := by
        have h : q.s2 ^ 2 = I.I4 := by simpa [Inv] using congrArg Invs.I4 hqI
        rw [h4] at h
        simpa [pow_two] using h
      have hs2' : q'.s2 = 0 := by
        have h : q'.s2 ^ 2 = I.I4 := by simpa [Inv] using congrArg Invs.I4 hq'I
        rw [h4] at h
        simpa [pow_two] using h
      have hI1 : q.r1 * q.r2 = q'.r1 * q'.r2 := by
        have h1 := congrArg Invs.I1 hqI
        have h2 := congrArg Invs.I1 hq'I
        simpa [Inv] using h1.trans h2.symm
      have hr2ne_q : q.r2 ≠ 0 := by
        intro h0
        have h3q : q.r2 ^ 2 = I.I3 := by simpa [Inv] using congrArg Invs.I3 hqI
        rw [h0] at h3q
        exact h3 (by simpa using h3q.symm)
      have h1 : q.r1 = q'.r1 := by
        apply mul_right_cancel₀ hr2ne_q
        rw [← hx] at hI1
        exact hI1
      have hs2eq : q.s2 = q'.s2 := by rw [hs2, hs2']
      exact Quad.ext h1 hx hy hs2eq
    have himage : S.image f ⊆
        ({q0.r2, -q0.r2} : Finset ℤ) ×ˢ ({q0.s1, -q0.s1} : Finset ℤ) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hqI := hS q hq
      have hx : q.r2 ^ 2 = q0.r2 ^ 2 := by
        have h1 := congrArg Invs.I3 hqI
        have h2 := congrArg Invs.I3 hq0I
        simpa [Inv] using h1.trans h2.symm
      have hI1 : q.r1 * q.r2 = q0.r1 * q0.r2 := by
        have h1 := congrArg Invs.I1 hqI
        have h2 := congrArg Invs.I1 hq0I
        simpa [Inv] using h1.trans h2.symm
      have hr1sq : q.r1 ^ 2 = q0.r1 ^ 2 := by
        have hsq : q.r1 ^ 2 * q.r2 ^ 2 = q0.r1 ^ 2 * q0.r2 ^ 2 := by
          calc q.r1 ^ 2 * q.r2 ^ 2 = (q.r1 * q.r2) ^ 2 := by ring
            _ = (q0.r1 * q0.r2) ^ 2 := by rw [hI1]
            _ = q0.r1 ^ 2 * q0.r2 ^ 2 := by ring
        rw [hx] at hsq
        exact mul_right_cancel₀ (pow_ne_zero 2 hr2ne) hsq
      have hI0 : q.r1 ^ 2 + q.s1 ^ 2 = q0.r1 ^ 2 + q0.s1 ^ 2 := by
        have h1 := congrArg Invs.I0 hqI
        have h2 := congrArg Invs.I0 hq0I
        simpa [Inv] using h1.trans h2.symm
      have hs1sq : q.s1 ^ 2 = q0.s1 ^ 2 := by linarith
      have hx' := eq_or_eq_neg_of_sq_eq_sq q.r2 q0.r2 hx
      have hy' := eq_or_eq_neg_of_sq_eq_sq q.s1 q0.s1 hs1sq
      rw [Finset.mem_product]
      constructor
      · dsimp [f]
        rcases hx' with h | h <;> simp [h]
      · dsimp [f]
        rcases hy' with h | h <;> simp [h]
    have hcard : S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    rw [hcard]
    calc (S.image f).card ≤
        (({q0.r2, -q0.r2} : Finset ℤ) ×ˢ ({q0.s1, -q0.s1} : Finset ℤ)).card :=
          Finset.card_le_card himage
      _ = ({q0.r2, -q0.r2} : Finset ℤ).card *
          ({q0.s1, -q0.s1} : Finset ℤ).card := Finset.card_product ..
      _ ≤ 2 * 2 := by
        apply Nat.mul_le_mul
        · simpa using Finset.card_insert_le q0.r2 ({-q0.r2} : Finset ℤ)
        · simpa using Finset.card_insert_le q0.s1 ({-q0.s1} : Finset ℤ)
      _ = 4 := by norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Combined fiber bound: for (r2,s2) != (0,0), at most four tuples
share the same five invariants. -/
lemma fiber_le_four_of_ne (S : Finset Quad) (I : Invs)
    (hS : ∀ q ∈ S, Inv q = I) (hne : I.I3 ≠ 0 ∨ I.I4 ≠ 0) :
    S.card ≤ 4 := by
  by_cases h3 : I.I3 = 0
  · have h4 : I.I4 ≠ 0 := by
      rcases hne with h | h
      · exact absurd h3 h
      · exact h
    exact fiber_le_four_r2_zero S I hS h3 h4
  · by_cases h4 : I.I4 = 0
    · exact fiber_le_four_s2_zero S I hS h3 h4
    · exact fiber_le_four_both S I hS h3 h4


/-- Weaker <= 8 form of the fiber bound. -/
lemma fiber_le_eight_of_ne (S : Finset Quad) (I : Invs)
    (hS : ∀ q ∈ S, Inv q = I) (hne : I.I3 ≠ 0 ∨ I.I4 ≠ 0) :
    S.card ≤ 8 := by
  exact le_trans (fiber_le_four_of_ne S I hS hne) (by norm_num)

/-- Energy and linear distance conclusion of Theorem 3.2.
The generic bound Qgen <= 4 n^3 comes from fiber_le_four_of_ne;
the boundary bound Qbd <= 12 n^3 is the abstract sum-of-two-squares
hypothesis. -/
theorem asym_gap_product_linear
    (D : Finset ℝ) (n β Qgen Qbd Q : ℝ)
    (hgen : Qgen ≤ 4 * n ^ 3)
    (hbd : Qbd ≤ 12 * n ^ 3)
    (hQ : Q ≤ Qgen + Qbd)
    (hD : (β * n * (β * n)) ^ 2 ≤ (D.card : ℝ) * Q)
    (hn : 0 < n) (hQpos : 0 < Q) :
    (D.card : ℝ) ≥ β ^ 4 * n / 16 := by
  have hQ16 : Q ≤ 16 * n ^ 3 := by linarith
  have h1 : (D.card : ℝ) ≥ (β * n * (β * n)) ^ 2 / Q := by
    rw [ge_iff_le, div_le_iff₀ hQpos]
    exact hD
  have h2 : (β * n * (β * n)) ^ 2 / (16 * n ^ 3) ≤
      (β * n * (β * n)) ^ 2 / Q := by
    gcongr
  have h3 : (β * n * (β * n)) ^ 2 / (16 * n ^ 3) = β ^ 4 * n / 16 := by
    field_simp [hn.ne']
  linarith


/-- Abstract energy assembly: if every class carries at most 4n pairs
and the total number of pairs is at most n^2, then sum w^2 <= 4 n^3. -/
lemma energy_le_of_fiber_le_four {ι : Type*} [Fintype ι] (w : ι → ℕ) (n : ℝ)
    (hn : 0 < n)
    (hfib : ∀ i, (w i : ℝ) ≤ 4 * n)
    (hsum : (∑ i, (w i : ℝ)) ≤ n ^ 2) :
    (∑ i, (w i : ℝ) ^ 2) ≤ 4 * n ^ 3 := by
  calc (∑ i : ι, (w i : ℝ) ^ 2) ≤ ∑ i : ι, (4 * n) * (w i : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hfib i) (Nat.cast_nonneg (w i))
    _ = (4 * n) * ∑ i : ι, (w i : ℝ) := by
        exact (Finset.mul_sum (s := (Finset.univ : Finset ι))
          (f := fun i => (w i : ℝ)) (a := 4 * n)).symm
    _ ≤ (4 * n) * n ^ 2 := by
        apply mul_le_mul_of_nonneg_left hsum
        positivity
    _ = 4 * n ^ 3 := by ring

/-- Version of Theorem 3.2 where the generic energy bound is derived
from the per-class fiber bound and the total pair count. -/
theorem asym_gap_product_linear_of_classes
    {ι : Type*} [Fintype ι] (w : ι → ℕ) (D : Finset ℝ) (n β Qbd Q : ℝ)
    (hfib : ∀ i, (w i : ℝ) ≤ 4 * n)
    (hsum : (∑ i, (w i : ℝ)) ≤ n ^ 2)
    (hbd : Qbd ≤ 12 * n ^ 3)
    (hQ : Q ≤ (∑ i, (w i : ℝ) ^ 2) + Qbd)
    (hD : (β * n * (β * n)) ^ 2 ≤ (D.card : ℝ) * Q)
    (hn : 0 < n) (hQpos : 0 < Q) :
    (D.card : ℝ) ≥ β ^ 4 * n / 16 := by
  have hgen : (∑ i, (w i : ℝ) ^ 2) ≤ 4 * n ^ 3 :=
    energy_le_of_fiber_le_four w n hn hfib hsum
  exact asym_gap_product_linear D n β (∑ i, (w i : ℝ) ^ 2) Qbd Q
    hgen hbd hQ hD hn hQpos

end OMA.Erdos661
