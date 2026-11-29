import Mathlib

/-!
# Euler-Parseval bridge, part 1

This file formalizes the deterministic circle-sum bridge

  sum_{a in A} sum_{b in B} w (a - b) <= C * min |A| |B| * |D(A,B) \ {0}|

from a uniform bound `C` on every norm circle, together with the
finite 2D character orthogonality on `ZMod M x ZMod M` which is the
first ingredient of the torus Parseval lemma.

No admits, no custom axioms.
-/

open Finset
open scoped BigOperators

namespace OMA.Erdos661

/-- Difference set of two finsets in `Z x Z`. -/
def diffSet (A B : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  A.biUnion (fun a => B.image (fun b => a - b))

/-- Nonzero differences. -/
def Dnon (A B : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (diffSet A B).filter (fun z => z ≠ 0)

/-- The squared norm as an integer. -/
def normZ (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + z.2 ^ 2

/-- The squared norm as a natural number. -/
def normNat (z : ℤ × ℤ) : ℕ := z.1.natAbs ^ 2 + z.2.natAbs ^ 2

lemma normNat_cast (z : ℤ × ℤ) : (normNat z : ℤ) = normZ z := by
  simp [normNat, normZ]

lemma normNat_eq_of_normZ_eq {z : ℤ × ℤ} {t : ℕ} (h : normZ z = (t : ℤ)) :
    normNat z = t := by
  apply Nat.cast_injective (R := ℤ)
  rw [normNat_cast, h]

lemma normZ_eq_of_normNat_eq {z : ℤ × ℤ} {t : ℕ} (h : normNat z = t) :
    normZ z = (t : ℤ) := by
  rw [← normNat_cast z, h]

lemma normNat_pos_of_ne_zero {z : ℤ × ℤ} (hz : z ≠ 0) : 0 < normNat z := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  have hc : (normNat z : ℤ) = 0 := by exact_mod_cast h0
  rw [normNat_cast, normZ] at hc
  have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  exact hz (Prod.ext h1 h2)

/-- **Lemma 1.**  If every norm circle carries weighted mass at most `C`,
then the full bilinear weighted sum is at most
`C * min |A| |B| * |D(A,B) \ {0}|`. -/
theorem circle_weight_sum_le_distinct_distances
    (A B : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hw_nonneg : ∀ z, 0 ≤ w z) (hw_zero : w 0 = 0)
    (h_circle : ∀ t : ℕ, 0 < t →
      (∑ z ∈ (diffSet A B).filter (fun z => normZ z = (t : ℤ)), w z) ≤ C) :
    (∑ a ∈ A, ∑ b ∈ B, w (a - b)) ≤
      C * (min A.card B.card : ℝ) * (((Dnon A B).image normNat).card) := by
  classical
  -- Rewrite the double sum as a sum over the product.
  have hprod : (∑ a ∈ A, ∑ b ∈ B, w (a - b))
      = ∑ p ∈ A.product B, w (p.1 - p.2) := by
    exact (Finset.sum_product (s := A) (t := B)
      (f := fun p : (ℤ × ℤ) × (ℤ × ℤ) => w (p.1 - p.2))).symm
  rw [hprod]
  -- Group by the difference value.
  have hmaps : Set.MapsTo (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1 - p.2)
      (↑(A.product B) : Set ((ℤ × ℤ) × (ℤ × ℤ))) (↑(diffSet A B) : Set (ℤ × ℤ)) := by
    intro p hp
    rw [Finset.mem_coe] at hp ⊢
    exact Finset.mem_biUnion.mpr ⟨p.1, (Finset.mem_product.mp hp).1,
      Finset.mem_image.mpr ⟨p.2, (Finset.mem_product.mp hp).2, rfl⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := A.product B) (t := diffSet A B)
    (g := fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1 - p.2)
    (f := fun p => w (p.1 - p.2)) hmaps]
  -- Bound each fiber.
  have hinner : ∀ d ∈ diffSet A B,
      (∑ p ∈ (A.product B).filter (fun p => p.1 - p.2 = d), w (p.1 - p.2))
        ≤ (min A.card B.card : ℝ) * w d := by
    intro d hd
    have hcongr : (∑ p ∈ (A.product B).filter (fun p => p.1 - p.2 = d),
          w (p.1 - p.2))
        = (∑ p ∈ (A.product B).filter (fun p => p.1 - p.2 = d), w d) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((A.product B).filter (fun p => p.1 - p.2 = d)).card
        ≤ min A.card B.card := by
      apply le_min
      · let s : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
          (A.product B).filter (fun p => p.1 - p.2 = d)
        have hinj : Set.InjOn (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1)
            (↑s : Set ((ℤ × ℤ) × (ℤ × ℤ))) := by
          intro p hp q hq hpq
          have hp' : p.1 - p.2 = d := (Finset.mem_filter.mp hp).2
          have hq' : q.1 - q.2 = d := (Finset.mem_filter.mp hq).2
          have hd : p.1 - p.2 = q.1 - q.2 := by rw [hp', hq']
          have hpq' : p.1 = q.1 := hpq
          have h2 : p.2 = q.2 := by
            rw [← hpq'] at hd
            exact sub_right_inj.mp hd
          exact Prod.ext hpq h2
        calc s.card = (s.image (fun p => p.1)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ A.card := by
              apply Finset.card_le_card
              intro a ha
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
              exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · let s : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
          (A.product B).filter (fun p => p.1 - p.2 = d)
        have hinj : Set.InjOn (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2)
            (↑s : Set ((ℤ × ℤ) × (ℤ × ℤ))) := by
          intro p hp q hq hpq
          have hp' : p.1 - p.2 = d := (Finset.mem_filter.mp hp).2
          have hq' : q.1 - q.2 = d := (Finset.mem_filter.mp hq).2
          have hd : p.1 - p.2 = q.1 - q.2 := by rw [hp', hq']
          have hpq' : p.2 = q.2 := hpq
          have h1 : p.1 = q.1 := by
            rw [← hpq'] at hd
            exact sub_left_inj.mp hd
          exact Prod.ext h1 hpq
        calc s.card = (s.image (fun p => p.2)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ B.card := by
              apply Finset.card_le_card
              intro b hb
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
              exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have hle : (((A.product B).filter (fun p => p.1 - p.2 = d)).card : ℝ)
        ≤ (min A.card B.card : ℝ) := by exact_mod_cast hcard
    exact mul_le_mul_of_nonneg_right hle (hw_nonneg d)
  calc (∑ d ∈ diffSet A B,
        ∑ p ∈ (A.product B).filter (fun p => p.1 - p.2 = d), w (p.1 - p.2))
      ≤ ∑ d ∈ diffSet A B, (min A.card B.card : ℝ) * w d :=
        Finset.sum_le_sum hinner
    _ = (min A.card B.card : ℝ) * ∑ d ∈ diffSet A B, w d := by
        rw [Finset.mul_sum]
    _ ≤ (min A.card B.card : ℝ) * (C * (((Dnon A B).image normNat).card)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        -- Bound the unweighted difference sum by `C` per distinct norm.
        have hsub : (diffSet A B).filter (fun z => z ≠ 0) ⊆ diffSet A B :=
          Finset.filter_subset _ _
        have hzero : ∀ z ∈ diffSet A B, z ∉ (diffSet A B).filter (fun z => z ≠ 0) →
            w z = 0 := by
          intro z hz hznot
          have hz0 : z = 0 := by
            by_contra h
            exact hznot (Finset.mem_filter.mpr ⟨hz, h⟩)
          rw [hz0, hw_zero]
        have hD : (∑ z ∈ diffSet A B, w z) = ∑ z ∈ Dnon A B, w z := by
          change (∑ z ∈ diffSet A B, w z)
            = ∑ z ∈ (diffSet A B).filter (fun z => z ≠ 0), w z
          exact (Finset.sum_subset hsub hzero).symm
        rw [hD]
        -- Group by norm.
        let g : ℤ × ℤ → ℕ := normNat
        have hmaps2 : Set.MapsTo g (↑(Dnon A B) : Set (ℤ × ℤ))
            (↑((Dnon A B).image g) : Set ℕ) := by
          intro z hz
          exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
        rw [← Finset.sum_fiberwise_of_maps_to (s := Dnon A B) (t := (Dnon A B).image g)
          (g := g) (f := w) hmaps2]
        have hinner2 : ∀ t ∈ (Dnon A B).image g,
            (∑ z ∈ (Dnon A B).filter (fun z => g z = t), w z) ≤ C := by
          intro t ht
          obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.mp ht
          have hz0ne : z0 ≠ 0 := (Finset.mem_filter.mp hz0).2
          have htpos : 0 < g z0 := normNat_pos_of_ne_zero hz0ne
          have hsub2 : (Dnon A B).filter (fun z => g z = g z0) ⊆
              (diffSet A B).filter (fun z => normZ z = ((g z0 : ℕ) : ℤ)) := by
            intro z hz
            rw [Finset.mem_filter] at hz ⊢
            refine ⟨?_, ?_⟩
            · exact (Finset.mem_filter.mp hz.1).1
            · have hgz : g z = g z0 := hz.2
              calc normZ z = (g z : ℤ) := (normNat_cast z).symm
                _ = (g z0 : ℤ) := by rw [hgz]
          calc (∑ z ∈ (Dnon A B).filter (fun z => g z = g z0), w z)
              ≤ ∑ z ∈ (diffSet A B).filter (fun z => normZ z = ((g z0 : ℕ) : ℤ)),
                  w z := by
                apply Finset.sum_le_sum_of_subset_of_nonneg hsub2
                intro z hz hznot
                exact hw_nonneg z
            _ ≤ C := h_circle (g z0) htpos
        calc (∑ t ∈ (Dnon A B).image g,
              ∑ z ∈ (Dnon A B).filter (fun z => g z = t), w z)
            ≤ ∑ t ∈ (Dnon A B).image g, C := Finset.sum_le_sum hinner2
          _ = C * (((Dnon A B).image normNat).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              simp only [g]
              ring
    _ = C * (min A.card B.card : ℝ) * (((Dnon A B).image normNat).card : ℝ) := by ring

/-- The `w <= g / r2` special case: a uniform bound on `g` and the
fiber-size hypothesis give the circle hypothesis. -/
theorem circle_weight_sum_le_of_le_inv_r2
    (A B : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (g : ℕ → ℝ) (r2 : ℕ → ℕ)
    (hw_nonneg : ∀ z, 0 ≤ w z) (hw_zero : w 0 = 0)
    (hg : ∀ t : ℕ, 0 < t → g t ≤ C)
    (hg_nonneg : ∀ t : ℕ, 0 ≤ g t)
    (hr2pos : ∀ t : ℕ, 0 < t → 0 < r2 t)
    (hfiber : ∀ t : ℕ, 0 < t →
      ((diffSet A B).filter (fun z => normNat z = t)).card ≤ r2 t)
    (hwle : ∀ z, w z ≤ g (normNat z) / (r2 (normNat z) : ℝ)) :
    (∑ a ∈ A, ∑ b ∈ B, w (a - b)) ≤
      C * (min A.card B.card : ℝ) * (((Dnon A B).image normNat).card) := by
  apply circle_weight_sum_le_distinct_distances A B w C hC hw_nonneg hw_zero
  intro t ht
  have hset : (diffSet A B).filter (fun z => normZ z = (t : ℤ))
      = (diffSet A B).filter (fun z => normNat z = t) := by
    apply Finset.filter_congr
    intro z hz
    constructor
    · intro h
      exact normNat_eq_of_normZ_eq h
    · intro h
      exact normZ_eq_of_normNat_eq h
  rw [hset]
  calc (∑ z ∈ (diffSet A B).filter (fun z => normNat z = t), w z)
      ≤ ∑ z ∈ (diffSet A B).filter (fun z => normNat z = t),
          g t / (r2 t : ℝ) := by
        apply Finset.sum_le_sum
        intro z hz
        have hzt : normNat z = t := (Finset.mem_filter.mp hz).2
        calc w z ≤ g (normNat z) / (r2 (normNat z) : ℝ) := hwle z
          _ = g t / (r2 t : ℝ) := by rw [hzt]
    _ = (((diffSet A B).filter (fun z => normNat z = t)).card : ℝ)
          * (g t / (r2 t : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (r2 t : ℝ) * (g t / (r2 t : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg (hg_nonneg t) (le_of_lt (by exact_mod_cast hr2pos t ht)))
        exact_mod_cast hfiber t ht
    _ = g t := by
        have hpos : (r2 t : ℝ) ≠ 0 := by
          have hne : r2 t ≠ 0 := ne_of_gt (hr2pos t ht)
          exact_mod_cast hne
        field_simp
    _ ≤ C := hg t ht

/-! ### 2D character orthogonality (first piece of the torus Parseval lemma) -/

/-- The standard additive character of the torus `ZMod M x ZMod M`. -/
noncomputable def chi (M : ℕ) [NeZero M] (ξ x : ZMod M × ZMod M) : ℂ :=
  ZMod.stdAddChar (ξ.1 * x.1 + ξ.2 * x.2)

/-- The 1D orthogonality of the standard character. -/
lemma sum_stdAddChar_mul (M : ℕ) [NeZero M] (b : ZMod M) :
    (∑ x : ZMod M, ZMod.stdAddChar (x * b)) =
      if b = 0 then (M : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := M)) b
    (ZMod.isPrimitive_stdAddChar M)
  simpa using h

/-- The 2D character orthogonality. -/
lemma sum_chi_eq_ite (M : ℕ) [NeZero M] (x : ZMod M × ZMod M) :
    (∑ ξ : ZMod M × ZMod M, chi M ξ x) =
      if x = 0 then ((M * M : ℕ) : ℂ) else 0 := by
  rcases x with ⟨x1, x2⟩
  rw [Fintype.sum_prod_type]
  have h : ∀ a b : ZMod M,
      chi M (a, b) (x1, x2) =
        ZMod.stdAddChar (a * x1) * ZMod.stdAddChar (b * x2) := by
    intro a b
    simp only [chi]
    rw [show a * x1 + b * x2 = (a * x1) + (b * x2) by ring]
    rw [AddChar.map_add_eq_mul]
  simp_rw [h]
  rw [← Finset.sum_mul_sum]
  rw [sum_stdAddChar_mul M x1, sum_stdAddChar_mul M x2]
  by_cases h1 : x1 = 0 <;> by_cases h2 : x2 = 0 <;>
    simp [h1, h2, Prod.ext_iff, Nat.cast_mul]


/-- The Fourier transform of a complex function on the torus. -/
noncomputable def Fhat (M : ℕ) [NeZero M]
    (f : ZMod M × ZMod M → ℂ) (ξ : ZMod M × ZMod M) : ℂ :=
  ∑ x, f x * chi M ξ x

lemma chi_add (M : ℕ) [NeZero M] (ξ x y : ZMod M × ZMod M) :
    chi M ξ (x + y) = chi M ξ x * chi M ξ y := by
  simp only [chi, Prod.fst_add, Prod.snd_add]
  rw [show ξ.1 * (x.1 + y.1) + ξ.2 * (x.2 + y.2)
      = (ξ.1 * x.1 + ξ.2 * x.2) + (ξ.1 * y.1 + ξ.2 * y.2) by ring]
  rw [AddChar.map_add_eq_mul]

lemma chi_neg (M : ℕ) [NeZero M] (ξ x : ZMod M × ZMod M) :
    chi M ξ (-x) = (chi M ξ x)⁻¹ := by
  simp only [chi, Prod.fst_neg, Prod.snd_neg]
  rw [show ξ.1 * (-x.1) + ξ.2 * (-x.2) = -(ξ.1 * x.1 + ξ.2 * x.2) by ring]
  rw [AddChar.map_neg_eq_inv]

lemma star_chi (M : ℕ) [NeZero M] (ξ x : ZMod M × ZMod M) :
    star (chi M ξ x) = chi M ξ (-x) := by
  rw [Complex.star_def]
  have h1 : ‖chi M ξ x‖ = 1 := by
    simp [chi, AddChar.norm_apply]
  rw [← Complex.inv_eq_conj h1, chi_neg]

/-- Plancherel / Parseval for the torus. -/
theorem parseval_general (M : ℕ) [NeZero M]
    (f g : ZMod M × ZMod M → ℂ) :
    (∑ ξ : ZMod M × ZMod M, Fhat M f ξ * star (Fhat M g ξ))
      = ((M * M : ℕ) : ℂ) * ∑ x : ZMod M × ZMod M, f x * star (g x) := by
  classical
  have h1 : ∀ ξ : ZMod M × ZMod M, Fhat M f ξ * star (Fhat M g ξ)
      = ∑ x : ZMod M × ZMod M, ∑ y : ZMod M × ZMod M,
          f x * star (g y) * chi M ξ (x - y) := by
    intro ξ
    rw [Fhat, Fhat, star_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    have hchi : chi M ξ x * chi M ξ (-y) = chi M ξ (x - y) := by
      rw [← chi_add]
      congr 1
      abel
    rw [star_mul, star_chi]
    rw [show f x * chi M ξ x * (chi M ξ (-y) * star (g y))
        = f x * star (g y) * (chi M ξ x * chi M ξ (-y)) by ring]
    rw [hchi]
  have hL : (∑ ξ : ZMod M × ZMod M, ∑ x : ZMod M × ZMod M,
        ∑ y : ZMod M × ZMod M, f x * star (g y) * chi M ξ (x - y))
      = ∑ x : ZMod M × ZMod M, ∑ y : ZMod M × ZMod M,
          f x * star (g y) * (if x - y = 0 then ((M * M : ℕ) : ℂ) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    rw [← Finset.mul_sum, sum_chi_eq_ite]
  simp_rw [h1]
  rw [hL]
  have h2 : ∀ x : ZMod M × ZMod M,
      (∑ y : ZMod M × ZMod M,
        f x * star (g y) * (if x - y = 0 then ((M * M : ℕ) : ℂ) else 0))
      = f x * star (g x) * ((M * M : ℕ) : ℂ) := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp
    · intro y hy hxy
      have h : x - y ≠ 0 := by
        intro h0
        exact hxy (sub_eq_zero.mp h0).symm
      simp [h]
    · intro hx
      simp at hx
  simp_rw [h2]
  rw [← Finset.sum_mul]
  ring



/-- The Fourier transform of a real weight. -/
noncomputable abbrev What (M : Nat) [NeZero M]
    (w : ZMod M × ZMod M → Real) (xi : ZMod M × ZMod M) : Complex :=
  ∑ x, (w x : Complex) * chi M xi x

/-- The Fourier transform of an indicator set. -/
noncomputable def FSet (M : Nat) [NeZero M] (A : Finset (ZMod M × ZMod M))
    (xi : ZMod M × ZMod M) : Complex :=
  ∑ a ∈ A, chi M xi a

/-- Convolution of a real weight with a finite set. -/
noncomputable def conv2d (M : Nat) [NeZero M]
    (w : ZMod M × ZMod M → Real) (B : Finset (ZMod M × ZMod M))
    (a : ZMod M × ZMod M) : Complex :=
  ∑ b ∈ B, (w (a - b) : Complex)

/-- Indicator function of a finite set, as a complex-valued function. -/
noncomputable def indSet (M : Nat) [NeZero M]
    (A : Finset (ZMod M × ZMod M)) (x : ZMod M × ZMod M) : Complex :=
  if x ∈ A then 1 else 0

lemma Fhat_indSet (M : Nat) [NeZero M] (A : Finset (ZMod M × ZMod M))
    (xi : ZMod M × ZMod M) :
    Fhat M (indSet M A) xi = FSet M A xi := by
  classical
  simp only [Fhat, indSet, FSet]
  have h : forall x : ZMod M × ZMod M,
      (if x ∈ A then (1 : Complex) else 0) * chi M xi x
        = if x ∈ A then chi M xi x else 0 := by
    intro x
    by_cases hx : x ∈ A <;> simp [hx]
  simp_rw [h]
  rw [← Finset.sum_filter]
  simp

lemma Fhat_conv2d (M : Nat) [NeZero M] (w : ZMod M × ZMod M → Real)
    (B : Finset (ZMod M × ZMod M)) (xi : ZMod M × ZMod M) :
    Fhat M (conv2d M w B) xi =
      Fhat M (fun x => (w x : Complex)) xi * FSet M B xi := by
  classical
  simp only [Fhat, conv2d, FSet]
  have hL : (∑ a : ZMod M × ZMod M,
        (∑ b ∈ B, (w (a - b) : Complex)) * chi M xi a)
      = ∑ a : ZMod M × ZMod M, ∑ b ∈ B,
          (w (a - b) : Complex) * chi M xi a := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_mul]
  rw [hL]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have h1 : (∑ a : ZMod M × ZMod M,
        (w (a - b) : Complex) * chi M xi a)
      = ∑ x : ZMod M × ZMod M,
          (w x : Complex) * chi M xi (x + b) := by
    refine (Fintype.sum_equiv (Equiv.addRight b)
      (fun x => (w x : Complex) * chi M xi (x + b))
      (fun a => (w (a - b) : Complex) * chi M xi a) ?_).symm
    intro x
    simp
  rw [h1]
  have h2 : ∀ x : ZMod M × ZMod M,
      (w x : Complex) * chi M xi (x + b)
        = ((w x : Complex) * chi M xi x) * chi M xi b := by
    intro x
    rw [chi_add]
    ring
  simp_rw [h2]
  rw [Finset.sum_mul]

theorem dft2d_convolution (M : Nat) [NeZero M]
    (A B : Finset (ZMod M × ZMod M)) (w : ZMod M × ZMod M → Real) :
    ((M * M : Nat) : Complex) * (∑ a ∈ A, ∑ b ∈ B, (w (a - b) : Complex))
      = ∑ xi : ZMod M × ZMod M,
          What M w xi * FSet M B xi * star (FSet M A xi) := by
  classical
  have hP := parseval_general M (conv2d M w B) (indSet M A)
  simp only [Fhat_conv2d, Fhat_indSet] at hP
  have hconv : (∑ x : ZMod M × ZMod M,
        conv2d M w B x * star (indSet M A x))
      = ∑ a ∈ A, ∑ b ∈ B, (w (a - b) : Complex) := by
    have hstar : ∀ x : ZMod M × ZMod M,
        star (indSet M A x) = indSet M A x := by
      intro x
      simp [indSet]
    simp_rw [hstar]
    simp only [conv2d, indSet]
    have h : ∀ x : ZMod M × ZMod M,
        (∑ b ∈ B, (w (x - b) : Complex)) * (if x ∈ A then (1 : Complex) else 0)
          = if x ∈ A then ∑ b ∈ B, (w (x - b) : Complex) else 0 := by
      intro x
      by_cases hx : x ∈ A <;> simp [hx]
    have hL : (∑ x : ZMod M × ZMod M,
          (∑ b ∈ B, (w (x - b) : Complex)) * (if x ∈ A then (1 : Complex) else 0))
        = ∑ x : ZMod M × ZMod M,
            if x ∈ A then ∑ b ∈ B, (w (x - b) : Complex) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [h x]
    rw [hL]
    rw [← Finset.sum_filter]
    simp
  rw [hconv] at hP
  exact hP.symm


theorem parseval_indicator (M : Nat) [NeZero M]
    (A : Finset (ZMod M × ZMod M)) :
    (∑ xi : ZMod M × ZMod M, ‖FSet M A xi‖ ^ 2)
      = ((M * M : Nat) : Real) * (A.card : Real) := by
  classical
  have h := parseval_general M (indSet M A) (indSet M A)
  simp only [Fhat_indSet] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  · have hnorm : forall xi : ZMod M × ZMod M,
        ((‖FSet M A xi‖ ^ 2 : Real) : Complex) = FSet M A xi * star (FSet M A xi) := by
      intro xi
      rw [Complex.ofReal_pow]
      exact (Complex.mul_conj' _).symm
    simp_rw [hnorm]
    rw [h]
    have hcard : (∑ x : ZMod M × ZMod M,
        indSet M A x * star (indSet M A x)) = (A.card : Complex) := by
      have h1 : forall x : ZMod M × ZMod M,
          indSet M A x * star (indSet M A x) = indSet M A x := by
        intro x
        by_cases hx : x ∈ A <;> simp [indSet, hx]
      simp_rw [h1]
      simp only [indSet]
      rw [← Finset.sum_filter]
      rw [show (Finset.univ.filter (fun x => x ∈ A)) = A by ext x; simp]
      simp
    rw [hcard]
    push_cast
    ring


lemma parseval_erase (M : Nat) [NeZero M]
    (A : Finset (ZMod M × ZMod M)) :
    (∑ xi ∈ (Finset.univ : Finset (ZMod M × ZMod M)).erase 0,
        ‖FSet M A xi‖ ^ 2)
      = ((M * M : Nat) : Real) * (A.card : Real) - (A.card : Real) ^ 2 := by
  classical
  have h := parseval_indicator M A
  have h0 : FSet M A (0 : ZMod M × ZMod M) = (A.card : Complex) := by
    simp [FSet, chi]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0)] at h
  rw [h0] at h
  have hnorm : ‖(A.card : Complex)‖ ^ 2 = (A.card : Real) ^ 2 := by
    simp
  rw [hnorm] at h
  linarith

lemma amgm_sqrt (N a b : Real) (hN : 0 ≤ N) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (N * a - a ^ 2) * (N * b - b ^ 2)
      ≤ (N * Real.sqrt (a * b) - a * b) ^ 2 := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hfac1 : (N * a - a ^ 2) * (N * b - b ^ 2) = a * b * ((N - a) * (N - b)) := by ring
  have hfac2 : (N * Real.sqrt (a * b) - a * b) ^ 2
      = a * b * ((N - Real.sqrt (a * b)) ^ 2) := by
    have hs : (Real.sqrt (a * b)) ^ 2 = a * b := Real.sq_sqrt hab
    ring_nf
    rw [hs]
    ring
  rw [hfac1, hfac2]
  have hcore : (N - a) * (N - b) ≤ (N - Real.sqrt (a * b)) ^ 2 := by
    have h1 : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b
    rw [h1]
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b),
      Real.sq_sqrt ha, Real.sq_sqrt hb, hN]
  exact mul_le_mul_of_nonneg_left hcore hab



lemma FSet_zero (M : Nat) [NeZero M] (A : Finset (ZMod M × ZMod M)) :
    FSet M A 0 = (A.card : Complex) := by
  simp [FSet, chi]

lemma What_zero (M : Nat) [NeZero M] (w : ZMod M × ZMod M → Real) :
    What M w 0 = ((∑ x, w x : Real) : Complex) := by
  simp [What, chi]

theorem torus_parseval_bilinear_lower_bound
    (M : Nat) [NeZero M] (A B : Finset (ZMod M × ZMod M))
    (w : ZMod M × ZMod M → Real) (delta eta : Real)
    (hdelta0 : 0 ≤ delta) (heta0 : 0 ≤ eta)
    (hdelta : (∑ x, w x) = delta * ((M * M : Nat) : Real))
    (heta : ∀ xi ≠ 0, ‖What M w xi‖ ≤ eta * delta * ((M * M : Nat) : Real)) :
    (∑ a ∈ A, ∑ b ∈ B, w (a - b))
      ≥ delta * (A.card : Real) * (B.card : Real)
        - eta * delta * (((M * M : Nat) : Real) * Real.sqrt ((A.card : Real) * (B.card : Real))
          - (A.card : Real) * (B.card : Real)) := by
  classical
  set N : Real := ((M * M : Nat) : Real) with hNdef
  set a : Real := (A.card : Real) with hadef
  set b : Real := (B.card : Real) with hbdef
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hNpos : 0 < N := by
    rw [hNdef]
    exact_mod_cast (Nat.mul_pos hM hM)
  have ha0 : 0 ≤ a := by rw [hadef]; positivity
  have hb0 : 0 ≤ b := by rw [hbdef]; positivity
  have hconv := dft2d_convolution M A B w
  have hre0 := congrArg Complex.re hconv
  have hleft : (((M * M : Nat) : Complex) * ∑ a ∈ A, ∑ b ∈ B, (w (a - b) : Complex)).re =
      ((M * M : Nat) : Real) * ∑ a ∈ A, ∑ b ∈ B, w (a - b) := by
    have h1 : (∑ a ∈ A, ∑ b ∈ B, (w (a - b) : Complex))
        = ((∑ a ∈ A, ∑ b ∈ B, w (a - b) : Real) : Complex) := by
      push_cast
      rfl
    rw [h1, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hleft] at hre0
  rw [← hNdef] at hre0
  have hre := hre0
  have hsplit : (∑ xi : ZMod M × ZMod M,
        What M w xi * FSet M B xi * star (FSet M A xi))
      = What M w 0 * FSet M B 0 * star (FSet M A 0)
        + ∑ xi ∈ (Finset.univ : Finset (ZMod M × ZMod M)).erase 0,
            What M w xi * FSet M B xi * star (FSet M A xi) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0)]
    ring
  have hzero : What M w 0 * FSet M B 0 * star (FSet M A 0)
      = ((delta * N * b * a : Real) : Complex) := by
    rw [What_zero, FSet_zero, FSet_zero]
    rw [hdelta]
    simp only [star_natCast]
    norm_cast
  have hrest : -(∑ xi ∈ (Finset.univ : Finset (ZMod M × ZMod M)).erase 0,
        What M w xi * FSet M B xi * star (FSet M A xi)).re
      ≤ eta * delta * N * Real.sqrt ((N * a - a ^ 2) * (N * b - b ^ 2)) := by
    have h1 : -(∑ xi ∈ (Finset.univ : Finset (ZMod M × ZMod M)).erase 0,
          What M w xi * FSet M B xi * star (FSet M A xi)).re
        ≤ ‖∑ xi ∈ (Finset.univ : Finset (ZMod M × ZMod M)).erase 0,
            What M w xi * FSet M B xi * star (FSet M A xi)‖ := by
      have hh := Complex.re_le_norm (-(∑ xi ∈ (Finset.univ : Finset (ZMod M × ZMod M)).erase 0,
            What M w xi * FSet M B xi * star (FSet M A xi)))
      rwa [Complex.neg_re, norm_neg] at hh
    have h2 : ‖∑ xi ∈ (Finset.univ : Finset (ZMod M × ZMod M)).erase 0,
          What M w xi * FSet M B xi * star (FSet M A xi)‖
        ≤ ∑ xi ∈ (Finset.univ : Finset (ZMod M × ZMod M)).erase 0,
            ‖What M w xi * FSet M B xi * star (FSet M A xi)‖ :=
      norm_sum_le _ _
    have h3 : (∑ xi ∈ (Finset.univ : Finset (ZMod M × ZMod M)).erase 0,
          ‖What M w xi * FSet M B xi * star (FSet M A xi)‖)
        ≤ eta * delta * N * ∑ xi ∈ (Finset.univ : Finset (ZMod M × ZMod M)).erase 0,
            ‖FSet M B xi‖ * ‖FSet M A xi‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro xi hxi
      have hne : xi ≠ 0 := (Finset.mem_erase.mp hxi).1
      have hle := heta xi hne
      rw [norm_mul, norm_mul, norm_star]
      have hnormB : 0 ≤ ‖FSet M B xi‖ := norm_nonneg _
      have hnormA : 0 ≤ ‖FSet M A xi‖ := norm_nonneg _
      have h1' : ‖What M w xi‖ * ‖FSet M B xi‖ * ‖FSet M A xi‖
          ≤ (eta * delta * N) * (‖FSet M B xi‖ * ‖FSet M A xi‖) := by
        calc ‖What M w xi‖ * ‖FSet M B xi‖ * ‖FSet M A xi‖
            = (‖What M w xi‖ * ‖FSet M B xi‖) * ‖FSet M A xi‖ := rfl
          _ ≤ ((eta * delta * N) * ‖FSet M B xi‖) * ‖FSet M A xi‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hnormB) hnormA
          _ = (eta * delta * N) * (‖FSet M B xi‖ * ‖FSet M A xi‖) := by ring
      exact h1'
    have h4 : (∑ xi ∈ (Finset.univ : Finset (ZMod M × ZMod M)).erase 0,
          ‖FSet M B xi‖ * ‖FSet M A xi‖)
        ≤ Real.sqrt ((N * a - a ^ 2) * (N * b - b ^ 2)) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq
        (s := (Finset.univ : Finset (ZMod M × ZMod M)).erase 0)
        (f := fun xi => ‖FSet M B xi‖) (g := fun xi => ‖FSet M A xi‖)
      have hB := parseval_erase M B
      have hA := parseval_erase M A
      rw [← hNdef, ← hbdef] at hB
      rw [← hNdef, ← hadef] at hA
      have hsq : (∑ xi ∈ (Finset.univ : Finset (ZMod M × ZMod M)).erase 0,
            ‖FSet M B xi‖ * ‖FSet M A xi‖) ^ 2
          ≤ (N * b - b ^ 2) * (N * a - a ^ 2) := by
        rw [← hB, ← hA]
        exact hcs
      have hnon : 0 ≤ (∑ xi ∈ (Finset.univ : Finset (ZMod M × ZMod M)).erase 0,
            ‖FSet M B xi‖ * ‖FSet M A xi‖) := by positivity
      calc (∑ xi ∈ (Finset.univ : Finset (ZMod M × ZMod M)).erase 0,
            ‖FSet M B xi‖ * ‖FSet M A xi‖)
          ≤ Real.sqrt ((N * b - b ^ 2) * (N * a - a ^ 2)) := by
            exact Real.le_sqrt_of_sq_le hsq
        _ = Real.sqrt ((N * a - a ^ 2) * (N * b - b ^ 2)) := by
            rw [mul_comm]
    calc -(∑ xi ∈ (Finset.univ : Finset (ZMod M × ZMod M)).erase 0,
          What M w xi * FSet M B xi * star (FSet M A xi)).re
        ≤ ‖∑ xi ∈ (Finset.univ : Finset (ZMod M × ZMod M)).erase 0,
            What M w xi * FSet M B xi * star (FSet M A xi)‖ := h1
      _ ≤ ∑ xi ∈ (Finset.univ : Finset (ZMod M × ZMod M)).erase 0,
            ‖What M w xi * FSet M B xi * star (FSet M A xi)‖ := h2
      _ ≤ eta * delta * N * ∑ xi ∈ (Finset.univ : Finset (ZMod M × ZMod M)).erase 0,
            ‖FSet M B xi‖ * ‖FSet M A xi‖ := h3
      _ ≤ eta * delta * N * Real.sqrt ((N * a - a ^ 2) * (N * b - b ^ 2)) := by
          apply mul_le_mul_of_nonneg_left h4
          positivity
  have hmain : N * (∑ x ∈ A, ∑ y ∈ B, w (x - y))
      = delta * N * b * a
        + (∑ xi ∈ (Finset.univ : Finset (ZMod M × ZMod M)).erase 0,
            What M w xi * FSet M B xi * star (FSet M A xi)).re := by
    rw [hre, hsplit]
    rw [hzero]
    simp only [Complex.add_re, Complex.ofReal_re]
  have hbound : N * (∑ x ∈ A, ∑ y ∈ B, w (x - y))
      ≥ delta * N * b * a
        - eta * delta * N * Real.sqrt ((N * a - a ^ 2) * (N * b - b ^ 2)) := by
    rw [hmain]
    linarith [hrest]
  have hamgm := amgm_sqrt N a b (le_of_lt hNpos) ha0 hb0
  have haN : a ≤ N := by
    rw [hadef, hNdef]
    exact_mod_cast (show A.card ≤ M * M from by simpa using Finset.card_le_univ A)
  have hbN : b ≤ N := by
    rw [hbdef, hNdef]
    exact_mod_cast (show B.card ≤ M * M from by simpa using Finset.card_le_univ B)
  have hab_le : a * b ≤ N ^ 2 := by nlinarith [haN, hbN, ha0, hb0]
  have hsqrt_ab_le : Real.sqrt (a * b) ≤ N := by
    rw [Real.sqrt_le_iff]
    exact ⟨le_of_lt hNpos, hab_le⟩
  have h_rhs_nonneg : 0 ≤ N * Real.sqrt (a * b) - a * b := by
    have hsq : Real.sqrt (a * b) * Real.sqrt (a * b) = a * b :=
      Real.mul_self_sqrt (mul_nonneg ha0 hb0)
    have hs0 : 0 ≤ Real.sqrt (a * b) := Real.sqrt_nonneg _
    nlinarith [hsqrt_ab_le, hNpos, hsq, hs0]
  have hsqrt : Real.sqrt ((N * a - a ^ 2) * (N * b - b ^ 2))
      ≤ N * Real.sqrt (a * b) - a * b := by
    rw [Real.sqrt_le_iff]
    exact ⟨h_rhs_nonneg, amgm_sqrt N a b (le_of_lt hNpos) ha0 hb0⟩
  have hs1 : eta * delta * Real.sqrt ((N * a - a ^ 2) * (N * b - b ^ 2))
      ≤ eta * delta * (N * Real.sqrt (a * b) - a * b) :=
    mul_le_mul_of_nonneg_left hsqrt (mul_nonneg heta0 hdelta0)
  have hs2 : N * (eta * delta * Real.sqrt ((N * a - a ^ 2) * (N * b - b ^ 2)))
      ≤ N * (eta * delta * (N * Real.sqrt (a * b) - a * b)) :=
    mul_le_mul_of_nonneg_left hs1 (le_of_lt hNpos)
  nlinarith [hbound, hs2, hNpos]


def castZ (M : Nat) (z : Int × Int) : ZMod M × ZMod M :=
  ((z.1 : ZMod M), (z.2 : ZMod M))

lemma castZ_sub (M : Nat) (a b : Int × Int) :
    castZ M (a - b) = castZ M a - castZ M b := by
  ext <;> simp [castZ]

lemma castZ_injOn_box (M : Nat) (hM : 0 < M) (h4 : 4 ∣ M)
    {a b : Int × Int}
    (ha : -(M/4 : Int) ≤ a.1 ∧ a.1 < M/4 ∧ -(M/4 : Int) ≤ a.2 ∧ a.2 < M/4)
    (hb : -(M/4 : Int) ≤ b.1 ∧ b.1 < M/4 ∧ -(M/4 : Int) ≤ b.2 ∧ b.2 < M/4)
    (h : castZ M a = castZ M b) : a = b := by
  have hM4 : 4 * ((M : Int) / 4) = (M : Int) := by
    have hd : (4 : Int) ∣ (M : Int) := by exact_mod_cast h4
    have hh := Int.ediv_mul_cancel hd
    linarith
  have h1 : (a.1 : ZMod M) = (b.1 : ZMod M) := congrArg Prod.fst h
  have h2 : (a.2 : ZMod M) = (b.2 : ZMod M) := congrArg Prod.snd h
  have hd1 : (M : Int) ∣ (b.1 - a.1) := (ZMod.intCast_eq_intCast_iff_dvd_sub a.1 b.1 M).mp h1
  have hd2 : (M : Int) ∣ (b.2 - a.2) := (ZMod.intCast_eq_intCast_iff_dvd_sub a.2 b.2 M).mp h2
  have hlt1 : |b.1 - a.1| < (M : Int) := by
    rw [abs_lt]
    constructor <;> nlinarith [ha.1, ha.2.1, hb.1, hb.2.1, hM4, hM]
  have hlt2 : |b.2 - a.2| < (M : Int) := by
    rw [abs_lt]
    constructor <;> nlinarith [ha.2.2.1, ha.2.2.2, hb.2.2.1, hb.2.2.2, hM4, hM]
  have e1 : a.1 = b.1 := by
    have hz := Int.eq_zero_of_abs_lt_dvd hd1 hlt1
    linarith
  have e2 : a.2 = b.2 := by
    have hz := Int.eq_zero_of_abs_lt_dvd hd2 hlt2
    linarith
  exact Prod.ext e1 e2

theorem positive_density_distinct_distances_master_bridge
    (M : Nat) [NeZero M] (hM : 0 < M) (h4 : 4 ∣ M)
    (A B : Finset (Int × Int)) (w : ZMod M × ZMod M → Real) (C delta eta : Real)
    (hC : 0 ≤ C) (hdelta0 : 0 ≤ delta) (heta0 : 0 ≤ eta)
    (hw : ∀ x, 0 ≤ w x) (hw0 : w 0 = 0)
    (hboxA : ∀ z ∈ A, -(M/4 : Int) ≤ z.1 ∧ z.1 < M/4 ∧ -(M/4 : Int) ≤ z.2 ∧ z.2 < M/4)
    (hboxB : ∀ z ∈ B, -(M/4 : Int) ≤ z.1 ∧ z.1 < M/4 ∧ -(M/4 : Int) ≤ z.2 ∧ z.2 < M/4)
    (hcircle : ∀ t : Nat, 0 < t →
      (∑ z ∈ (diffSet A B).filter (fun z => normZ z = (t : Int)), w (castZ M z)) ≤ C)
    (hdelta : (∑ x, w x) = delta * ((M * M : Nat) : Real))
    (heta : ∀ xi ≠ 0, ‖What M w xi‖ ≤ eta * delta * ((M * M : Nat) : Real)) :
    C * (min A.card B.card : Real) * (((Dnon A B).image normNat).card)
      ≥ delta * (A.card : Real) * (B.card : Real)
        - eta * delta * (((M * M : Nat) : Real) * Real.sqrt ((A.card : Real) * (B.card : Real))
          - (A.card : Real) * (B.card : Real)) := by
  classical
  have hinjA : Set.InjOn (castZ M) (↑A : Set (Int × Int)) := by
    intro x hx y hy hxy
    exact castZ_injOn_box M hM h4 (hboxA x hx) (hboxA y hy) hxy
  have hinjB : Set.InjOn (castZ M) (↑B : Set (Int × Int)) := by
    intro x hx y hy hxy
    exact castZ_injOn_box M hM h4 (hboxB x hx) (hboxB y hy) hxy
  have hcardA : (A.image (castZ M)).card = A.card := Finset.card_image_of_injOn hinjA
  have hcardB : (B.image (castZ M)).card = B.card := Finset.card_image_of_injOn hinjB
  have hlow := torus_parseval_bilinear_lower_bound M (A.image (castZ M)) (B.image (castZ M))
    w delta eta hdelta0 heta0 hdelta heta
  rw [hcardA, hcardB] at hlow
  have hsumA : (∑ a ∈ A.image (castZ M), ∑ b ∈ B.image (castZ M), w (a - b))
      = ∑ a ∈ A, ∑ b ∈ B, w (castZ M (a - b)) := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro b hb
        rw [castZ_sub]
      · intro x hx y hy hxy
        exact castZ_injOn_box M hM h4 (hboxB x hx) (hboxB y hy) hxy
    · intro x hx y hy hxy
      exact castZ_injOn_box M hM h4 (hboxA x hx) (hboxA y hy) hxy
  rw [hsumA] at hlow
  have hlen := circle_weight_sum_le_distinct_distances A B
    (fun z => w (castZ M z)) C hC (fun z => hw (castZ M z))
    (by
      have hcz : castZ M (0 : Int × Int) = (0 : ZMod M × ZMod M) := by
        ext <;> simp [castZ]
      rw [hcz, hw0]) hcircle
  exact le_trans hlow hlen


theorem positive_density_master_bridge_balanced
    (M : Nat) [NeZero M] (hM : 0 < M) (h4 : 4 ∣ M)
    (A B : Finset (Int × Int)) (w : ZMod M × ZMod M → Real) (C delta eta : Real)
    (hC : 0 ≤ C) (hdelta0 : 0 ≤ delta) (heta0 : 0 ≤ eta)
    (hw : ∀ x, 0 ≤ w x) (hw0 : w 0 = 0)
    (hboxA : ∀ z ∈ A, -(M/4 : Int) ≤ z.1 ∧ z.1 < M/4 ∧ -(M/4 : Int) ≤ z.2 ∧ z.2 < M/4)
    (hboxB : ∀ z ∈ B, -(M/4 : Int) ≤ z.1 ∧ z.1 < M/4 ∧ -(M/4 : Int) ≤ z.2 ∧ z.2 < M/4)
    (hcircle : ∀ t : Nat, 0 < t →
      (∑ z ∈ (diffSet A B).filter (fun z => normZ z = (t : Int)), w (castZ M z)) ≤ C)
    (hdelta : (∑ x, w x) = delta * ((M * M : Nat) : Real))
    (heta : ∀ xi ≠ 0, ‖What M w xi‖ ≤ eta * delta * ((M * M : Nat) : Real))
    (hn : A.card = B.card) (hnpos : 0 < A.card) :
    C * (((Dnon A B).image normNat).card)
      ≥ delta * (A.card : Real) * (1 + eta - eta * (((M * M : Nat) : Real) / (A.card : Real))) := by
  have h := positive_density_distinct_distances_master_bridge M hM h4 A B w C delta eta
    hC hdelta0 heta0 hw hw0 hboxA hboxB hcircle hdelta heta
  rw [← hn] at h
  rw [min_self] at h
  have ha0 : 0 ≤ (A.card : Real) := by positivity
  have hapos : 0 < (A.card : Real) := by exact_mod_cast hnpos
  have hsqrt : Real.sqrt ((A.card : Real) * (A.card : Real)) = (A.card : Real) := by
    rw [show (A.card : Real) * (A.card : Real) = (A.card : Real) ^ 2 by ring]
    exact Real.sqrt_sq ha0
  rw [hsqrt] at h
  have hident : delta * (A.card : Real) * (A.card : Real)
      - eta * delta * (((M * M : Nat) : Real) * (A.card : Real) - (A.card : Real) * (A.card : Real))
      = (A.card : Real) * (delta * (A.card : Real) * (1 + eta - eta * (((M * M : Nat) : Real) / (A.card : Real)))) := by
    have hane : (A.card : Real) ≠ 0 := ne_of_gt hapos
    field_simp
    ring
  rw [hident] at h
  have hle : (A.card : Real) * (delta * (A.card : Real) * (1 + eta - eta * (((M * M : Nat) : Real) / (A.card : Real))))
      ≤ (A.card : Real) * (C * (((Dnon A B).image normNat).card)) := by
    linarith [h]
  exact (mul_le_mul_iff_of_pos_left hapos).mp hle

end OMA.Erdos661
