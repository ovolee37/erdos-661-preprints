import Mathlib

open Finset
open scoped BigOperators

/-!
Rational circumcenter lemma

For three non-collinear lattice points `p1 p2 p3 : ℤ × ℤ` that are
equidistant from `b : ℝ × ℝ`, the Cramer coordinates `circX`, `circY`
are rational and `b = (circX, circY)`.  Consequently, if `b` is not
rational, every circle centered at `b` contains at most two points of a
finite lattice set `A`, hence `|A| ≤ 2 |D(A,{b})|`.

The determinant `det (p2 - p1) (p3 - p1)` is assumed nonzero, i.e. the
three points are not collinear.
-/

namespace Core1

/-- The determinant of two integer vectors. -/
def det (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

/-- The integer squared norm. -/
def normSq (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + p.2 ^ 2

/-- The Cramer x-coordinate of the circumcenter. -/
def circX (p1 p2 p3 : ℤ × ℤ) : ℚ :=
  (((normSq p2 - normSq p1) * (p3.2 - p1.2) -
    (normSq p3 - normSq p1) * (p2.2 - p1.2) : ℤ) : ℚ) /
  (2 * (det (p2 - p1) (p3 - p1) : ℚ))

/-- The Cramer y-coordinate of the circumcenter. -/
def circY (p1 p2 p3 : ℤ × ℤ) : ℚ :=
  (((p2.1 - p1.1) * (normSq p3 - normSq p1) -
    (p3.1 - p1.1) * (normSq p2 - normSq p1) : ℤ) : ℚ) /
  (2 * (det (p2 - p1) (p3 - p1) : ℚ))

/-- The squared Euclidean distance from a lattice point to `b`. -/
def distSq (p : ℤ × ℤ) (b : ℝ × ℝ) : ℝ :=
  ((p.1 : ℝ) - b.1) ^ 2 + ((p.2 : ℝ) - b.2) ^ 2

/-- Finite corollary in `ℝ`-form: if every circle fiber has at most two
points, then `|A| ≤ 2 |D(A,{b})|`. -/
theorem two_mul_distinct_distances_ge_card
    (A : Finset (ℤ × ℤ)) (b : ℝ × ℝ)
    (hfiber : ∀ d ∈ A.image (fun p => distSq p b),
      (A.filter (fun p => distSq p b = d)).card ≤ 2) :
    (A.card : ℝ) ≤ 2 * ((A.image (fun p => distSq p b)).card : ℝ) := by
  classical
  have hmap : Set.MapsTo (fun p : ℤ × ℤ => distSq p b) (↑A)
      (↑(A.image (fun p => distSq p b))) := by
    intro p hp
    exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hcard := Finset.card_eq_sum_card_fiberwise hmap
  have hcardR : (A.card : ℝ) =
      ∑ d ∈ A.image (fun p => distSq p b),
        ((A.filter (fun p => distSq p b = d)).card : ℝ) := by
    rw [hcard]
    push_cast
    rfl
  calc (A.card : ℝ)
      = ∑ d ∈ A.image (fun p => distSq p b),
          ((A.filter (fun p => distSq p b = d)).card : ℝ) := hcardR
    _ ≤ ∑ d ∈ A.image (fun p => distSq p b), (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        exact_mod_cast hfiber d hd
    _ = 2 * ((A.image (fun p => distSq p b)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Cramer, x-coordinate: three non-collinear lattice points equidistant
from `b` force `b.1 = circX`. -/
theorem cramer_x (p1 p2 p3 : ℤ × ℤ) (b : ℝ × ℝ)
    (hdet : det (p2 - p1) (p3 - p1) ≠ 0)
    (h12 : distSq p1 b = distSq p2 b) (h13 : distSq p1 b = distSq p3 b) :
    b.1 = ((circX p1 p2 p3 : ℚ) : ℝ) := by
  obtain ⟨x1, y1⟩ := p1
  obtain ⟨x2, y2⟩ := p2
  obtain ⟨x3, y3⟩ := p3
  obtain ⟨u, v⟩ := b
  simp only [circX, det, normSq, distSq, Prod.mk_sub_mk] at hdet h12 h13 ⊢
  have h0 : (((x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast hdet
  push_cast at h0 ⊢
  rw [eq_div_iff ?_]
  · linear_combination ((y3 : ℝ) - y1) * h12 - ((y2 : ℝ) - y1) * h13
  · intro h
    apply h0
    linear_combination h / 2

/-- Cramer, y-coordinate: `b.2 = circY`. -/
theorem cramer_y (p1 p2 p3 : ℤ × ℤ) (b : ℝ × ℝ)
    (hdet : det (p2 - p1) (p3 - p1) ≠ 0)
    (h12 : distSq p1 b = distSq p2 b) (h13 : distSq p1 b = distSq p3 b) :
    b.2 = ((circY p1 p2 p3 : ℚ) : ℝ) := by
  obtain ⟨x1, y1⟩ := p1
  obtain ⟨x2, y2⟩ := p2
  obtain ⟨x3, y3⟩ := p3
  obtain ⟨u, v⟩ := b
  simp only [circY, det, normSq, distSq, Prod.mk_sub_mk] at hdet h12 h13 ⊢
  have h0 : (((x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast hdet
  push_cast at h0 ⊢
  rw [eq_div_iff ?_]
  · linear_combination ((x2 : ℝ) - x1) * h13 - ((x3 : ℝ) - x1) * h12
  · intro h
    apply h0
    linear_combination h / 2

/-- Rational circumcenter: `b ∈ ℚ^2`. -/
theorem rational_circumcenter (p1 p2 p3 : ℤ × ℤ) (b : ℝ × ℝ)
    (hdet : det (p2 - p1) (p3 - p1) ≠ 0)
    (h12 : distSq p1 b = distSq p2 b) (h13 : distSq p1 b = distSq p3 b) :
    ∃ qx qy : ℚ, b = ((qx : ℝ), (qy : ℝ)) :=
  ⟨circX p1 p2 p3, circY p1 p2 p3,
    Prod.ext (cramer_x p1 p2 p3 b hdet h12 h13) (cramer_y p1 p2 p3 b hdet h12 h13)⟩

/-- Three pairwise distinct collinear lattice points are never
equidistant from a point `b`. -/
theorem not_collinear_of_equidistant (p1 p2 p3 : ℤ × ℤ) (b : ℝ × ℝ)
    (h12ne : p1 ≠ p2) (h13ne : p1 ≠ p3) (h23ne : p2 ≠ p3)
    (hdet : det (p2 - p1) (p3 - p1) = 0)
    (h12 : distSq p1 b = distSq p2 b) (h13 : distSq p1 b = distSq p3 b) :
    False := by
  obtain ⟨x1, y1⟩ := p1
  obtain ⟨x2, y2⟩ := p2
  obtain ⟨x3, y3⟩ := p3
  obtain ⟨u, v⟩ := b
  simp only [det, distSq, Prod.mk_sub_mk] at hdet h12 h13
  have hD : ((x2 : ℝ) - x1) * ((y3 : ℝ) - y1) - ((y2 : ℝ) - y1) * ((x3 : ℝ) - x1) = 0 := by
    exact_mod_cast hdet
  have key1 : (((x2 : ℝ) - x1) ^ 2 + ((y2 : ℝ) - y1) ^ 2) *
      ((((x3 : ℝ) - x1) ^ 2 + ((y3 : ℝ) - y1) ^ 2) -
        (((x2 : ℝ) - x1) * ((x3 : ℝ) - x1) + ((y2 : ℝ) - y1) * ((y3 : ℝ) - y1))) = 0 := by
    linear_combination (-(((x2 : ℝ) - x1) ^ 2 + ((y2 : ℝ) - y1) ^ 2)) * h13 +
      (((x2 : ℝ) - x1) * ((x3 : ℝ) - x1) + ((y2 : ℝ) - y1) * ((y3 : ℝ) - y1)) * h12 +
      2 * (((x2 : ℝ) - x1) * (v - y1) - ((y2 : ℝ) - y1) * (u - x1)) * hD
  have key2 : (((x3 : ℝ) - x1) ^ 2 + ((y3 : ℝ) - y1) ^ 2) *
      ((((x2 : ℝ) - x1) ^ 2 + ((y2 : ℝ) - y1) ^ 2) -
        (((x2 : ℝ) - x1) * ((x3 : ℝ) - x1) + ((y2 : ℝ) - y1) * ((y3 : ℝ) - y1))) = 0 := by
    linear_combination (-(((x3 : ℝ) - x1) ^ 2 + ((y3 : ℝ) - y1) ^ 2)) * h12 +
      (((x2 : ℝ) - x1) * ((x3 : ℝ) - x1) + ((y2 : ℝ) - y1) * ((y3 : ℝ) - y1)) * h13 +
      2 * (((y3 : ℝ) - y1) * (u - x1) - ((x3 : ℝ) - x1) * (v - y1)) * hD
  have hsq : ∀ s t : ℝ, s ^ 2 + t ^ 2 = 0 → s = 0 ∧ t = 0 := by
    intro s t h
    have hs : s ^ 2 = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
    have ht : t ^ 2 = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
    exact ⟨pow_eq_zero_iff two_ne_zero |>.mp hs, pow_eq_zero_iff two_ne_zero |>.mp ht⟩
  have hU : ((x2 : ℝ) - x1) ^ 2 + ((y2 : ℝ) - y1) ^ 2 ≠ 0 := by
    intro h0
    obtain ⟨ha, hc⟩ := hsq _ _ h0
    apply h12ne
    have ex : x1 = x2 := by exact_mod_cast (sub_eq_zero.mp ha).symm
    have ey : y1 = y2 := by exact_mod_cast (sub_eq_zero.mp hc).symm
    rw [ex, ey]
  have hW : ((x3 : ℝ) - x1) ^ 2 + ((y3 : ℝ) - y1) ^ 2 ≠ 0 := by
    intro h0
    obtain ⟨hd, he⟩ := hsq _ _ h0
    apply h13ne
    have ex : x1 = x3 := by exact_mod_cast (sub_eq_zero.mp hd).symm
    have ey : y1 = y3 := by exact_mod_cast (sub_eq_zero.mp he).symm
    rw [ex, ey]
  have hWP := (mul_eq_zero.mp key1).resolve_left hU
  have hUP := (mul_eq_zero.mp key2).resolve_left hW
  have hdiff : ((x2 : ℝ) - x3) ^ 2 + ((y2 : ℝ) - y3) ^ 2 = 0 := by
    linear_combination hWP + hUP
  obtain ⟨ha, hc⟩ := hsq _ _ hdiff
  apply h23ne
  have ex : x2 = x3 := by exact_mod_cast sub_eq_zero.mp ha
  have ey : y2 = y3 := by exact_mod_cast sub_eq_zero.mp hc
  rw [ex, ey]

/-- End-to-end corollary: if `b ∉ ℚ^2`, then `|A| ≤ 2 |D(A,{b})|`. -/
theorem two_mul_card_image_ge_card_of_irrational
    (A : Finset (ℤ × ℤ)) (b : ℝ × ℝ)
    (hb : ¬ ∃ qx qy : ℚ, b = ((qx : ℝ), (qy : ℝ))) :
    A.card ≤ 2 * (A.image (fun p => distSq p b)).card := by
  classical
  have hR := two_mul_distinct_distances_ge_card A b ?_
  · exact_mod_cast hR
  intro d _hd
  by_contra hgt
  obtain ⟨p1, hp1, p2, hp2, p3, hp3, h12, h13, h23⟩ :=
    Finset.two_lt_card.mp (not_le.mp hgt)
  rw [Finset.mem_filter] at hp1 hp2 hp3
  have e12 : distSq p1 b = distSq p2 b := hp1.2.trans hp2.2.symm
  have e13 : distSq p1 b = distSq p3 b := hp1.2.trans hp3.2.symm
  by_cases hdet : det (p2 - p1) (p3 - p1) = 0
  · exact not_collinear_of_equidistant p1 p2 p3 b h12 h13 h23 hdet e12 e13
  · exact hb (rational_circumcenter p1 p2 p3 b hdet e12 e13)

end Core1
