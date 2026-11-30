import Mathlib

open Finset
open scoped BigOperators

/-!
Four-quadrant symmetric pigeonhole bound

For `A ⊆ [0,L)^2 ∩ ℤ^2`, a shift vector `v`, and `k ≥ 1` with
`k |v_x|, k |v_y| ≤ L`, the union of the translates `A + j v`
(`0 ≤ j ≤ k`) lies in an axis-parallel rectangle with at most `4 L^2`
lattice points.  If `(k+1)|A| > 4 L^2`, two translates intersect, hence
`a1 - a2 = j v` for some `1 ≤ j ≤ k`.  The argument covers all four
sign quadrants of `v`.
-/

namespace Core2

/-- The translate of `A` by `j v`. -/
def shift (A : Finset (ℤ × ℤ)) (v : ℤ × ℤ) (j : ℕ) : Finset (ℤ × ℤ) :=
  A.image (fun a => a + (j : ℤ) • v)

/-- The union of the translates `A + j v` for `0 ≤ j ≤ k`. -/
def shifts (A : Finset (ℤ × ℤ)) (v : ℤ × ℤ) (k : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range (k + 1)).biUnion (fun j => shift A v j)

lemma shift_card (A : Finset (ℤ × ℤ)) (v : ℤ × ℤ) (j : ℕ) :
    (shift A v j).card = A.card := by
  rw [shift]
  exact Finset.card_image_of_injective _
    (fun a b h => by simpa using h)

/-- Pigeonhole principle: if the union of the translates has at most
`4 L^2` points and `(k+1)|A| > 4 L^2`, then a non-trivial shift occurs. -/
theorem symmetric_pigeonhole
    (L k : ℕ) (_hk : 1 ≤ k) (A : Finset (ℤ × ℤ)) (v : ℤ × ℤ)
    (hbox : (shifts A v k).card ≤ 4 * L ^ 2)
    (hcard : 4 * L ^ 2 < (k + 1) * A.card) :
    ∃ a1 ∈ A, ∃ a2 ∈ A, ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧
      a1 - a2 = (j : ℤ) • v := by
  classical
  have hsum : (shifts A v k).card ≤ ∑ j ∈ Finset.range (k + 1),
      (shift A v j).card := by
    exact Finset.card_biUnion_le
  have hsum' : (∑ j ∈ Finset.range (k + 1), (shift A v j).card) =
      (k + 1) * A.card := by
    rw [Finset.sum_congr rfl (fun j _ => shift_card A v j)]
    rw [Finset.sum_const, Finset.card_range]
    ring
  have hlt : (shifts A v k).card < (k + 1) * A.card := by
    omega
  by_contra hcon
  push Not at hcon
  have hdisj : (↑(Finset.range (k + 1)) : Set ℕ).PairwiseDisjoint
      (fun j => shift A v j) := by
    intro j1 hj1 j2 hj2 hne
    change Disjoint (shift A v j1) (shift A v j2)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [shift, Finset.mem_image] at hp1 hp2
    obtain ⟨a1, ha1, rfl⟩ := hp1
    obtain ⟨a2, ha2, hp2⟩ := hp2
    have heq : a1 + (j1 : ℤ) • v = a2 + (j2 : ℤ) • v := hp2.symm
    have hj1' : j1 < k + 1 := by simpa using hj1
    have hj2' : j2 < k + 1 := by simpa using hj2
    by_cases hltj : j1 < j2
    · have hj : 1 ≤ j2 - j1 ∧ j2 - j1 ≤ k := by omega
      have hdiff : a1 - a2 = ((j2 - j1 : ℕ) : ℤ) • v := by
        have hz : a1 + (j1 : ℤ) • v - (a2 + (j2 : ℤ) • v) = 0 := by
          rw [heq]; ring
        have hsub : a1 - a2 = ((j2 : ℤ) • v - (j1 : ℤ) • v) := by
          have hz' : a1 - a2 - ((j2 : ℤ) • v - (j1 : ℤ) • v) = 0 := by
            simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hz
          exact sub_eq_zero.mp hz'
        simpa [Nat.cast_sub hltj.le, sub_smul] using hsub
      exact hcon a1 ha1 a2 ha2 (j2 - j1) hj.1 hj.2 hdiff
    · have hltj' : j2 < j1 := by omega
      have hj : 1 ≤ j1 - j2 ∧ j1 - j2 ≤ k := by omega
      have hdiff : a2 - a1 = ((j1 - j2 : ℕ) : ℤ) • v := by
        have hz : a2 + (j2 : ℤ) • v - (a1 + (j1 : ℤ) • v) = 0 := by
          rw [← heq]; ring
        have hsub : a2 - a1 = ((j1 : ℤ) • v - (j2 : ℤ) • v) := by
          have hz' : a2 - a1 - ((j1 : ℤ) • v - (j2 : ℤ) • v) = 0 := by
            simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hz
          exact sub_eq_zero.mp hz'
        simpa [Nat.cast_sub hltj'.le, sub_smul] using hsub
      exact hcon a2 ha2 a1 ha1 (j1 - j2) hj.1 hj.2 hdiff
  have hcard_eq : (shifts A v k).card = (k + 1) * A.card := by
    rw [shifts, Finset.card_biUnion hdisj]
    exact hsum'
  omega

/-- One-dimensional segment bound: for `0 ≤ j ≤ k`, `j v` lies between
`min 0 (k v)` and `max 0 (k v)`. -/
lemma seg_bound (v j k : ℤ) (hj0 : 0 ≤ j) (hjk : j ≤ k) :
    min 0 (k * v) ≤ j * v ∧ j * v ≤ max 0 (k * v) := by
  rcases le_total 0 v with hv | hv
  · exact ⟨le_trans (min_le_left _ _) (by nlinarith),
      le_trans (mul_le_mul_of_nonneg_right hjk hv) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hjk hv),
      le_trans (by nlinarith) (le_max_left _ _)⟩

/-- Width bound: `L + max 0 x - min 0 x = L + |x| ≤ 2 L`. -/
lemma width_le (x L : ℤ) (h : |x| ≤ L) : L + max 0 x - min 0 x ≤ 2 * L := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, min_eq_left hx]
    have := le_abs_self x
    linarith
  · rw [max_eq_left hx, min_eq_right hx]
    have := neg_abs_le x
    linarith

/-- The four-quadrant rectangle
`[min(0,k v_x), L - 1 + max(0,k v_x)] × [min(0,k v_y), L - 1 + max(0,k v_y)]`. -/
noncomputable def box (L : ℕ) (v : ℤ × ℤ) (k : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (min 0 ((k : ℤ) * v.1)) ((L : ℤ) + max 0 ((k : ℤ) * v.1)) ×ˢ
    Finset.Ico (min 0 ((k : ℤ) * v.2)) ((L : ℤ) + max 0 ((k : ℤ) * v.2))

/-- The union of the translates lies in the rectangle. -/
lemma shifts_subset_box (L k : ℕ) (A : Finset (ℤ × ℤ)) (v : ℤ × ℤ)
    (hA : ∀ a ∈ A, 0 ≤ a.1 ∧ a.1 < L ∧ 0 ≤ a.2 ∧ a.2 < L) :
    shifts A v k ⊆ box L v k := by
  intro p hp
  simp only [shifts, shift, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_image] at hp
  obtain ⟨j, hj, a, ha, rfl⟩ := hp
  obtain ⟨h1, h2, h3, h4⟩ := hA a ha
  have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg j
  have hjk : (j : ℤ) ≤ k := by omega
  obtain ⟨s1, s2⟩ := seg_bound v.1 j k hj0 hjk
  obtain ⟨t1, t2⟩ := seg_bound v.2 j k hj0 hjk
  simp only [box, Finset.mem_product, Finset.mem_Ico, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Size of the rectangle: `(L + k|v_x|)(L + k|v_y|) ≤ 4 L^2`. -/
lemma box_card (L k : ℕ) (v : ℤ × ℤ)
    (hv1 : (k : ℤ) * |v.1| ≤ L) (hv2 : (k : ℤ) * |v.2| ≤ L) :
    (box L v k).card ≤ 4 * L ^ 2 := by
  have habs1 : |(k : ℤ) * v.1| ≤ L := by rw [abs_mul, Nat.abs_cast]; exact hv1
  have habs2 : |(k : ℤ) * v.2| ≤ L := by rw [abs_mul, Nat.abs_cast]; exact hv2
  have w1 := width_le _ _ habs1
  have w2 := width_le _ _ habs2
  rw [box, Finset.card_product, Int.card_Ico, Int.card_Ico]
  have e1 : ((L : ℤ) + max 0 ((k : ℤ) * v.1) - min 0 ((k : ℤ) * v.1)).toNat ≤ 2 * L := by
    rw [Int.toNat_le]
    push_cast
    exact w1
  have e2 : ((L : ℤ) + max 0 ((k : ℤ) * v.2) - min 0 ((k : ℤ) * v.2)).toNat ≤ 2 * L := by
    rw [Int.toNat_le]
    push_cast
    exact w2
  calc _ ≤ (2 * L) * (2 * L) := Nat.mul_le_mul e1 e2
    _ = 4 * L ^ 2 := by ring

/-- Symmetric pigeonhole without an external box hypothesis: from
`A ⊆ [0,L)^2`, `k|v_x|, k|v_y| ≤ L` and `(k+1)|A| > 4 L^2`, one gets
`a1 - a2 = j v` with `1 ≤ j ≤ k`. -/
theorem symmetric_pigeonhole_box
    (L k : ℕ) (hk : 1 ≤ k) (A : Finset (ℤ × ℤ)) (v : ℤ × ℤ)
    (hA : ∀ a ∈ A, 0 ≤ a.1 ∧ a.1 < L ∧ 0 ≤ a.2 ∧ a.2 < L)
    (hv1 : (k : ℤ) * |v.1| ≤ L) (hv2 : (k : ℤ) * |v.2| ≤ L)
    (hcard : 4 * L ^ 2 < (k + 1) * A.card) :
    ∃ a1 ∈ A, ∃ a2 ∈ A, ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧
      a1 - a2 = (j : ℤ) • v :=
  symmetric_pigeonhole L k hk A v
    ((Finset.card_le_card (shifts_subset_box L k A v hA)).trans
      (box_card L k v hv1 hv2)) hcard

end Core2
