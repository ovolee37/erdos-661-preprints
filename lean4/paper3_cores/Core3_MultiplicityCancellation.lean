import Mathlib

open Finset
open scoped BigOperators

/-!
Pointwise multiplicity and exact `r_2`-cancellation

Two finite combinatorial facts:

* the exact cancellation
  `∑_m ∑_{w ∈ F_m} 1/|F_m| = |image f|` over `ℚ`, where `F_m` is the
  fiber of `f` over `m`;
* the pointwise vector multiplicity
  `#{(a,b) ∈ A × B : a - b = w} ≤ (⌈L/M⌉)^2` for
  `A ⊆ [0,L)^2 ∩ ℤ^2` and `B ⊆ M ℤ^2`.
-/

namespace Core3

/-- Rounding-up division `ceil(L/M)` as `(L + M - 1) / M`. -/
def ceilDiv (L M : ℕ) : ℕ := (L + M - 1) / M

/-- Exact multiplicity cancellation: the fibers `F_m` of size `|F_m|`
cancel the denominator `|F_m|` identically. -/
theorem multiplicity_cancellation
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) :
    (∑ m ∈ S.image f, ∑ _w ∈ S.filter (fun w => f w = m),
        (1 : ℚ) / ((S.filter (fun w => f w = m)).card : ℚ)) =
      (S.image f).card := by
  classical
  have h : (∑ m ∈ S.image f, (1 : ℚ)) = (S.image f).card := by
    rw [Finset.sum_const, nsmul_eq_mul]
    norm_num
  rw [← h]
  refine Finset.sum_congr rfl ?_
  intro m hm
  have hne : (S.filter (fun w => f w = m)).Nonempty := by
    rcases Finset.mem_image.mp hm with ⟨w, hw, rfl⟩
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
  have hpos : 0 < (S.filter (fun w => f w = m)).card :=
    Finset.card_pos.mpr hne
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcast : ((S.filter (fun w => f w = m)).card : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hpos
  field_simp [hcast]

/-- The vector fiber `{(a,b) ∈ A × B : a - b = w}`. -/
def fiber (A B : Finset (ℤ × ℤ)) (w : ℤ × ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (A ×ˢ B).filter (fun ab => ab.1 - ab.2 = w)

/-- For `0 ≤ x < L`, one has `x / M < ceil(L/M)`. -/
lemma ediv_lt_ceilDiv (x : ℤ) (L M : ℕ) (hM : 1 ≤ M) (hx0 : 0 ≤ x)
    (hxL : x < L) : x / (M : ℤ) < ((ceilDiv L M : ℕ) : ℤ) := by
  have hLc : L ≤ M * ceilDiv L M := by
    have h1 := Nat.div_add_mod (L + M - 1) M
    have h2 := Nat.mod_lt (L + M - 1) (by omega : 0 < M)
    unfold ceilDiv
    omega
  have hLcZ : (L : ℤ) ≤ (M : ℤ) * ((ceilDiv L M : ℕ) : ℤ) := by exact_mod_cast hLc
  have hMpos : (0 : ℤ) < M := by exact_mod_cast hM
  have h3 := Int.mul_ediv_add_emod x M
  have h4 := Int.emod_nonneg x (ne_of_gt hMpos)
  by_contra hcon
  have hcon' := not_lt.mp hcon
  nlinarith

/-- Equal quotients and `M ∣ x - y` force `x = y`. -/
lemma eq_of_ediv_eq_of_dvd (x y M : ℤ) (h : x / M = y / M) (hd : M ∣ x - y) :
    x = y := by
  have hmod : x % M = y % M :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
  have h1 := Int.mul_ediv_add_emod x M
  have h2 := Int.mul_ediv_add_emod y M
  rw [h] at h1
  linarith

/-- Pointwise vector multiplicity: for `A ⊆ [0,L)^2`, `B ⊆ M ℤ^2` and
every `w`, `#{(a,b) ∈ A × B : a - b = w} ≤ ceil(L/M)^2`. -/
theorem pointwise_multiplicity (L M : ℕ) (hM : 1 ≤ M)
    (A B : Finset (ℤ × ℤ)) (w : ℤ × ℤ)
    (hA : ∀ a ∈ A, 0 ≤ a.1 ∧ a.1 < L ∧ 0 ≤ a.2 ∧ a.2 < L)
    (hB : ∀ b ∈ B, (M : ℤ) ∣ b.1 ∧ (M : ℤ) ∣ b.2) :
    (fiber A B w).card ≤ (ceilDiv L M) ^ 2 := by
  classical
  have hT : (Finset.Ico (0 : ℤ) (ceilDiv L M) ×ˢ
      Finset.Ico (0 : ℤ) (ceilDiv L M)).card = (ceilDiv L M) ^ 2 := by
    rw [Finset.card_product, Int.card_Ico, sub_zero, Int.toNat_natCast, sq]
  rw [← hT]
  have hMnn : (0 : ℤ) ≤ M := Int.natCast_nonneg M
  apply Finset.card_le_card_of_injOn (fun ab => (ab.1.1 / (M : ℤ), ab.1.2 / (M : ℤ)))
  · rintro ⟨a, b⟩ hab
    simp only [fiber, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hab
    obtain ⟨⟨ha, _⟩, _⟩ := hab
    obtain ⟨h1, h2, h3, h4⟩ := hA a ha
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Ico, Set.mem_Ico]
    exact ⟨⟨Int.ediv_nonneg h1 hMnn, ediv_lt_ceilDiv _ _ _ hM h1 h2⟩,
      ⟨Int.ediv_nonneg h3 hMnn, ediv_lt_ceilDiv _ _ _ hM h3 h4⟩⟩
  · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
    simp only [fiber, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hab hab'
    obtain ⟨⟨_, hb⟩, hw⟩ := hab
    obtain ⟨⟨_, hb'⟩, hw'⟩ := hab'
    simp only [Prod.mk.injEq] at heq
    have hB1 := hB b hb
    have hB2 := hB b' hb'
    have e1 := congrArg Prod.fst hw
    have e2 := congrArg Prod.snd hw
    have e1' := congrArg Prod.fst hw'
    have e2' := congrArg Prod.snd hw'
    simp only [Prod.fst_sub, Prod.snd_sub] at e1 e2 e1' e2'
    have hx : a.1 = a'.1 := eq_of_ediv_eq_of_dvd _ _ _ heq.1 (by
      rw [show a.1 - a'.1 = b.1 - b'.1 by linarith]
      exact dvd_sub hB1.1 hB2.1)
    have hy : a.2 = a'.2 := eq_of_ediv_eq_of_dvd _ _ _ heq.2 (by
      rw [show a.2 - a'.2 = b.2 - b'.2 by linarith]
      exact dvd_sub hB1.2 hB2.2)
    have ha_eq : a = a' := Prod.ext hx hy
    have hb_eq : b = b' := by
      calc b = a - w := by rw [← hw]; abel
        _ = a' - w := by rw [ha_eq]
        _ = b' := by rw [← hw']; abel
    rw [ha_eq, hb_eq]

end Core3
