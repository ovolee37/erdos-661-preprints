import Mathlib

namespace OMA.Erdos661

open Finset

/-- 1. Collision Cauchy-Schwarz bridge for an arbitrary integer metric `Q`. -/
theorem distinct_distances_mul_box_energy_ge
    (A B DiffBox : Finset (ℤ × ℤ))
    (hsub : ∀ a ∈ A, ∀ b ∈ B, (a.1 - b.1, a.2 - b.2) ∈ DiffBox)
    (Q : ℤ × ℤ → ℕ) :
    (A.card * B.card) ^ 2 ≤
      ((A ×ˢ B).image (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
        Q (p.1.1 - p.2.1, p.1.2 - p.2.2))).card *
      (∑ t ∈ DiffBox.image Q, (DiffBox.filter (fun z => Q z = t)).card ^ 2) *
      (min A.card B.card) ^ 2 := by
  classical
  let F : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := A ×ˢ B
  let d : (ℤ × ℤ) × (ℤ × ℤ) → ℤ × ℤ := fun p => (p.1.1 - p.2.1, p.1.2 - p.2.2)
  let g : (ℤ × ℤ) × (ℤ × ℤ) → ℕ := fun p => Q (d p)
  let I : Finset ℕ := F.image g
  let m : ℕ := min A.card B.card
  let r : ℕ → ℕ := fun t => (DiffBox.filter (fun z => Q z = t)).card
  have hF : F.card = A.card * B.card := card_product A B
  have hsubI : I ⊆ DiffBox.image Q := by
    intro t ht
    simp only [I, F, g, d, mem_image] at ht ⊢
    obtain ⟨p, hp, rfl⟩ := ht
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    exact ⟨_, hsub p.1 ha p.2 hb, rfl⟩
  have hfiber : ∀ t ∈ I, (F.filter (fun p => g p = t)).card ≤ m * r t := by
    intro t ht
    have hAle : (F.filter (fun p => g p = t)).card ≤ A.card * r t := by
      let φ : (ℤ × ℤ) × (ℤ × ℤ) → (ℤ × ℤ) × (ℤ × ℤ) := fun p => (p.1, d p)
      have hinj : Set.InjOn φ ↑(F.filter (fun p => g p = t)) := by
        intro p hp q hq heq
        have h1 : p.1 = q.1 := by simpa [φ] using congrArg Prod.fst heq
        have h2 : d p = d q := by simpa [φ] using congrArg Prod.snd heq
        have h21 : p.1.1 - p.2.1 = q.1.1 - q.2.1 := congrArg Prod.fst h2
        have h22 : p.1.2 - p.2.2 = q.1.2 - q.2.2 := congrArg Prod.snd h2
        have h20 : p.1.1 = q.1.1 := congrArg Prod.fst h1
        have h21' : p.1.2 = q.1.2 := congrArg Prod.snd h1
        have hp2 : p.2.1 = q.2.1 := by linarith
        have hp3 : p.2.2 = q.2.2 := by linarith
        exact Prod.ext h1 (Prod.ext hp2 hp3)
      have himage : (F.filter (fun p => g p = t)).image φ ⊆ A ×ˢ (DiffBox.filter (fun z => Q z = t)) := by
        intro y hy
        simp only [mem_image] at hy
        obtain ⟨p, hp, rfl⟩ := hy
        simp only [F, mem_filter, mem_product] at hp
        obtain ⟨⟨ha, hb⟩, hgt⟩ := hp
        simp only [mem_product, mem_filter]
        refine ⟨ha, ?_⟩
        have : d p ∈ DiffBox := hsub p.1 ha p.2 hb
        have hQt : Q (d p) = t := hgt
        exact ⟨this, hQt⟩
      calc (F.filter (fun p => g p = t)).card
          = ((F.filter (fun p => g p = t)).image φ).card := (card_image_of_injOn hinj).symm
        _ ≤ (A ×ˢ (DiffBox.filter (fun z => Q z = t))).card := card_le_card himage
        _ = A.card * r t := by simp [r, card_product]
    have hBle : (F.filter (fun p => g p = t)).card ≤ B.card * r t := by
      let ψ : (ℤ × ℤ) × (ℤ × ℤ) → (ℤ × ℤ) × (ℤ × ℤ) := fun p => (p.2, d p)
      have hinj : Set.InjOn ψ ↑(F.filter (fun p => g p = t)) := by
        intro p hp q hq heq
        have h1 : p.2 = q.2 := by simpa [ψ] using congrArg Prod.fst heq
        have h2 : d p = d q := by simpa [ψ] using congrArg Prod.snd heq
        have h21 : p.1.1 - p.2.1 = q.1.1 - q.2.1 := congrArg Prod.fst h2
        have h22 : p.1.2 - p.2.2 = q.1.2 - q.2.2 := congrArg Prod.snd h2
        have h20 : p.2.1 = q.2.1 := congrArg Prod.fst h1
        have h21' : p.2.2 = q.2.2 := congrArg Prod.snd h1
        have hp2 : p.1.1 = q.1.1 := by linarith
        have hp3 : p.1.2 = q.1.2 := by linarith
        exact Prod.ext (Prod.ext hp2 hp3) h1
      have himage : (F.filter (fun p => g p = t)).image ψ ⊆ B ×ˢ (DiffBox.filter (fun z => Q z = t)) := by
        intro y hy
        simp only [mem_image] at hy
        obtain ⟨p, hp, rfl⟩ := hy
        simp only [F, mem_filter, mem_product] at hp
        obtain ⟨⟨ha, hb⟩, hgt⟩ := hp
        simp only [mem_product, mem_filter]
        refine ⟨hb, ?_⟩
        exact ⟨hsub p.1 ha p.2 hb, hgt⟩
      calc (F.filter (fun p => g p = t)).card
          = ((F.filter (fun p => g p = t)).image ψ).card := (card_image_of_injOn hinj).symm
        _ ≤ (B ×ˢ (DiffBox.filter (fun z => Q z = t))).card := card_le_card himage
        _ = B.card * r t := by simp [r, card_product]
    have hmin : m * r t = min (A.card * r t) (B.card * r t) := by
      by_cases h : A.card ≤ B.card
      · simp only [m]; rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_right _ h)]
      · have hBA : B.card ≤ A.card := le_of_lt (lt_of_not_ge h)
        simp only [m]; rw [min_eq_right hBA, min_eq_right (Nat.mul_le_mul_right _ hBA)]
    simpa [hmin] using le_min hAle hBle
  -- C-S
  have hcs : (F.card) ^ 2 ≤ I.card * ∑ t ∈ I, ((F.filter (fun p => g p = t)).card) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := I) (f := fun t => (F.filter (fun p => g p = t)).card)
    rw [← card_eq_sum_card_image g F] at h
    simpa using h
  have hsum : (∑ t ∈ I, ((F.filter (fun p => g p = t)).card) ^ 2) ≤ m ^ 2 * ∑ t ∈ I, (r t) ^ 2 := by
    have h1 : ∀ t ∈ I, ((F.filter (fun p => g p = t)).card) ^ 2 ≤ (m * r t) ^ 2 := by
      intro t ht
      exact Nat.pow_le_pow_left (hfiber t ht) 2
    calc (∑ t ∈ I, ((F.filter (fun p => g p = t)).card) ^ 2)
        ≤ ∑ t ∈ I, (m * r t) ^ 2 := sum_le_sum h1
      _ = m ^ 2 * ∑ t ∈ I, (r t) ^ 2 := by
        simp_rw [mul_pow]
        rw [mul_sum]
  have hbox : (∑ t ∈ I, (r t) ^ 2) ≤ ∑ t ∈ DiffBox.image Q, (r t) ^ 2 := by
    exact sum_le_sum_of_subset_of_nonneg hsubI (fun t ht hti => by positivity)
  calc (A.card * B.card) ^ 2 = (F.card) ^ 2 := by rw [hF]
    _ ≤ I.card * ∑ t ∈ I, ((F.filter (fun p => g p = t)).card) ^ 2 := hcs
    _ ≤ I.card * (m ^ 2 * ∑ t ∈ I, (r t) ^ 2) := by
      exact Nat.mul_le_mul_left _ hsum
    _ ≤ I.card * (m ^ 2 * ∑ t ∈ DiffBox.image Q, (r t) ^ 2) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbox)
    _ = ((A ×ˢ B).image (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
        Q (p.1.1 - p.2.1, p.1.2 - p.2.2))).card *
      (∑ t ∈ DiffBox.image Q, (DiffBox.filter (fun z => Q z = t)).card ^ 2) *
      (min A.card B.card) ^ 2 := by
      simp [I, F, g, d, m, r, mul_assoc, mul_comm]

/-- 2a. Arithmetic core of the shifted-patch injectivity. -/
theorem shifted_patch_norm_injective_x
    (L : ℕ) (dx1 dx2 dy1 dy2 : ℤ)
    (hx1 : 4 * (L : ℤ) ^ 2 < dx1) (hx2 : 4 * (L : ℤ) ^ 2 < dx2)
    (hy1 : |dy1| ≤ 2 * (L : ℤ)) (hy2 : |dy2| ≤ 2 * (L : ℤ))
    (h : dx1 ^ 2 + dy1 ^ 2 = dx2 ^ 2 + dy2 ^ 2) :
    dx1 = dx2 ∧ |dy1| = |dy2| := by
  have hdy1 : dy1 ^ 2 ≤ 4 * (L : ℤ) ^ 2 := by
    have h1 := sq_abs dy1
    nlinarith [h1, abs_nonneg dy1, hy1]
  have hdy2 : dy2 ^ 2 ≤ 4 * (L : ℤ) ^ 2 := by
    have h2 := sq_abs dy2
    nlinarith [h2, abs_nonneg dy2, hy2]
  have hdx : dx1 = dx2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : (1 : ℤ) ≤ dx2 - dx1 := by omega
      have h2 : 8 * (L : ℤ) ^ 2 < dx1 + dx2 := by nlinarith
      have hpos : (0 : ℤ) ≤ dx1 + dx2 := by nlinarith
      have hprod : 4 * (L : ℤ) ^ 2 < (dx2 - dx1) * (dx2 + dx1) := by
        have hm := mul_le_mul_of_nonneg_right h1 hpos
        nlinarith
      have heq : (dx2 - dx1) * (dx2 + dx1) = dy1 ^ 2 - dy2 ^ 2 := by nlinarith
      nlinarith
    · have h1 : (1 : ℤ) ≤ dx1 - dx2 := by omega
      have h2 : 8 * (L : ℤ) ^ 2 < dx1 + dx2 := by nlinarith
      have hpos : (0 : ℤ) ≤ dx1 + dx2 := by nlinarith
      have hprod : 4 * (L : ℤ) ^ 2 < (dx1 - dx2) * (dx1 + dx2) := by
        have hm := mul_le_mul_of_nonneg_right h1 hpos
        nlinarith
      have heq : (dx1 - dx2) * (dx1 + dx2) = dy2 ^ 2 - dy1 ^ 2 := by nlinarith
      nlinarith
  subst hdx
  have hdy : dy1 ^ 2 = dy2 ^ 2 := by linarith
  exact ⟨rfl, abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp hdy)⟩

/-- 3a. Arithmetic core of the eccentric/disjoint-y injectivity. -/
theorem eccentric_norm_injective_y
    (L1 : ℕ) (dx1 dx2 dy1 dy2 : ℤ)
    (hx1 : |dx1| ≤ (L1 : ℤ)) (hx2 : |dx2| ≤ (L1 : ℤ))
    (hy1 : 2 * (L1 : ℤ) ^ 2 ≤ dy1) (hy2 : 2 * (L1 : ℤ) ^ 2 ≤ dy2)
    (h : dx1 ^ 2 + dy1 ^ 2 = dx2 ^ 2 + dy2 ^ 2) :
    dy1 = dy2 ∧ |dx1| = |dx2| := by
  have hdx1 : dx1 ^ 2 ≤ (L1 : ℤ) ^ 2 := by
    have h1 := sq_abs dx1
    nlinarith [h1, abs_nonneg dx1, hx1]
  have hdx2 : dx2 ^ 2 ≤ (L1 : ℤ) ^ 2 := by
    have h2 := sq_abs dx2
    nlinarith [h2, abs_nonneg dx2, hx2]
  have hdy : dy1 = dy2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : (1 : ℤ) ≤ dy2 - dy1 := by omega
      have h2 : 4 * (L1 : ℤ) ^ 2 ≤ dy1 + dy2 := by nlinarith
      have hpos : (0 : ℤ) ≤ dy1 + dy2 := by nlinarith
      have hprod : (L1 : ℤ) ^ 2 < (dy2 - dy1) * (dy2 + dy1) := by
        have hm := mul_le_mul_of_nonneg_right h1 hpos
        nlinarith
      have heq : (dy2 - dy1) * (dy2 + dy1) = dx1 ^ 2 - dx2 ^ 2 := by nlinarith
      nlinarith
    · have h1 : (1 : ℤ) ≤ dy1 - dy2 := by omega
      have h2 : 4 * (L1 : ℤ) ^ 2 ≤ dy1 + dy2 := by nlinarith
      have hpos : (0 : ℤ) ≤ dy1 + dy2 := by nlinarith
      have hprod : (L1 : ℤ) ^ 2 < (dy1 - dy2) * (dy1 + dy2) := by
        have hm := mul_le_mul_of_nonneg_right h1 hpos
        nlinarith
      have heq : (dy1 - dy2) * (dy1 + dy2) = dx2 ^ 2 - dx1 ^ 2 := by nlinarith
      nlinarith
  subst hdy
  have hdx : dx1 ^ 2 = dx2 ^ 2 := by linarith
  exact ⟨rfl, abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp hdx)⟩

/-- 2b. Fiber-two counting for the shifted patch. -/
theorem shifted_patch_fiber_two
    (L : ℕ) (Δ : Finset (ℤ × ℤ))
    (hΔ : ∀ z ∈ Δ, 4 * (L : ℤ) ^ 2 < z.1 ∧ |z.2| ≤ 2 * (L : ℤ)) :
    2 * (Δ.image (fun z : ℤ × ℤ => z.1 ^ 2 + z.2 ^ 2)).card ≥ Δ.card := by
  classical
  have hfiber : ∀ t, (Δ.filter (fun z : ℤ × ℤ => z.1 ^ 2 + z.2 ^ 2 = t)).card ≤ 2 := by
    intro t
    let S : Finset (ℤ × ℤ) := Δ.filter (fun z => z.1 ^ 2 + z.2 ^ 2 = t)
    have hinj : Set.InjOn (fun z : ℤ × ℤ => decide (0 ≤ z.2)) ↑S := by
      intro z1 hz1 z2 hz2 hsign
      have hz1S : z1 ∈ S := Finset.mem_coe.mp hz1
      have hz2S : z2 ∈ S := Finset.mem_coe.mp hz2
      simp only [S, mem_filter] at hz1S hz2S
      have h1 : z1.1 ^ 2 + z1.2 ^ 2 = z2.1 ^ 2 + z2.2 ^ 2 := by rw [hz1S.2, hz2S.2]
      have hz1' := hΔ z1 hz1S.1
      have hz2' := hΔ z2 hz2S.1
      have harith := shifted_patch_norm_injective_x L z1.1 z2.1 z1.2 z2.2 hz1'.1 hz2'.1 hz1'.2 hz2'.2 h1
      have hiff : (0 ≤ z1.2) ↔ (0 ≤ z2.2) := by
        simpa using hsign
      have hdy : z1.2 = z2.2 := by
        rcases abs_eq_abs.mp harith.2 with h | h
        · exact h
        · by_cases h2 : 0 ≤ z2.2
          · have h3 : 0 ≤ z1.2 := hiff.mpr h2
            have h4 : z1.2 = -z2.2 := h
            omega
          · have h3 : 0 ≤ z1.2 := by
              have : 0 ≤ -z2.2 := by omega
              simpa [h] using this
            exact absurd (hiff.mp h3) h2
      exact Prod.ext harith.1 hdy
    have hcard := card_image_of_injOn hinj
    have hle : (S.image (fun z : ℤ × ℤ => decide (0 ≤ z.2))).card ≤ 2 := by
      have hsub : S.image (fun z : ℤ × ℤ => decide (0 ≤ z.2)) ⊆ Finset.univ := by intro x hx; simp
      have := card_le_card hsub
      simpa using this
    change S.card ≤ 2
    omega
  calc Δ.card = ∑ t ∈ Δ.image (fun z : ℤ × ℤ => z.1 ^ 2 + z.2 ^ 2), (Δ.filter (fun z => z.1 ^ 2 + z.2 ^ 2 = t)).card := card_eq_sum_card_image _ _
    _ ≤ ∑ t ∈ Δ.image (fun z : ℤ × ℤ => z.1 ^ 2 + z.2 ^ 2), 2 := sum_le_sum (fun t ht => hfiber t)
    _ = (Δ.image (fun z : ℤ × ℤ => z.1 ^ 2 + z.2 ^ 2)).card * 2 := by simp
    _ = 2 * (Δ.image (fun z : ℤ × ℤ => z.1 ^ 2 + z.2 ^ 2)).card := by omega

/-- 2c. Shifted patch: linear distinct-distance lower bound. -/
theorem shifted_patch_distinct_distances_linear
    (L : ℕ) (s : ℤ) (hs : 8 * (L : ℤ) ^ 2 < s)
    (A B : Finset (ℤ × ℤ))
    (hA : ∀ a ∈ A, -(L : ℤ) ≤ a.1 ∧ a.1 ≤ (L : ℤ) ∧ -(L : ℤ) ≤ a.2 ∧ a.2 ≤ (L : ℤ))
    (hB : ∀ b ∈ B, s - (L : ℤ) ≤ b.1 ∧ b.1 ≤ s + (L : ℤ) ∧ -(L : ℤ) ≤ b.2 ∧ b.2 ≤ (L : ℤ))
    (hAn : A.Nonempty) (hBn : B.Nonempty) :
    2 * ((A ×ˢ B).image (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
      (p.2.1 - p.1.1) ^ 2 + (p.2.2 - p.1.2) ^ 2)).card ≥ max A.card B.card := by
  classical
  let Δ : Finset (ℤ × ℤ) := (A ×ˢ B).image (fun p => (p.2.1 - p.1.1, p.2.2 - p.1.2))
  have hΔ : ∀ z ∈ Δ, 4 * (L : ℤ) ^ 2 < z.1 ∧ |z.2| ≤ 2 * (L : ℤ) := by
    intro z hz
    simp only [Δ, mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    have ha' := hA p.1 ha
    have hb' := hB p.2 hb
    constructor
    · have h1 : s - 2 * (L : ℤ) ≤ p.2.1 - p.1.1 := by linarith [ha'.1, hb'.1]
      have h2 : 4 * (L : ℤ) ^ 2 < s - 2 * (L : ℤ) := by
        have hL : (0 : ℤ) ≤ (L : ℤ) := Nat.cast_nonneg L
        nlinarith [hs, hL]
      linarith
    · have h1 : -(2 * (L : ℤ)) ≤ p.2.2 - p.1.2 := by linarith [ha'.2.2.1, hb'.2.2.2]
      have h2 : p.2.2 - p.1.2 ≤ 2 * (L : ℤ) := by linarith [ha'.2.2.2, hb'.2.2.1]
      rw [abs_le]
      exact ⟨h1, h2⟩
  have hfiber := shifted_patch_fiber_two L Δ hΔ
  have hAle : A.card ≤ Δ.card := by
    obtain ⟨b0, hb0⟩ := hBn
    let φ : ℤ × ℤ → ℤ × ℤ := fun a => (b0.1 - a.1, b0.2 - a.2)
    have hinj : Set.InjOn φ ↑A := by
      intro a1 ha1 a2 ha2 heq
      have h1 : b0.1 - a1.1 = b0.1 - a2.1 := congrArg Prod.fst heq
      have h2 : b0.2 - a1.2 = b0.2 - a2.2 := congrArg Prod.snd heq
      exact Prod.ext (by linarith) (by linarith)
    have himage : A.image φ ⊆ Δ := by
      intro y hy
      simp only [mem_image] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      simp only [Δ, mem_image]
      exact ⟨(a, b0), mem_product.mpr ⟨ha, hb0⟩, rfl⟩
    calc A.card = (A.image φ).card := (card_image_of_injOn hinj).symm
      _ ≤ Δ.card := card_le_card himage
  have hBle : B.card ≤ Δ.card := by
    obtain ⟨a0, ha0⟩ := hAn
    let ψ : ℤ × ℤ → ℤ × ℤ := fun b => (b.1 - a0.1, b.2 - a0.2)
    have hinj : Set.InjOn ψ ↑B := by
      intro b1 hb1 b2 hb2 heq
      have h1 : b1.1 - a0.1 = b2.1 - a0.1 := congrArg Prod.fst heq
      have h2 : b1.2 - a0.2 = b2.2 - a0.2 := congrArg Prod.snd heq
      exact Prod.ext (by linarith) (by linarith)
    have himage : B.image ψ ⊆ Δ := by
      intro y hy
      simp only [mem_image] at hy
      obtain ⟨b, hb, rfl⟩ := hy
      simp only [Δ, mem_image]
      exact ⟨(a0, b), mem_product.mpr ⟨ha0, hb⟩, rfl⟩
    calc B.card = (B.image ψ).card := (card_image_of_injOn hinj).symm
      _ ≤ Δ.card := card_le_card himage
  let Dset : Finset ℤ := (A ×ˢ B).image (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
    (p.2.1 - p.1.1) ^ 2 + (p.2.2 - p.1.2) ^ 2)
  have himg : Δ.image (fun z : ℤ × ℤ => z.1 ^ 2 + z.2 ^ 2) = Dset := by
    simp only [Δ, Dset, Finset.image_image]
    rfl
  have hAle2 : A.card ≤ 2 * Dset.card := by
    calc A.card ≤ Δ.card := hAle
      _ ≤ 2 * (Δ.image (fun z : ℤ × ℤ => z.1 ^ 2 + z.2 ^ 2)).card := hfiber
      _ = 2 * Dset.card := by rw [himg]
  have hBle2 : B.card ≤ 2 * Dset.card := by
    calc B.card ≤ Δ.card := hBle
      _ ≤ 2 * (Δ.image (fun z : ℤ × ℤ => z.1 ^ 2 + z.2 ^ 2)).card := hfiber
      _ = 2 * Dset.card := by rw [himg]
  have hgoal : max A.card B.card ≤ 2 * Dset.card := max_le hAle2 hBle2
  simpa [Dset] using hgoal

/-- 3b. Fiber-two counting for the eccentric / disjoint-y case. -/
theorem eccentric_fiber_two
    (L1 : ℕ) (Δ : Finset (ℤ × ℤ))
    (hΔ : ∀ z ∈ Δ, |z.1| ≤ (L1 : ℤ) ∧ 2 * (L1 : ℤ) ^ 2 ≤ z.2) :
    2 * (Δ.image (fun z : ℤ × ℤ => z.1 ^ 2 + z.2 ^ 2)).card ≥ Δ.card := by
  classical
  have hfiber : ∀ t, (Δ.filter (fun z : ℤ × ℤ => z.1 ^ 2 + z.2 ^ 2 = t)).card ≤ 2 := by
    intro t
    let S : Finset (ℤ × ℤ) := Δ.filter (fun z => z.1 ^ 2 + z.2 ^ 2 = t)
    have hinj : Set.InjOn (fun z : ℤ × ℤ => decide (0 ≤ z.1)) ↑S := by
      intro z1 hz1 z2 hz2 hsign
      have hz1S : z1 ∈ S := Finset.mem_coe.mp hz1
      have hz2S : z2 ∈ S := Finset.mem_coe.mp hz2
      simp only [S, mem_filter] at hz1S hz2S
      have h1 : z1.1 ^ 2 + z1.2 ^ 2 = z2.1 ^ 2 + z2.2 ^ 2 := by rw [hz1S.2, hz2S.2]
      have hz1' := hΔ z1 hz1S.1
      have hz2' := hΔ z2 hz2S.1
      have harith := eccentric_norm_injective_y L1 z1.1 z2.1 z1.2 z2.2 hz1'.1 hz2'.1 hz1'.2 hz2'.2 h1
      have hiff : (0 ≤ z1.1) ↔ (0 ≤ z2.1) := by
        simpa using hsign
      have hdx : z1.1 = z2.1 := by
        rcases abs_eq_abs.mp harith.2 with h | h
        · exact h
        · by_cases h2 : 0 ≤ z2.1
          · have h3 : 0 ≤ z1.1 := hiff.mpr h2
            have h4 : z1.1 = -z2.1 := h
            omega
          · have h3 : 0 ≤ z1.1 := by
              have : 0 ≤ -z2.1 := by omega
              simpa [h] using this
            exact absurd (hiff.mp h3) h2
      exact Prod.ext hdx harith.1
    have hcard := card_image_of_injOn hinj
    have hle : (S.image (fun z : ℤ × ℤ => decide (0 ≤ z.1))).card ≤ 2 := by
      have hsub : S.image (fun z : ℤ × ℤ => decide (0 ≤ z.1)) ⊆ Finset.univ := by intro x hx; simp
      have := card_le_card hsub
      simpa using this
    change S.card ≤ 2
    omega
  calc Δ.card = ∑ t ∈ Δ.image (fun z : ℤ × ℤ => z.1 ^ 2 + z.2 ^ 2), (Δ.filter (fun z => z.1 ^ 2 + z.2 ^ 2 = t)).card := card_eq_sum_card_image _ _
    _ ≤ ∑ t ∈ Δ.image (fun z : ℤ × ℤ => z.1 ^ 2 + z.2 ^ 2), 2 := sum_le_sum (fun t ht => hfiber t)
    _ = (Δ.image (fun z : ℤ × ℤ => z.1 ^ 2 + z.2 ^ 2)).card * 2 := by simp
    _ = 2 * (Δ.image (fun z : ℤ × ℤ => z.1 ^ 2 + z.2 ^ 2)).card := by omega

/-- 3c. Eccentric strips: linear distinct-distance lower bound. -/
theorem eccentric_disjoint_y_linear
    (L1 : ℕ) (A B : Finset (ℤ × ℤ))
    (hA : ∀ a ∈ A, 0 ≤ a.1 ∧ a.1 ≤ (L1 : ℤ))
    (hB : ∀ b ∈ B, 0 ≤ b.1 ∧ b.1 ≤ (L1 : ℤ))
    (hsep : ∀ a ∈ A, ∀ b ∈ B, 2 * (L1 : ℤ) ^ 2 ≤ b.2 - a.2)
    (hAn : A.Nonempty) (hBn : B.Nonempty) :
    2 * ((A ×ˢ B).image (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
      (p.2.1 - p.1.1) ^ 2 + (p.2.2 - p.1.2) ^ 2)).card ≥ max A.card B.card := by
  classical
  let Δ : Finset (ℤ × ℤ) := (A ×ˢ B).image (fun p => (p.2.1 - p.1.1, p.2.2 - p.1.2))
  have hΔ : ∀ z ∈ Δ, |z.1| ≤ (L1 : ℤ) ∧ 2 * (L1 : ℤ) ^ 2 ≤ z.2 := by
    intro z hz
    simp only [Δ, mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    have ha' := hA p.1 ha
    have hb' := hB p.2 hb
    constructor
    · rw [abs_le]
      constructor <;> linarith [ha'.1, ha'.2, hb'.1, hb'.2]
    · exact hsep p.1 ha p.2 hb
  have hfiber := eccentric_fiber_two L1 Δ hΔ
  have hAle : A.card ≤ Δ.card := by
    obtain ⟨b0, hb0⟩ := hBn
    let φ : ℤ × ℤ → ℤ × ℤ := fun a => (b0.1 - a.1, b0.2 - a.2)
    have hinj : Set.InjOn φ ↑A := by
      intro a1 ha1 a2 ha2 heq
      have h1 : b0.1 - a1.1 = b0.1 - a2.1 := congrArg Prod.fst heq
      have h2 : b0.2 - a1.2 = b0.2 - a2.2 := congrArg Prod.snd heq
      exact Prod.ext (by linarith) (by linarith)
    have himage : A.image φ ⊆ Δ := by
      intro y hy
      simp only [mem_image] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      simp only [Δ, mem_image]
      exact ⟨(a, b0), mem_product.mpr ⟨ha, hb0⟩, rfl⟩
    calc A.card = (A.image φ).card := (card_image_of_injOn hinj).symm
      _ ≤ Δ.card := card_le_card himage
  have hBle : B.card ≤ Δ.card := by
    obtain ⟨a0, ha0⟩ := hAn
    let ψ : ℤ × ℤ → ℤ × ℤ := fun b => (b.1 - a0.1, b.2 - a0.2)
    have hinj : Set.InjOn ψ ↑B := by
      intro b1 hb1 b2 hb2 heq
      have h1 : b1.1 - a0.1 = b2.1 - a0.1 := congrArg Prod.fst heq
      have h2 : b1.2 - a0.2 = b2.2 - a0.2 := congrArg Prod.snd heq
      exact Prod.ext (by linarith) (by linarith)
    have himage : B.image ψ ⊆ Δ := by
      intro y hy
      simp only [mem_image] at hy
      obtain ⟨b, hb, rfl⟩ := hy
      simp only [Δ, mem_image]
      exact ⟨(a0, b), mem_product.mpr ⟨ha0, hb⟩, rfl⟩
    calc B.card = (B.image ψ).card := (card_image_of_injOn hinj).symm
      _ ≤ Δ.card := card_le_card himage
  let Dset : Finset ℤ := (A ×ˢ B).image (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
    (p.2.1 - p.1.1) ^ 2 + (p.2.2 - p.1.2) ^ 2)
  have himg : Δ.image (fun z : ℤ × ℤ => z.1 ^ 2 + z.2 ^ 2) = Dset := by
    simp only [Δ, Dset, Finset.image_image]
    rfl
  have hAle2 : A.card ≤ 2 * Dset.card := by
    calc A.card ≤ Δ.card := hAle
      _ ≤ 2 * (Δ.image (fun z : ℤ × ℤ => z.1 ^ 2 + z.2 ^ 2)).card := hfiber
      _ = 2 * Dset.card := by rw [himg]
  have hBle2 : B.card ≤ 2 * Dset.card := by
    calc B.card ≤ Δ.card := hBle
      _ ≤ 2 * (Δ.image (fun z : ℤ × ℤ => z.1 ^ 2 + z.2 ^ 2)).card := hfiber
      _ = 2 * Dset.card := by rw [himg]
  have hgoal : max A.card B.card ≤ 2 * Dset.card := max_le hAle2 hBle2
  simpa [Dset] using hgoal



set_option maxHeartbeats 2000000



open Finset

/-- Axis-aligned integer rectangle `[-M1,M1] x [-M2,M2]`. -/
noncomputable def rectBox (M1 M2 : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(M1 : ℤ)) (M1 : ℤ) ×ˢ Finset.Icc (-(M2 : ℤ)) (M2 : ℤ)

/-- Squared Euclidean norm as a natural number. -/
def normSq (z : ℤ × ℤ) : ℕ := z.1.natAbs ^ 2 + z.2.natAbs ^ 2

/-- Sum of squared fiber sizes of `f` on `s`. -/
def boxEnergy (s : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℕ) : ℕ :=
  ∑ t ∈ s.image f, (s.filter (fun z => f z = t)).card ^ 2

/-- Lemma 1: at most four points share all absolute coordinates with a given point. -/
theorem trivial_collisions_le (M1 M2 : ℕ) (z1 : ℤ × ℤ) :
    ((rectBox M1 M2).filter
      (fun z2 => z2.1.natAbs = z1.1.natAbs ∧ z2.2.natAbs = z1.2.natAbs)).card ≤ 4 := by
  classical
  let S : Finset (ℤ × ℤ) :=
    (rectBox M1 M2).filter (fun z2 => z2.1.natAbs = z1.1.natAbs ∧ z2.2.natAbs = z1.2.natAbs)
  have hsub : S ⊆ ({z1.1, -z1.1} : Finset ℤ) ×ˢ ({z1.2, -z1.2} : Finset ℤ) := by
    intro z hz
    simp only [S, mem_filter, mem_product, mem_insert, mem_singleton] at hz ⊢
    exact ⟨Int.natAbs_eq_natAbs_iff.mp hz.2.1, Int.natAbs_eq_natAbs_iff.mp hz.2.2⟩
  have h1 : ({z1.1, -z1.1} : Finset ℤ).card ≤ 2 := by
    have h := Finset.card_insert_le z1.1 ({-z1.1} : Finset ℤ)
    simpa using h
  have h2 : ({z1.2, -z1.2} : Finset ℤ).card ≤ 2 := by
    have h := Finset.card_insert_le z1.2 ({-z1.2} : Finset ℤ)
    simpa using h
  calc S.card ≤ (({z1.1, -z1.1} : Finset ℤ) ×ˢ ({z1.2, -z1.2} : Finset ℤ)).card :=
        card_le_card hsub
    _ = ({z1.1, -z1.1} : Finset ℤ).card * ({z1.2, -z1.2} : Finset ℤ).card := card_product _ _
    _ ≤ 2 * 2 := Nat.mul_le_mul h1 h2
    _ = 4 := by norm_num

/-- Lemma 2: at most `4 * tau(m)` signed factor pairs with `|u*v| = m`. -/
theorem int_prod_eq_card_le (m : ℕ) (hm : 0 < m) (s : Finset (ℤ × ℤ))
    (hs : ∀ p ∈ s, (p.1 * p.2).natAbs = m) :
    s.card ≤ 4 * (Nat.divisors m).card := by
  classical
  let f : ℤ × ℤ → ℕ × Bool × Bool :=
    fun p => (p.1.natAbs, decide (0 ≤ p.1), decide (0 ≤ p.2))
  have hdiv : ∀ p ∈ s, p.1.natAbs ∈ Nat.divisors m := by
    intro p hp
    have h := hs p hp
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    -- p.1.natAbs divides m because |p.1 * p.2| = m
    have hmul : p.1.natAbs * p.2.natAbs = m := by
      simpa [Int.natAbs_mul] using h
    exact ⟨p.2.natAbs, by rw [hmul]⟩
  have hinj : Set.InjOn f ↑s := by
    intro p hp q hq heq
    have h1 : p.1.natAbs = q.1.natAbs := congrArg Prod.fst heq
    have h2 : decide (0 ≤ p.1) = decide (0 ≤ q.1) := congrArg (fun x => x.2.1) heq
    have h3 : decide (0 ≤ p.2) = decide (0 ≤ q.2) := congrArg (fun x => x.2.2) heq
    have hu : p.1 = q.1 := by
      rcases Int.natAbs_eq_natAbs_iff.mp h1 with h | h
      · exact h
      · have hiff : (0 ≤ p.1) ↔ (0 ≤ q.1) := by simpa using h2
        by_cases hq0 : 0 ≤ q.1
        · have hp0 : 0 ≤ p.1 := hiff.mpr hq0
          omega
        · have hp0 : ¬ (0 ≤ p.1) := by
            intro hp0
            exact hq0 (hiff.mp hp0)
          omega
    have hv : p.2 = q.2 := by
      have hmul : p.2.natAbs = q.2.natAbs := by
        have hpp : p.1.natAbs * p.2.natAbs = m := by simpa [Int.natAbs_mul] using hs p hp
        have hqq : q.1.natAbs * q.2.natAbs = m := by simpa [Int.natAbs_mul] using hs q hq
        rw [hu] at hpp
        -- hpp : q.1.natAbs * p.2.natAbs = m, hqq : q.1.natAbs * q.2.natAbs = m
        have hq1 : q.1.natAbs ≠ 0 := by
          intro hzero
          have : m = 0 := by rw [← hqq, hzero, Nat.zero_mul]
          omega
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq1) (by rw [hpp, hqq])
      rcases Int.natAbs_eq_natAbs_iff.mp hmul with h | h
      · exact h
      · have hiff : (0 ≤ p.2) ↔ (0 ≤ q.2) := by simpa using h3
        by_cases hq0 : 0 ≤ q.2
        · have hp0 : 0 ≤ p.2 := hiff.mpr hq0
          omega
        · have hp0 : ¬ (0 ≤ p.2) := by
            intro hp0
            exact hq0 (hiff.mp hp0)
          omega
    exact Prod.ext hu hv
  have hcard := Finset.card_image_of_injOn hinj
  have himage : (s.image f).card ≤ (Nat.divisors m).card * 4 := by
    have hsub : s.image f ⊆ (Nat.divisors m) ×ˢ (Finset.univ : Finset (Bool × Bool)) := by
      intro y hy
      simp only [mem_image] at hy
      obtain ⟨p, hp, rfl⟩ := hy
      simp only [mem_product, mem_univ]
      exact ⟨hdiv p hp, trivial⟩
    calc (s.image f).card ≤ ((Nat.divisors m) ×ˢ (Finset.univ : Finset (Bool × Bool))).card :=
          card_le_card hsub
      _ = (Nat.divisors m).card * 4 := by
        rw [card_product]
        norm_num
  omega



/-- Step 1: boxEnergy is the number of equal-value pairs. -/
theorem boxEnergy_eq_card_pairs (B : Finset (ℤ × ℤ)) (Q : ℤ × ℤ → ℕ) :
    boxEnergy B Q
      = ((B ×ˢ B).filter (fun p : (ℤ × ℤ) × (ℤ × ℤ) => Q p.1 = Q p.2)).card := by
  classical
  let P : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (B ×ˢ B).filter (fun p => Q p.1 = Q p.2)
  have himage : P.image (fun p => Q p.1) = B.image Q := by
    ext t
    constructor
    · intro ht
      simp only [mem_image] at ht
      obtain ⟨p, hp, rfl⟩ := ht
      simp only [P, mem_filter, mem_product] at hp
      exact mem_image_of_mem Q hp.1.1
    · intro ht
      simp only [mem_image] at ht
      obtain ⟨z, hz, rfl⟩ := ht
      simp only [mem_image]
      exact ⟨(z, z), by simp only [P, mem_filter, mem_product]; exact ⟨⟨hz, hz⟩, trivial⟩, rfl⟩
  have hfiber : ∀ t, (P.filter (fun p => Q p.1 = t)).card
      = (B.filter (fun z => Q z = t)).card ^ 2 := by
    intro t
    have h : P.filter (fun p => Q p.1 = t)
        = (B.filter (fun z => Q z = t)) ×ˢ (B.filter (fun z => Q z = t)) := by
      dsimp only [P]
      rw [Finset.filter_filter]
      rw [show (B ×ˢ B).filter (fun p : (ℤ × ℤ) × (ℤ × ℤ) => Q p.1 = Q p.2 ∧ Q p.1 = t)
            = (B ×ˢ B).filter (fun p => Q p.1 = t ∧ Q p.2 = t) from by
          apply Finset.filter_congr
          intro p hp
          simp only [mem_product] at hp
          constructor
          · intro h
            exact ⟨h.2, by rw [← h.1]; exact h.2⟩
          · intro h
            exact ⟨by rw [h.1, h.2], h.1⟩]
      exact Finset.filter_product (fun z => Q z = t) (fun z => Q z = t)
    rw [h, card_product, pow_two]
  calc boxEnergy B Q = ∑ t ∈ B.image Q, (B.filter (fun z => Q z = t)).card ^ 2 := rfl
    _ = ∑ t ∈ P.image (fun p => Q p.1), (B.filter (fun z => Q z = t)).card ^ 2 := by rw [himage]
    _ = ∑ t ∈ P.image (fun p => Q p.1), (P.filter (fun p => Q p.1 = t)).card := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [hfiber t]
    _ = P.card := (Finset.card_eq_sum_card_image _ _).symm



/-- Helper: nonnegative naturals with equal integer squares are equal. -/
theorem nat_of_sq_eq {a b : ℕ} (h : (a : ℤ) ^ 2 = (b : ℤ) ^ 2) : a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact_mod_cast h
  · have hb : b = 0 := by omega
    have ha : a = 0 := by omega
    omega


/-- Coordinate bounds inside `rectBox`. -/
lemma mem_rectBox_iff (M1 M2 : ℕ) (z : ℤ × ℤ) :
    z ∈ rectBox M1 M2 ↔
      (-(M1 : ℤ) ≤ z.1 ∧ z.1 ≤ (M1 : ℤ)) ∧ (-(M2 : ℤ) ≤ z.2 ∧ z.2 ≤ (M2 : ℤ)) := by
  simp [rectBox, Finset.mem_product, Finset.mem_Icc]

/-- Theorem 3: rectangle box-energy hyperbola bound. -/
theorem rect_box_energy_le_divisor_sq_sum (M1 M2 : ℕ) :
    boxEnergy (rectBox M1 M2) normSq
      ≤ 4 * (rectBox M1 M2).card +
        16 * (∑ m ∈ Finset.Icc 1 (M1 ^ 2), (Nat.divisors m).card ^ 2) := by
  classical
  let S : Finset (ℤ × ℤ) := rectBox M1 M2
  let P : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (S ×ˢ S).filter (fun p => normSq p.1 = normSq p.2)
  have hbox : boxEnergy S normSq = P.card := boxEnergy_eq_card_pairs S normSq
  let Pt : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := P.filter (fun p => p.1.1.natAbs = p.2.1.natAbs)
  let Pn : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := P.filter (fun p => p.1.1.natAbs ≠ p.2.1.natAbs)
  have hsplit : P.card = Pt.card + Pn.card := by
    have h := Finset.card_filter_add_card_filter_not (s := P)
      (p := fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.1.natAbs = p.2.1.natAbs)
    simpa [Pt, Pn] using h.symm
  have memS : ∀ z, z ∈ S ↔
      (-(M1 : ℤ) ≤ z.1 ∧ z.1 ≤ (M1 : ℤ)) ∧ (-(M2 : ℤ) ≤ z.2 ∧ z.2 ≤ (M2 : ℤ)) := by
    intro z; simpa [S] using mem_rectBox_iff M1 M2 z
  have hmemP : ∀ p ∈ P, p.1 ∈ S ∧ p.2 ∈ S ∧ normSq p.1 = normSq p.2 := by
    intro p hp
    simp only [P, mem_filter, mem_product] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hQz : ∀ p ∈ P, p.1.1 ^ 2 + p.1.2 ^ 2 = p.2.1 ^ 2 + p.2.2 ^ 2 := by
    intro p hp
    have hQ := (hmemP p hp).2.2
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) hQ
    simp only [normSq, Nat.cast_add, Nat.cast_pow] at hcast
    rw [Int.natAbs_sq, Int.natAbs_sq, Int.natAbs_sq, Int.natAbs_sq] at hcast
    linarith
  have htriv : Pt.card ≤ 4 * S.card := by
    have h1 : Pt.card = ∑ z ∈ Pt.image (fun p => p.1), (Pt.filter (fun p => p.1 = z)).card :=
      Finset.card_eq_sum_card_image _ _
    have himgS : Pt.image (fun p => p.1) ⊆ S := by
      intro z hz
      simp only [mem_image] at hz
      obtain ⟨p, hp, rfl⟩ := hz
      exact (hmemP p (mem_filter.mp hp).1).1
    have h2 : ∀ z ∈ S, (Pt.filter (fun p => p.1 = z)).card ≤ 4 := by
      intro z hz
      have hsub : (Pt.filter (fun p => p.1 = z)).image (fun p => p.2) ⊆
          ({z.1, -z.1} : Finset ℤ) ×ˢ ({z.2, -z.2} : Finset ℤ) := by
        intro y hy
        simp only [mem_image] at hy
        obtain ⟨p, hp, rfl⟩ := hy
        obtain ⟨hpPt, hp1⟩ := mem_filter.mp hp
        have hpP : p ∈ P := (mem_filter.mp hpPt).1
        have hxeq : p.1.1.natAbs = p.2.1.natAbs := (mem_filter.mp hpPt).2
        have hx2 : p.2.1 ^ 2 = p.1.1 ^ 2 := by
          have hsq : (p.1.1.natAbs : ℤ) ^ 2 = (p.2.1.natAbs : ℤ) ^ 2 := by rw [hxeq]
          rw [Int.natAbs_sq, Int.natAbs_sq] at hsq
          linarith
        have hy2sq : p.2.2 ^ 2 = p.1.2 ^ 2 := by nlinarith [hQz p hpP]
        have hy2 : p.2.2.natAbs = p.1.2.natAbs := by
          apply nat_of_sq_eq
          rw [Int.natAbs_sq, Int.natAbs_sq]
          exact hy2sq
        simp only [mem_product, mem_insert, mem_singleton]
        constructor
        · exact Int.natAbs_eq_natAbs_iff.mp (by rw [← hxeq, congrArg Prod.fst hp1])
        · exact Int.natAbs_eq_natAbs_iff.mp (by rw [hy2, congrArg Prod.snd hp1])
      have hinj : Set.InjOn (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2) ↑(Pt.filter (fun p => p.1 = z)) := by
        intro p hp q hq heq
        have hp1 : p.1 = z := (mem_filter.mp hp).2
        have hq1 : q.1 = z := (mem_filter.mp hq).2
        exact Prod.ext (by rw [hp1, hq1]) heq
      have hcard := Finset.card_image_of_injOn hinj
      have h1c : ({z.1, -z.1} : Finset ℤ).card ≤ 2 := by
        have := Finset.card_insert_le z.1 ({-z.1} : Finset ℤ); simpa using this
      have h2c : ({z.2, -z.2} : Finset ℤ).card ≤ 2 := by
        have := Finset.card_insert_le z.2 ({-z.2} : Finset ℤ); simpa using this
      calc (Pt.filter (fun p => p.1 = z)).card
          = ((Pt.filter (fun p => p.1 = z)).image (fun p => p.2)).card := hcard.symm
        _ ≤ (({z.1, -z.1} : Finset ℤ) ×ˢ ({z.2, -z.2} : Finset ℤ)).card := card_le_card hsub
        _ = ({z.1, -z.1} : Finset ℤ).card * ({z.2, -z.2} : Finset ℤ).card := card_product _ _
        _ ≤ 2 * 2 := Nat.mul_le_mul h1c h2c
        _ = 4 := by norm_num
    calc Pt.card = ∑ z ∈ Pt.image (fun p => p.1), (Pt.filter (fun p => p.1 = z)).card := h1
      _ ≤ ∑ z ∈ S, (Pt.filter (fun p => p.1 = z)).card :=
            Finset.sum_le_sum_of_subset_of_nonneg himgS (by intro z hz hzi; positivity)
      _ ≤ ∑ z ∈ S, 4 := Finset.sum_le_sum h2
      _ = 4 * S.card := by simp [mul_comm]
  have hnontriv : Pn.card ≤ 16 * (∑ m ∈ Finset.Icc 1 (M1 ^ 2), (Nat.divisors m).card ^ 2) := by
    let g : (ℤ × ℤ) × (ℤ × ℤ) → ℕ := fun p => ((p.1.1 - p.2.1) * (p.1.1 + p.2.1)).natAbs
    have hmaps : ∀ p ∈ Pn, g p ∈ Finset.Icc 1 (M1 ^ 2) := by
      intro p hp
      obtain ⟨hpP, hne⟩ := mem_filter.mp hp
      obtain ⟨h1S, h2S, hQ⟩ := hmemP p hpP
      have hb1 := (memS p.1).mp h1S
      have hb2 := (memS p.2).mp h2S
      have hx1 : |p.1.1| ≤ (M1 : ℤ) := abs_le.mpr ⟨hb1.1.1, hb1.1.2⟩
      have hx2 : |p.2.1| ≤ (M1 : ℤ) := abs_le.mpr ⟨hb2.1.1, hb2.1.2⟩
      have hne1 : p.1.1 ≠ p.2.1 := by intro h; exact hne (by rw [h])
      have hne2 : p.1.1 ≠ -p.2.1 := by intro h; exact hne (by rw [h, Int.natAbs_neg])
      have hgne : g p ≠ 0 := by
        intro h0
        have hprod : (p.1.1 - p.2.1) * (p.1.1 + p.2.1) = 0 := Int.natAbs_eq_zero.mp h0
        rcases mul_eq_zero.mp hprod with h | h
        · exact hne1 (by linarith)
        · exact hne2 (by linarith)
      have hgle : g p ≤ M1 ^ 2 := by
        have hsq : (p.1.1 - p.2.1) * (p.1.1 + p.2.1) = p.1.1 ^ 2 - p.2.1 ^ 2 := by ring
        simp only [g]
        rw [hsq]
        have hz1 : p.1.1 ^ 2 - p.2.1 ^ 2 ≤ (M1 : ℤ) ^ 2 := by nlinarith
        have hz2 : -(p.1.1 ^ 2 - p.2.1 ^ 2) ≤ (M1 : ℤ) ^ 2 := by nlinarith
        have hnat : ((p.1.1 ^ 2 - p.2.1 ^ 2).natAbs : ℤ) ≤ (M1 : ℤ) ^ 2 := by omega
        exact_mod_cast hnat
      rw [mem_Icc]
      exact ⟨by omega, hgle⟩
    have h1 : Pn.card = ∑ m ∈ Pn.image g, (Pn.filter (fun p => g p = m)).card :=
      Finset.card_eq_sum_card_image _ _
    have himage : Pn.image g ⊆ Finset.Icc 1 (M1 ^ 2) := by
      intro m hm
      simp only [mem_image] at hm
      obtain ⟨p, hp, rfl⟩ := hm
      exact hmaps p hp
    have h2 : Pn.card ≤ ∑ m ∈ Finset.Icc 1 (M1 ^ 2), (Pn.filter (fun p => g p = m)).card := by
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg himage (by intro m hm hmi; positivity)
    have h3 : ∀ m ∈ Finset.Icc 1 (M1 ^ 2), (Pn.filter (fun p => g p = m)).card ≤ 16 * (Nat.divisors m).card ^ 2 := by
      intro m hm
      have hmpos : 0 < m := (Finset.mem_Icc.mp hm).1
      let Fm : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := Pn.filter (fun p => g p = m)
      let X : Finset (ℤ × ℤ) := Fm.image (fun p => (p.1.1, p.2.1))
      let Y : Finset (ℤ × ℤ) := Fm.image (fun p => (p.1.2, p.2.2))
      have hX : X.card ≤ 4 * (Nat.divisors m).card := by
        have hinj : Set.InjOn (fun q : ℤ × ℤ => (q.1 - q.2, q.1 + q.2)) ↑X := by
          intro q1 hq1 q2 hq2 heq
          have hr := congrArg Prod.fst heq
          have hs := congrArg Prod.snd heq
          exact Prod.ext (by linarith) (by linarith)
        have hprop : ∀ q ∈ X.image (fun q : ℤ × ℤ => (q.1 - q.2, q.1 + q.2)), (q.1 * q.2).natAbs = m := by
          intro q hq
          simp only [mem_image] at hq
          obtain ⟨q0, hq0, rfl⟩ := hq
          simp only [X, mem_image] at hq0
          obtain ⟨p, hp, hq0eq⟩ := hq0
          have hgm : g p = m := (mem_filter.mp hp).2
          have hq01 : q0.1 = p.1.1 := (congrArg Prod.fst hq0eq).symm
          have hq02 : q0.2 = p.2.1 := (congrArg Prod.snd hq0eq).symm
          simp only [g] at hgm
          rw [hq01, hq02]
          exact hgm
        have hle := int_prod_eq_card_le m hmpos (X.image (fun q => (q.1 - q.2, q.1 + q.2))) hprop
        calc X.card = (X.image (fun q => (q.1 - q.2, q.1 + q.2))).card := (card_image_of_injOn hinj).symm
          _ ≤ 4 * (Nat.divisors m).card := hle
      have hY : Y.card ≤ 4 * (Nat.divisors m).card := by
        have hinj : Set.InjOn (fun q : ℤ × ℤ => (q.2 - q.1, q.2 + q.1)) ↑Y := by
          intro q1 hq1 q2 hq2 heq
          have hr := congrArg Prod.fst heq
          have hs := congrArg Prod.snd heq
          exact Prod.ext (by linarith) (by linarith)
        have hprop : ∀ q ∈ Y.image (fun q : ℤ × ℤ => (q.2 - q.1, q.2 + q.1)), (q.1 * q.2).natAbs = m := by
          intro q hq
          simp only [mem_image] at hq
          obtain ⟨q0, hq0, rfl⟩ := hq
          simp only [Y, mem_image] at hq0
          obtain ⟨p, hp, hq0eq⟩ := hq0
          have hgm : g p = m := (mem_filter.mp hp).2
          have hpPn : p ∈ Pn := (mem_filter.mp hp).1
          have hpP : p ∈ P := (mem_filter.mp hpPn).1
          have hq01 : q0.1 = p.1.2 := (congrArg Prod.fst hq0eq).symm
          have hq02 : q0.2 = p.2.2 := (congrArg Prod.snd hq0eq).symm
          have hQz' := hQz p hpP
          have heq : p.2.2 ^ 2 - p.1.2 ^ 2 = p.1.1 ^ 2 - p.2.1 ^ 2 := by nlinarith
          have hxprod : (p.1.1 - p.2.1) * (p.1.1 + p.2.1) = p.1.1 ^ 2 - p.2.1 ^ 2 := by ring
          have hgm' : ((p.1.1 - p.2.1) * (p.1.1 + p.2.1)).natAbs = m := hgm
          rw [hxprod] at hgm'
          rw [hq01, hq02]
          have hyprod : (p.2.2 - p.1.2) * (p.2.2 + p.1.2) = p.2.2 ^ 2 - p.1.2 ^ 2 := by ring
          rw [hyprod, heq]
          exact hgm'
        have hle := int_prod_eq_card_le m hmpos (Y.image (fun q => (q.2 - q.1, q.2 + q.1))) hprop
        calc Y.card = (Y.image (fun q => (q.2 - q.1, q.2 + q.1))).card := (card_image_of_injOn hinj).symm
          _ ≤ 4 * (Nat.divisors m).card := hle
      have hinj2 : Set.InjOn (fun p : (ℤ × ℤ) × (ℤ × ℤ) => ((p.1.1, p.2.1), (p.1.2, p.2.2))) ↑Fm := by
        intro p hp q hq heq
        have h1 : (p.1.1, p.2.1) = (q.1.1, q.2.1) := congrArg Prod.fst heq
        have h2 : (p.1.2, p.2.2) = (q.1.2, q.2.2) := congrArg Prod.snd heq
        have hx1 : p.1.1 = q.1.1 := (Prod.ext_iff.mp h1).1
        have hx3 : p.2.1 = q.2.1 := (Prod.ext_iff.mp h1).2
        have hx2 : p.1.2 = q.1.2 := (Prod.ext_iff.mp h2).1
        have hx4 : p.2.2 = q.2.2 := (Prod.ext_iff.mp h2).2
        exact Prod.ext (Prod.ext hx1 hx2) (Prod.ext hx3 hx4)
      have himg2 : Fm.image (fun p : (ℤ × ℤ) × (ℤ × ℤ) => ((p.1.1, p.2.1), (p.1.2, p.2.2))) ⊆ X ×ˢ Y := by
        intro y hy
        simp only [mem_image] at hy
        obtain ⟨p, hp, rfl⟩ := hy
        exact mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
      calc Fm.card = (Fm.image (fun p : (ℤ × ℤ) × (ℤ × ℤ) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))).card := (card_image_of_injOn hinj2).symm
        _ ≤ (X ×ˢ Y).card := card_le_card himg2
        _ = X.card * Y.card := card_product _ _
        _ ≤ (4 * (Nat.divisors m).card) * (4 * (Nat.divisors m).card) := Nat.mul_le_mul hX hY
        _ = 16 * (Nat.divisors m).card ^ 2 := by ring
    calc Pn.card ≤ ∑ m ∈ Finset.Icc 1 (M1 ^ 2), (Pn.filter (fun p => g p = m)).card := h2
      _ ≤ ∑ m ∈ Finset.Icc 1 (M1 ^ 2), 16 * (Nat.divisors m).card ^ 2 := Finset.sum_le_sum h3
      _ = 16 * ∑ m ∈ Finset.Icc 1 (M1 ^ 2), (Nat.divisors m).card ^ 2 := by rw [← Finset.mul_sum]
  calc boxEnergy (rectBox M1 M2) normSq = boxEnergy S normSq := rfl
    _ = P.card := hbox
    _ = Pt.card + Pn.card := hsplit
    _ ≤ 4 * S.card + 16 * (∑ m ∈ Finset.Icc 1 (M1 ^ 2), (Nat.divisors m).card ^ 2) := Nat.add_le_add htriv hnontriv
    _ = 4 * (rectBox M1 M2).card + 16 * (∑ m ∈ Finset.Icc 1 (M1 ^ 2), (Nat.divisors m).card ^ 2) := rfl










/-- `#(divisors m)^2` counts the pairs `(a,b)` with `lcm a b | m`. -/
theorem sum_tau_sq_eq_sum_floor_lcm (X : Nat) :
    (∑ m ∈ Finset.Icc 1 X, (Nat.divisors m).card ^ 2)
      = ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 X, X / Nat.lcm a b := by
  classical
  have hIcc : Finset.Icc 1 X = Finset.Ioc 0 X := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hterm : ∀ m ∈ Finset.Icc 1 X,
      (Nat.divisors m).card ^ 2
        = ((Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
            (fun p : Nat × Nat => Nat.lcm p.1 p.2 ∣ m)).card := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmpos : 0 < m := by omega
    have hmne : m ≠ 0 := by omega
    have hsub : Nat.divisors m ⊆ Finset.Icc 1 X := by
      intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hmpos
      have hdle : d ≤ m := Nat.le_of_dvd hmpos hdvd
      exact Finset.mem_Icc.mpr ⟨hdpos, hdle.trans (Finset.mem_Icc.mp hm).2⟩
    have hprod : (Nat.divisors m ×ˢ Nat.divisors m)
        = (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
            (fun p : Nat × Nat => Nat.lcm p.1 p.2 ∣ m) := by
      ext p
      constructor
      · intro hp
        have ha : p.1 ∈ Nat.divisors m := (Finset.mem_product.mp hp).1
        have hb : p.2 ∈ Nat.divisors m := (Finset.mem_product.mp hp).2
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨hsub ha, hsub hb⟩
        · exact Nat.lcm_dvd_iff.mpr ⟨(Nat.mem_divisors.mp ha).1, (Nat.mem_divisors.mp hb).1⟩
      · intro hp
        have hmem := Finset.mem_filter.mp hp
        have ha : p.1 ∈ Finset.Icc 1 X := (Finset.mem_product.mp hmem.1).1
        have hb : p.2 ∈ Finset.Icc 1 X := (Finset.mem_product.mp hmem.1).2
        have hdvd := Nat.lcm_dvd_iff.mp hmem.2
        exact Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨hdvd.1, hmne⟩, Nat.mem_divisors.mpr ⟨hdvd.2, hmne⟩⟩
    have hcardprod : (Nat.divisors m).card ^ 2
        = (Nat.divisors m).card * (Nat.divisors m).card := by ring
    rw [hcardprod, ← Finset.card_product, hprod]
  have hcard : ∀ m, ((Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
        (fun p : Nat × Nat => Nat.lcm p.1 p.2 ∣ m)).card
      = ∑ p ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 X,
          if Nat.lcm p.1 p.2 ∣ m then 1 else 0 := by
    intro m
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  calc (∑ m ∈ Finset.Icc 1 X, (Nat.divisors m).card ^ 2)
      = ∑ m ∈ Finset.Icc 1 X, ∑ p ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 X,
          if Nat.lcm p.1 p.2 ∣ m then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [hterm m hm, hcard m]
    _ = ∑ p ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 X,
          if Nat.lcm p.1 p.2 ∣ m then 1 else 0 := Finset.sum_comm
    _ = ∑ p ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 X, X / Nat.lcm p.1 p.2 := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, hIcc]
        exact Nat.Ioc_filter_dvd_card_eq_div X (Nat.lcm p.1 p.2)
    _ = ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 X, X / Nat.lcm a b := by
        rw [Finset.sum_product]

/-- `1/lcm(a,b)` summed over the box is at most the cube of the harmonic sum. -/
lemma harmonic_le_log_add_one (X : Nat) (hX : 1 ≤ X) :
    (∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / (k : ℝ)) ≤ Real.log (X : ℝ) + 1 := by
  have h := harmonic_le_one_add_log X
  have hcast : (harmonic X : ℝ) = ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / (k : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Rat.cast_inv, Rat.cast_natCast]
    norm_num
  rw [← hcast]
  linarith


/-- `1/lcm(a,b)` summed over the box is at most the cube of the harmonic sum. -/
theorem sum_inv_lcm_le_harmonic_cube (X : Nat) :
    (∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 X, (1 : ℝ) / (Nat.lcm a b : ℝ))
      ≤ (∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / (k : ℝ)) ^ 3 := by
  classical
  let S := Finset.Icc 1 X
  let f : Nat × Nat → Nat × (Nat × Nat) :=
    fun p => (Nat.gcd p.1 p.2, (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2))
  have hinj : Set.InjOn f ↑(S ×ˢ S) := by
    intro p hp q hq hpq
    have h1 : Nat.gcd p.1 p.2 = Nat.gcd q.1 q.2 := congrArg (fun t => t.1) hpq
    have h2 : p.1 / Nat.gcd p.1 p.2 = q.1 / Nat.gcd q.1 q.2 :=
      congrArg (fun t => t.2.1) hpq
    have h3 : p.2 / Nat.gcd p.1 p.2 = q.2 / Nat.gcd q.1 q.2 :=
      congrArg (fun t => t.2.2) hpq
    have hp1 : 0 < p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1
    have hp2 : 0 < p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
    have hd1 : Nat.gcd p.1 p.2 ∣ p.1 := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd p.1 p.2 ∣ p.2 := Nat.gcd_dvd_right _ _
    have e1 : p.1 = q.1 := by
      calc p.1 = Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) := by
              rw [Nat.mul_comm, Nat.div_mul_cancel hd1]
        _ = Nat.gcd q.1 q.2 * (q.1 / Nat.gcd q.1 q.2) := by rw [h2, h1]
        _ = q.1 := by rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left q.1 q.2)]
    have e2 : p.2 = q.2 := by
      calc p.2 = Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2) := by
              rw [Nat.mul_comm, Nat.div_mul_cancel hd2]
        _ = Nat.gcd q.1 q.2 * (q.2 / Nat.gcd q.1 q.2) := by rw [h3, h1]
        _ = q.2 := by rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right q.1 q.2)]
    exact Prod.ext e1 e2
  have hsum : (∑ p ∈ S ×ˢ S, (1 : ℝ) / (Nat.lcm p.1 p.2 : ℝ))
      = ∑ t ∈ (S ×ˢ S).image f,
          (t.1 : ℝ)⁻¹ * ((t.2.1 : ℝ)⁻¹ * (t.2.2 : ℝ)⁻¹) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro p hp
    have hp1 : 0 < p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1
    have hp2 : 0 < p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
    have hd1 : Nat.gcd p.1 p.2 ∣ p.1 := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd p.1 p.2 ∣ p.2 := Nat.gcd_dvd_right _ _
    have hg : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left _ hp1
    have hcop : Nat.Coprime (p.1 / Nat.gcd p.1 p.2) (p.2 / Nat.gcd p.1 p.2) :=
      Nat.coprime_div_gcd_div_gcd hg
    have hlcm : Nat.lcm p.1 p.2
        = Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2) := by
      have h1 : p.1 = Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) := by
        rw [Nat.mul_comm, Nat.div_mul_cancel hd1]
      have h2 : p.2 = Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2) := by
        rw [Nat.mul_comm, Nat.div_mul_cancel hd2]
      calc Nat.lcm p.1 p.2
          = Nat.lcm (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2))
              (Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2)) := by rw [← h1, ← h2]
        _ = Nat.gcd p.1 p.2 * Nat.lcm (p.1 / Nat.gcd p.1 p.2)
              (p.2 / Nat.gcd p.1 p.2) := Nat.lcm_mul_left _ _ _
        _ = Nat.gcd p.1 p.2 * ((p.1 / Nat.gcd p.1 p.2) *
              (p.2 / Nat.gcd p.1 p.2)) := by rw [hcop.lcm_eq_mul]
        _ = Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) *
              (p.2 / Nat.gcd p.1 p.2) := by ring
    rw [hlcm]
    dsimp [f]
    push_cast
    field_simp
  have hsub : (S ×ˢ S).image f ⊆ S ×ˢ (S ×ˢ S) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    have hpa : p.1 ∈ S := (Finset.mem_product.mp hp).1
    have hpb : p.2 ∈ S := (Finset.mem_product.mp hp).2
    have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hpa).1
    have hp1x : p.1 ≤ X := (Finset.mem_Icc.mp hpa).2
    have hp2 : 1 ≤ p.2 := (Finset.mem_Icc.mp hpb).1
    have hp2x : p.2 ≤ X := (Finset.mem_Icc.mp hpb).2
    have hg : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left _ (by omega)
    have hgle : Nat.gcd p.1 p.2 ≤ X :=
      (Nat.gcd_le_left _ (by omega)).trans hp1x
    have h1 : 0 < p.1 / Nat.gcd p.1 p.2 :=
      Nat.div_pos (Nat.gcd_le_left _ (by omega)) hg
    have h1x : p.1 / Nat.gcd p.1 p.2 ≤ X := (Nat.div_le_self _ _).trans hp1x
    have h2 : 0 < p.2 / Nat.gcd p.1 p.2 :=
      Nat.div_pos (Nat.gcd_le_right _ (by omega)) hg
    have h2x : p.2 / Nat.gcd p.1 p.2 ≤ X := (Nat.div_le_self _ _).trans hp2x
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hg, hgle⟩,
       Finset.mem_product.mpr
         ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt h1, h1x⟩,
          Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt h2, h2x⟩⟩⟩
  have hle : (∑ t ∈ (S ×ˢ S).image f,
        (t.1 : ℝ)⁻¹ * ((t.2.1 : ℝ)⁻¹ * (t.2.2 : ℝ)⁻¹))
      ≤ ∑ t ∈ S ×ˢ (S ×ˢ S),
          (t.1 : ℝ)⁻¹ * ((t.2.1 : ℝ)⁻¹ * (t.2.2 : ℝ)⁻¹) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro t ht hnot
    positivity
  have hfac : (∑ t ∈ S ×ˢ (S ×ˢ S),
        (t.1 : ℝ)⁻¹ * ((t.2.1 : ℝ)⁻¹ * (t.2.2 : ℝ)⁻¹))
      = (∑ k ∈ S, (k : ℝ)⁻¹) ^ 3 := by
    simp only [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul, pow_three]
  have hstart : (∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 X,
        (1 : ℝ) / (Nat.lcm a b : ℝ))
      = ∑ p ∈ S ×ˢ S, (1 : ℝ) / (Nat.lcm p.1 p.2 : ℝ) := by
    rw [Finset.sum_product]
  calc (∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 X, (1 : ℝ) / (Nat.lcm a b : ℝ))
      = ∑ p ∈ S ×ˢ S, (1 : ℝ) / (Nat.lcm p.1 p.2 : ℝ) := hstart
    _ = ∑ t ∈ (S ×ˢ S).image f,
          (t.1 : ℝ)⁻¹ * ((t.2.1 : ℝ)⁻¹ * (t.2.2 : ℝ)⁻¹) := hsum
    _ ≤ ∑ t ∈ S ×ˢ (S ×ˢ S),
          (t.1 : ℝ)⁻¹ * ((t.2.1 : ℝ)⁻¹ * (t.2.2 : ℝ)⁻¹) := hle
    _ = (∑ k ∈ S, (k : ℝ)⁻¹) ^ 3 := hfac
    _ = (∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / (k : ℝ)) ^ 3 := by simp [S]

/-- Main: `sum_{m<=X} tau(m)^2 <= X (log X + 1)^3`. -/
theorem sum_tau_sq_le_log_cube (X : Nat) (hX : 1 ≤ X) :
    (∑ m ∈ Finset.Icc 1 X, ((Nat.divisors m).card ^ 2 : ℝ))
      ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 3 := by
  have h1 := sum_tau_sq_eq_sum_floor_lcm X
  have h1r : (∑ m ∈ Finset.Icc 1 X, ((Nat.divisors m).card ^ 2 : ℝ))
      = ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 X,
          ((X / Nat.lcm a b : Nat) : ℝ) := by
    have hcast := congrArg (fun n : Nat => (n : ℝ)) h1
    push_cast at hcast
    simpa using hcast
  have h2 : (∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 X,
        ((X / Nat.lcm a b : Nat) : ℝ))
      ≤ (X : ℝ) * ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 X,
          (1 : ℝ) / (Nat.lcm a b : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b hb
    calc ((X / Nat.lcm a b : Nat) : ℝ)
        ≤ (X : ℝ) / (Nat.lcm a b : ℝ) := Nat.cast_div_le
      _ = (X : ℝ) * ((1 : ℝ) / (Nat.lcm a b : ℝ)) := by ring
  have h3 := sum_inv_lcm_le_harmonic_cube X
  have h4 := harmonic_le_log_add_one X hX
  have h4' : (∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / (k : ℝ)) ^ 3
      ≤ (Real.log (X : ℝ) + 1) ^ 3 := by
    apply pow_le_pow_left₀ (by positivity) h4
  calc (∑ m ∈ Finset.Icc 1 X, ((Nat.divisors m).card ^ 2 : ℝ))
      = ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 X,
          ((X / Nat.lcm a b : Nat) : ℝ) := h1r
    _ ≤ (X : ℝ) * ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 X,
          (1 : ℝ) / (Nat.lcm a b : ℝ) := h2
    _ ≤ (X : ℝ) * (∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / (k : ℝ)) ^ 3 := by
        apply mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 3 := by
        apply mul_le_mul_of_nonneg_left h4' (by positivity)



/-- The set of squared cross-distances of `A` and `B`. -/
def crossDistancesSq (A B : Finset (ℤ × ℤ)) : Finset ℕ :=
  (A ×ˢ B).image (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
    normSq (p.1.1 - p.2.1, p.1.2 - p.2.2))

lemma rectBox_card (M1 M2 : ℕ) :
    (rectBox M1 M2).card = (2 * M1 + 1) * (2 * M2 + 1) := by
  rw [rectBox, Finset.card_product, Int.card_Icc, Int.card_Icc]
  have h1 : ((M1 : ℤ) + 1 - -(M1 : ℤ)).toNat = 2 * M1 + 1 := by
    rw [show (M1 : ℤ) + 1 - -(M1 : ℤ) = ((2 * M1 + 1 : ℕ) : ℤ) by
      push_cast; ring]
    exact Int.toNat_natCast (2 * M1 + 1)
  have h2 : ((M2 : ℤ) + 1 - -(M2 : ℤ)).toNat = 2 * M2 + 1 := by
    rw [show (M2 : ℤ) + 1 - -(M2 : ℤ) = ((2 * M2 + 1 : ℕ) : ℤ) by
      push_cast; ring]
    exact Int.toNat_natCast (2 * M2 + 1)
  rw [h1, h2]

theorem thin_rectangle_distinct_distances_unconditional
    (M1 M2 : ℕ) (hM1 : 1 ≤ M1) (hM2 : 1 ≤ M2)
    (hthin : (M2 : ℝ) ≥
      16 * (M1 : ℝ) * (Real.log (((2 * M1) ^ 2 : ℕ) : ℝ) + 1) ^ 3)
    (A B : Finset (ℤ × ℤ)) (hA : A ⊆ rectBox M1 M2) (hB : B ⊆ rectBox M1 M2)
    (hAn : A.Nonempty) (hBn : B.Nonempty) :
    ((max A.card B.card : ℝ)) ^ 2
      ≤ 17 * ((rectBox M1 M2).card : ℝ) * ((crossDistancesSq A B).card : ℝ) := by
  classical
  have hsub : ∀ a ∈ A, ∀ b ∈ B,
      (a.1 - b.1, a.2 - b.2) ∈ rectBox (2 * M1) (2 * M2) := by
    intro a ha b hb
    have ha' := (mem_rectBox_iff M1 M2 a).mp (hA ha)
    have hb' := (mem_rectBox_iff M1 M2 b).mp (hB hb)
    have ha1 : -(M1 : ℤ) ≤ a.1 := ha'.1.1
    have ha2 : a.1 ≤ (M1 : ℤ) := ha'.1.2
    have ha3 : -(M2 : ℤ) ≤ a.2 := ha'.2.1
    have ha4 : a.2 ≤ (M2 : ℤ) := ha'.2.2
    have hb1 : -(M1 : ℤ) ≤ b.1 := hb'.1.1
    have hb2 : b.1 ≤ (M1 : ℤ) := hb'.1.2
    have hb3 : -(M2 : ℤ) ≤ b.2 := hb'.2.1
    have hb4 : b.2 ≤ (M2 : ℤ) := hb'.2.2
    rw [mem_rectBox_iff]
    constructor
    · constructor <;> omega
    · constructor <;> omega
  have hCS := distinct_distances_mul_box_energy_ge A B (rectBox (2 * M1) (2 * M2)) hsub normSq
  have hCSr : ((A.card : ℝ) * (B.card : ℝ)) ^ 2
      ≤ ((crossDistancesSq A B).card : ℝ)
        * (boxEnergy (rectBox (2 * M1) (2 * M2)) normSq : ℝ)
        * ((min A.card B.card : ℝ)) ^ 2 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hCS
    push_cast at h
    simp only [crossDistancesSq, boxEnergy]
    push_cast
    linarith
  have hApos : 0 < A.card := Finset.card_pos.mpr hAn
  have hBpos : 0 < B.card := Finset.card_pos.mpr hBn
  have hmin_pos : (0 : ℝ) < min (A.card : ℝ) (B.card : ℝ) :=
    lt_min (by exact_mod_cast hApos) (by exact_mod_cast hBpos)
  have hprod : (A.card : ℝ) * (B.card : ℝ)
      = min (A.card : ℝ) (B.card : ℝ) * max (A.card : ℝ) (B.card : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) (min_mul_max A.card B.card).symm
    push_cast at h
    exact h
  rw [hprod, mul_pow] at hCSr
  have hmax : max (A.card : ℝ) (B.card : ℝ) ^ 2
      ≤ ((crossDistancesSq A B).card : ℝ)
        * (boxEnergy (rectBox (2 * M1) (2 * M2)) normSq : ℝ) := by
    have hsq : (0 : ℝ) < min (A.card : ℝ) (B.card : ℝ) ^ 2 :=
      sq_pos_of_pos hmin_pos
    nlinarith
  have hE1 := rect_box_energy_le_divisor_sq_sum (2 * M1) (2 * M2)
  have hX : 1 ≤ (2 * M1) ^ 2 := by nlinarith [hM1]
  have hS := sum_tau_sq_le_log_cube ((2 * M1) ^ 2) hX
  have hE1r : (boxEnergy (rectBox (2 * M1) (2 * M2)) normSq : ℝ)
      ≤ 4 * ((rectBox (2 * M1) (2 * M2)).card : ℝ)
        + 16 * (∑ m ∈ Finset.Icc 1 ((2 * M1) ^ 2),
            ((Nat.divisors m).card ^ 2 : ℝ)) := by
    exact_mod_cast hE1
  have hc1 : ((rectBox (2 * M1) (2 * M2)).card : ℝ)
      = (4 * (M1 : ℝ) + 1) * (4 * (M2 : ℝ) + 1) := by
    rw [rectBox_card]
    push_cast
    ring
  have hc2 : ((rectBox M1 M2).card : ℝ)
      = (2 * (M1 : ℝ) + 1) * (2 * (M2 : ℝ) + 1) := by
    rw [rectBox_card]
    push_cast
    ring
  set L : ℝ := (Real.log (((2 * M1) ^ 2 : ℕ) : ℝ) + 1) ^ 3 with hL
  have hM1r : (0 : ℝ) ≤ (M1 : ℝ) := by positivity
  have hM2r : (0 : ℝ) ≤ (M2 : ℝ) := by positivity
  have hSr : (∑ m ∈ Finset.Icc 1 ((2 * M1) ^ 2),
        ((Nat.divisors m).card ^ 2 : ℝ))
      ≤ (((2 * M1) ^ 2 : ℕ) : ℝ) * L := by
    rw [hL]
    exact hS
  have hSr16 : 16 * (∑ m ∈ Finset.Icc 1 ((2 * M1) ^ 2),
        ((Nat.divisors m).card ^ 2 : ℝ))
      ≤ 16 * ((((2 * M1) ^ 2 : ℕ) : ℝ) * L) := by
    have h := mul_le_mul_of_nonneg_left hSr (by positivity : (0 : ℝ) ≤ 16)
    nlinarith [h]
  have h_div_bound : 16 * (((2 * M1) ^ 2 : ℕ) : ℝ) * L
      ≤ 4 * (M1 : ℝ) * (M2 : ℝ) := by
    have hcast : (((2 * M1) ^ 2 : ℕ) : ℝ) = 4 * (M1 : ℝ) ^ 2 := by
      push_cast; ring
    rw [hcast]
    nlinarith [hthin, hL]
  have h_4mm : 4 * (M1 : ℝ) * (M2 : ℝ)
      ≤ (2 * (M1 : ℝ) + 1) * (2 * (M2 : ℝ) + 1) := by nlinarith
  have h_box4 : 4 * ((4 * (M1 : ℝ) + 1) * (4 * (M2 : ℝ) + 1))
      ≤ 16 * ((2 * (M1 : ℝ) + 1) * (2 * (M2 : ℝ) + 1)) := by nlinarith
  have hE : (boxEnergy (rectBox (2 * M1) (2 * M2)) normSq : ℝ)
      ≤ 17 * ((rectBox M1 M2).card : ℝ) := by
    rw [hc1] at hE1r
    rw [hc2]
    linarith [hE1r, hSr16, h_div_bound, h_4mm, h_box4]
  have hK : 0 ≤ ((crossDistancesSq A B).card : ℝ) := by positivity
  nlinarith [hmax, hE, hK]

theorem thin_rectangle_positive_density_linear
    (M1 M2 : ℕ) (hM1 : 1 ≤ M1) (hM2 : 1 ≤ M2)
    (hthin : (M2 : ℝ) ≥
      16 * (M1 : ℝ) * (Real.log (((2 * M1) ^ 2 : ℕ) : ℝ) + 1) ^ 3)
    (A B : Finset (ℤ × ℤ)) (hA : A ⊆ rectBox M1 M2) (hB : B ⊆ rectBox M1 M2)
    (hAn : A.Nonempty) (hBn : B.Nonempty)
    (alpha : ℝ) (halpha : 0 < alpha)
    (hAcard : (A.card : ℝ) ≥ alpha * ((rectBox M1 M2).card : ℝ)) :
    ((crossDistancesSq A B).card : ℝ) ≥ (alpha / 17) * (A.card : ℝ) := by
  have hmain := thin_rectangle_distinct_distances_unconditional M1 M2 hM1 hM2 hthin
    A B hA hB hAn hBn
  have hmaxA : (A.card : ℝ) ≤ (max A.card B.card : ℝ) := by exact_mod_cast le_max_left _ _
  have hR : 0 < ((rectBox M1 M2).card : ℝ) := by
    rw [rectBox_card]
    positivity
  have hsq : ((max A.card B.card : ℝ)) ^ 2
      ≥ (alpha * ((rectBox M1 M2).card : ℝ)) * (A.card : ℝ) := by
    nlinarith [hmaxA, hAcard, halpha, hR]
  nlinarith [hmain, hsq, hR, halpha]

end OMA.Erdos661
