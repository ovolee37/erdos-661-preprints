import Mathlib

set_option maxHeartbeats 6000000

namespace OMA.Erdos661

open Finset

/-- Axis-aligned integer rectangle `[-M1,M1] x [-M2,M2]`. -/
noncomputable def rectBox (M1 M2 : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(M1 : ℤ)) (M1 : ℤ) ×ˢ Finset.Icc (-(M2 : ℤ)) (M2 : ℤ)

/-- General positive definite integral binary quadratic form. -/
def genForm (a b c : ℤ) (z : ℤ × ℤ) : ℤ :=
  a * z.1 ^ 2 + b * z.1 * z.2 + c * z.2 ^ 2

/-- Sum of squared fiber sizes of an integer-valued `f` on `s`. -/
def boxEnergy (s : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℤ) : ℕ :=
  ∑ t ∈ s.image f, (s.filter (fun z => f z = t)).card ^ 2

/-- The set of cross distances of `A` and `B` under `Q`. -/
def crossDistancesQ (Q : ℤ × ℤ → ℤ) (A B : Finset (ℤ × ℤ)) : Finset ℤ :=
  (A ×ˢ B).image (fun p : (ℤ × ℤ) × (ℤ × ℤ) => Q (p.1.1 - p.2.1, p.1.2 - p.2.2))

/-- 1. Collision Cauchy-Schwarz bridge for an arbitrary integer metric `Q`. -/
theorem distinct_distances_mul_box_energy_ge
    (A B DiffBox : Finset (ℤ × ℤ))
    (hsub : ∀ a ∈ A, ∀ b ∈ B, (a.1 - b.1, a.2 - b.2) ∈ DiffBox)
    (Q : ℤ × ℤ → ℤ) :
    (A.card * B.card) ^ 2 ≤
      ((A ×ˢ B).image (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
        Q (p.1.1 - p.2.1, p.1.2 - p.2.2))).card *
      (∑ t ∈ DiffBox.image Q, (DiffBox.filter (fun z => Q z = t)).card ^ 2) *
      (min A.card B.card) ^ 2 := by
  classical
  let F : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := A ×ˢ B
  let d : (ℤ × ℤ) × (ℤ × ℤ) → ℤ × ℤ := fun p => (p.1.1 - p.2.1, p.1.2 - p.2.2)
  let g : (ℤ × ℤ) × (ℤ × ℤ) → ℤ := fun p => Q (d p)
  let I : Finset ℤ := F.image g
  let m : ℕ := min A.card B.card
  let r : ℤ → ℕ := fun t => (DiffBox.filter (fun z => Q z = t)).card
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

/-- Completion of the square in the long variable `y`. -/
theorem quad_completion (a b c x y : ℤ) :
    4 * c * (a * x ^ 2 + b * x * y + c * y ^ 2)
      = (2 * c * y + b * x) ^ 2 + (4 * a * c - b ^ 2) * x ^ 2 := by
  ring

/-- Step 1: boxEnergy is the number of equal-value pairs. -/
theorem boxEnergy_eq_card_pairs (B : Finset (ℤ × ℤ)) (Q : ℤ × ℤ → ℤ) :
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

/-- Multiplicativity bound for divisor counts. -/
theorem card_divisors_mul_le (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    (Nat.divisors (d * m)).card ≤ (Nat.divisors d).card * (Nat.divisors m).card := by
  classical
  have hsub : Nat.divisors (d * m) ⊆
      ((Nat.divisors d) ×ˢ (Nat.divisors m)).image (fun p : ℕ × ℕ => p.1 * p.2) := by
    intro k hk
    have hkd : k ∣ d * m := Nat.dvd_of_mem_divisors hk
    have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkd (Nat.mul_pos hd hm)
    let g : ℕ := Nat.gcd k d
    have hgpos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left k d) hkpos
    have hgd : g ∣ d := Nat.gcd_dvd_right k d
    have hgk : g ∣ k := Nat.gcd_dvd_left k d
    have hkg : g * (k / g) = k := Nat.mul_div_cancel' hgk
    have hdg : g * (d / g) = d := Nat.mul_div_cancel' hgd
    have hdiv : k / g ∣ m := by
      have hmul : g * (k / g) ∣ g * (d / g) * m := by
        rw [hkg, hdg]
        exact hkd
      have h1 : k / g ∣ (d / g) * m :=
        Nat.dvd_of_mul_dvd_mul_left hgpos (by simpa [mul_assoc] using hmul)
      exact (Nat.coprime_div_gcd_div_gcd hgpos).dvd_of_dvd_mul_left h1
    refine mem_image.mpr ⟨(g, k / g), ?_, hkg⟩
    simp only [mem_product, Nat.mem_divisors]
    exact ⟨⟨hgd, by omega⟩, ⟨hdiv, by omega⟩⟩
  calc (Nat.divisors (d * m)).card
      ≤ (((Nat.divisors d) ×ˢ (Nat.divisors m)).image (fun p : ℕ × ℕ => p.1 * p.2)).card :=
        card_le_card hsub
    _ ≤ ((Nat.divisors d) ×ˢ (Nat.divisors m)).card := card_image_le
    _ = (Nat.divisors d).card * (Nat.divisors m).card := card_product _ _

/-- Coordinate bounds inside `rectBox`. -/
lemma mem_rectBox_iff (M1 M2 : ℕ) (z : ℤ × ℤ) :
    z ∈ rectBox M1 M2 ↔
      (-(M1 : ℤ) ≤ z.1 ∧ z.1 ≤ (M1 : ℤ)) ∧ (-(M2 : ℤ) ≤ z.2 ∧ z.2 ≤ (M2 : ℤ)) := by
  simp [rectBox, Finset.mem_product, Finset.mem_Icc]

/-- Lemma 2: at most four trivial partners of `z1` (same `|x|`) for any
positive definite form with `c > 0`. -/
theorem general_form_trivial_collisions_le (a b c : ℤ) (hc : 0 < c)
    (M1 M2 : ℕ) (z1 : ℤ × ℤ) :
    ((rectBox M1 M2).filter
      (fun z2 => z2.1.natAbs = z1.1.natAbs ∧ genForm a b c z2 = genForm a b c z1)).card ≤ 4 := by
  classical
  let S : Finset (ℤ × ℤ) :=
    (rectBox M1 M2).filter
      (fun z2 => z2.1.natAbs = z1.1.natAbs ∧ genForm a b c z2 = genForm a b c z1)
  have hsub : S.image (fun z2 => (z2.1, 2 * c * z2.2 + b * z2.1)) ⊆
      ({z1.1, -z1.1} : Finset ℤ) ×ˢ
        ({2 * c * z1.2 + b * z1.1, -(2 * c * z1.2 + b * z1.1)} : Finset ℤ) := by
    intro w hw
    simp only [mem_image] at hw
    obtain ⟨z2, hz2, rfl⟩ := hw
    have hz2' : z2 ∈ S := hz2
    obtain ⟨-, hxabs, hQeq⟩ := mem_filter.mp hz2'
    have hx2 : z2.1 ^ 2 = z1.1 ^ 2 := by
      have hsq : (z2.1.natAbs : ℤ) ^ 2 = (z1.1.natAbs : ℤ) ^ 2 := by rw [hxabs]
      rw [Int.natAbs_sq, Int.natAbs_sq] at hsq
      linarith
    have hv2 : (2 * c * z2.2 + b * z2.1) ^ 2 = (2 * c * z1.2 + b * z1.1) ^ 2 := by
      have h1 := quad_completion a b c z1.1 z1.2
      have h2 := quad_completion a b c z2.1 z2.2
      have hQ' : a * z2.1 ^ 2 + b * z2.1 * z2.2 + c * z2.2 ^ 2
          = a * z1.1 ^ 2 + b * z1.1 * z1.2 + c * z1.2 ^ 2 := by
        simpa only [genForm] using hQeq
      have h4 : 4 * c * (a * z2.1 ^ 2 + b * z2.1 * z2.2 + c * z2.2 ^ 2)
          = 4 * c * (a * z1.1 ^ 2 + b * z1.1 * z1.2 + c * z1.2 ^ 2) := by
        rw [hQ']
      rw [h1] at h4
      rw [h2] at h4
      rw [hx2] at h4
      linarith
    have hx_eq : z2.1 = z1.1 ∨ z2.1 = -z1.1 := Int.natAbs_eq_natAbs_iff.mp hxabs
    have hv_eq : 2 * c * z2.2 + b * z2.1 = 2 * c * z1.2 + b * z1.1
        ∨ 2 * c * z2.2 + b * z2.1 = -(2 * c * z1.2 + b * z1.1) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp hv2
    simp only [mem_product, mem_insert, mem_singleton]
    exact ⟨hx_eq, hv_eq⟩
  have hinj : Set.InjOn (fun z2 : ℤ × ℤ => (z2.1, 2 * c * z2.2 + b * z2.1)) ↑S := by
    intro z2 hz2 z3 hz3 heq
    have heq' : (z2.1, 2 * c * z2.2 + b * z2.1) = (z3.1, 2 * c * z3.2 + b * z3.1) := heq
    have hx : z2.1 = z3.1 := (Prod.ext_iff.mp heq').1
    have hv : 2 * c * z2.2 + b * z2.1 = 2 * c * z3.2 + b * z3.1 := (Prod.ext_iff.mp heq').2
    have h2c : (2 * c : ℤ) ≠ 0 := by omega
    have hy : z2.2 = z3.2 := by
      have hmul : (2 * c) * z2.2 = (2 * c) * z3.2 := by
        rw [hx] at hv
        linarith
      exact mul_left_cancel₀ h2c hmul
    exact Prod.ext hx hy
  have h1c : ({z1.1, -z1.1} : Finset ℤ).card ≤ 2 := by
    have := Finset.card_insert_le z1.1 ({-z1.1} : Finset ℤ)
    simpa using this
  have h2c : ({2 * c * z1.2 + b * z1.1, -(2 * c * z1.2 + b * z1.1)} : Finset ℤ).card ≤ 2 := by
    have := Finset.card_insert_le (2 * c * z1.2 + b * z1.1)
      ({-(2 * c * z1.2 + b * z1.1)} : Finset ℤ)
    simpa using this
  calc S.card = (S.image (fun z2 => (z2.1, 2 * c * z2.2 + b * z2.1))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (({z1.1, -z1.1} : Finset ℤ) ×ˢ
          ({2 * c * z1.2 + b * z1.1, -(2 * c * z1.2 + b * z1.1)} : Finset ℤ)).card :=
        card_le_card hsub
    _ = ({z1.1, -z1.1} : Finset ℤ).card *
          ({2 * c * z1.2 + b * z1.1, -(2 * c * z1.2 + b * z1.1)} : Finset ℤ).card :=
        card_product _ _
    _ ≤ 2 * 2 := Nat.mul_le_mul h1c h2c
    _ = 4 := by norm_num


/-- Lemma 3: at most `4 * tau(m)` signed factor pairs with `|u*v| = m`. -/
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

/-- Theorem: general positive definite integral form rectangle box-energy bound. -/
theorem general_form_box_energy_le_divisor_sq_sum
    (a b c : ℤ) (M1 M2 : ℕ) (hc : 0 < c) (hD : 0 < 4 * a * c - b ^ 2) :
    boxEnergy (rectBox M1 M2) (genForm a b c)
      ≤ 4 * (rectBox M1 M2).card +
        16 * (Nat.divisors (4 * a * c - b ^ 2).toNat).card *
          (∑ m ∈ Finset.Icc 1 (M1 ^ 2), (Nat.divisors m).card ^ 2) := by
  classical
  let D : ℕ := (4 * a * c - b ^ 2).toNat
  have hDz : (D : ℤ) = 4 * a * c - b ^ 2 := Int.toNat_of_nonneg (le_of_lt hD)
  have hDpos : 0 < D := by
    have h : (0 : ℤ) < (D : ℤ) := by rw [hDz]; exact hD
    omega
  let S : Finset (ℤ × ℤ) := rectBox M1 M2
  let Q : ℤ × ℤ → ℤ := genForm a b c
  let P : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (S ×ˢ S).filter (fun p => Q p.1 = Q p.2)
  have hbox : boxEnergy S Q = P.card := boxEnergy_eq_card_pairs S Q
  let Pt : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := P.filter (fun p => p.1.1.natAbs = p.2.1.natAbs)
  let Pn : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := P.filter (fun p => p.1.1.natAbs ≠ p.2.1.natAbs)
  have hsplit : P.card = Pt.card + Pn.card := by
    have h := Finset.card_filter_add_card_filter_not (s := P)
      (p := fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.1.natAbs = p.2.1.natAbs)
    simpa [Pt, Pn] using h.symm
  have memS : ∀ z, z ∈ S ↔
      (-(M1 : ℤ) ≤ z.1 ∧ z.1 ≤ (M1 : ℤ)) ∧ (-(M2 : ℤ) ≤ z.2 ∧ z.2 ≤ (M2 : ℤ)) := by
    intro z; simpa [S] using mem_rectBox_iff M1 M2 z
  have hmemP : ∀ p ∈ P, p.1 ∈ S ∧ p.2 ∈ S ∧ Q p.1 = Q p.2 := by
    intro p hp
    simp only [P, mem_filter, mem_product] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hcomp : ∀ p ∈ P, (2 * c * p.1.2 + b * p.1.1) ^ 2 + (D : ℤ) * p.1.1 ^ 2
      = (2 * c * p.2.2 + b * p.2.1) ^ 2 + (D : ℤ) * p.2.1 ^ 2 := by
    intro p hp
    have hQ := (hmemP p hp).2.2
    have hQ' : a * p.1.1 ^ 2 + b * p.1.1 * p.1.2 + c * p.1.2 ^ 2
        = a * p.2.1 ^ 2 + b * p.2.1 * p.2.2 + c * p.2.2 ^ 2 := by
      simpa only [Q, genForm] using hQ
    have h1 := quad_completion a b c p.1.1 p.1.2
    have h2 := quad_completion a b c p.2.1 p.2.2
    rw [← hDz] at h1 h2
    have h4 : 4 * c * (a * p.1.1 ^ 2 + b * p.1.1 * p.1.2 + c * p.1.2 ^ 2)
        = 4 * c * (a * p.2.1 ^ 2 + b * p.2.1 * p.2.2 + c * p.2.2 ^ 2) := by
      rw [hQ']
    rw [h1] at h4
    rw [h2] at h4
    exact h4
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
      have himg : (Pt.filter (fun p => p.1 = z)).image (fun p => p.2) ⊆
          (rectBox M1 M2).filter
            (fun z2 => z2.1.natAbs = z.1.natAbs ∧ genForm a b c z2 = genForm a b c z) := by
        intro y hy
        simp only [mem_image] at hy
        obtain ⟨p, hp, rfl⟩ := hy
        obtain ⟨hpPt, hp1⟩ := mem_filter.mp hp
        have hpP : p ∈ P := (mem_filter.mp hpPt).1
        have hxabs : p.1.1.natAbs = p.2.1.natAbs := (mem_filter.mp hpPt).2
        obtain ⟨-, h2S, hQ⟩ := hmemP p hpP
        refine mem_filter.mpr ⟨h2S, ?_, ?_⟩
        · rw [← hxabs, congrArg Prod.fst hp1]
        · rw [← hp1]
          simpa only [Q] using hQ.symm
      have hinj : Set.InjOn (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2) ↑(Pt.filter (fun p => p.1 = z)) := by
        intro p hp q hq heq
        have hp1 : p.1 = z := (mem_filter.mp hp).2
        have hq1 : q.1 = z := (mem_filter.mp hq).2
        exact Prod.ext (by rw [hp1, hq1]) heq
      calc (Pt.filter (fun p => p.1 = z)).card
          = ((Pt.filter (fun p => p.1 = z)).image (fun p => p.2)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((rectBox M1 M2).filter
              (fun z2 => z2.1.natAbs = z.1.natAbs ∧ genForm a b c z2 = genForm a b c z)).card :=
            card_le_card himg
        _ ≤ 4 := general_form_trivial_collisions_le a b c hc M1 M2 z
    calc Pt.card = ∑ z ∈ Pt.image (fun p => p.1), (Pt.filter (fun p => p.1 = z)).card := h1
      _ ≤ ∑ z ∈ S, (Pt.filter (fun p => p.1 = z)).card :=
            Finset.sum_le_sum_of_subset_of_nonneg himgS (by intro z hz hzi; positivity)
      _ ≤ ∑ z ∈ S, 4 := Finset.sum_le_sum h2
      _ = 4 * S.card := by simp [mul_comm]
  have hnontriv : Pn.card ≤ 16 * (Nat.divisors D).card *
      (∑ m ∈ Finset.Icc 1 (M1 ^ 2), (Nat.divisors m).card ^ 2) := by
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
    have h3 : ∀ m ∈ Finset.Icc 1 (M1 ^ 2), (Pn.filter (fun p => g p = m)).card ≤
        16 * (Nat.divisors D).card * (Nat.divisors m).card ^ 2 := by
      intro m hm
      have hmpos : 0 < m := (Finset.mem_Icc.mp hm).1
      let Fm : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := Pn.filter (fun p => g p = m)
      let X : Finset (ℤ × ℤ) := Fm.image (fun p => (p.1.1, p.2.1))
      let Y : Finset (ℤ × ℤ) :=
        Fm.image (fun p => (2 * c * p.1.2 + b * p.1.1, 2 * c * p.2.2 + b * p.2.1))
      have hX : X.card ≤ 4 * (Nat.divisors m).card := by
        have hinj : Set.InjOn (fun q : ℤ × ℤ => (q.1 - q.2, q.1 + q.2)) ↑X := by
          intro q1 hq1 q2 hq2 heq
          have heq' : (q1.1 - q1.2, q1.1 + q1.2) = (q2.1 - q2.2, q2.1 + q2.2) := heq
          have hr := (Prod.ext_iff.mp heq').1
          have hs := (Prod.ext_iff.mp heq').2
          exact Prod.ext (by linarith) (by linarith)
        have hprop : ∀ q ∈ X.image (fun q : ℤ × ℤ => (q.1 - q.2, q.1 + q.2)),
            (q.1 * q.2).natAbs = m := by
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
        have hle := int_prod_eq_card_le m hmpos
          (X.image (fun q => (q.1 - q.2, q.1 + q.2))) hprop
        calc X.card = (X.image (fun q => (q.1 - q.2, q.1 + q.2))).card :=
              (card_image_of_injOn hinj).symm
          _ ≤ 4 * (Nat.divisors m).card := hle
      have hY : Y.card ≤ 4 * (Nat.divisors (D * m)).card := by
        have hinj : Set.InjOn (fun q : ℤ × ℤ => (q.2 - q.1, q.2 + q.1)) ↑Y := by
          intro q1 hq1 q2 hq2 heq
          have heq' : (q1.2 - q1.1, q1.2 + q1.1) = (q2.2 - q2.1, q2.2 + q2.1) := heq
          have hr := (Prod.ext_iff.mp heq').1
          have hs := (Prod.ext_iff.mp heq').2
          exact Prod.ext (by linarith) (by linarith)
        have hprop : ∀ q ∈ Y.image (fun q : ℤ × ℤ => (q.2 - q.1, q.2 + q.1)),
            (q.1 * q.2).natAbs = D * m := by
          intro q hq
          simp only [mem_image] at hq
          obtain ⟨q0, hq0, rfl⟩ := hq
          simp only [Y, mem_image] at hq0
          obtain ⟨p, hp, hq0eq⟩ := hq0
          have hq01 : q0.1 = 2 * c * p.1.2 + b * p.1.1 := (congrArg Prod.fst hq0eq).symm
          have hq02 : q0.2 = 2 * c * p.2.2 + b * p.2.1 := (congrArg Prod.snd hq0eq).symm
          have hgm : g p = m := (mem_filter.mp hp).2
          have hpPn : p ∈ Pn := (mem_filter.mp hp).1
          have hpP : p ∈ P := (mem_filter.mp hpPn).1
          have hcomp' := hcomp p hpP
          rw [hq01, hq02]
          have hdiff : ((2 * c * p.2.2 + b * p.2.1) - (2 * c * p.1.2 + b * p.1.1)) *
              ((2 * c * p.2.2 + b * p.2.1) + (2 * c * p.1.2 + b * p.1.1))
              = (2 * c * p.2.2 + b * p.2.1) ^ 2 - (2 * c * p.1.2 + b * p.1.1) ^ 2 := by ring
          have hval : (2 * c * p.2.2 + b * p.2.1) ^ 2 - (2 * c * p.1.2 + b * p.1.1) ^ 2
              = (D : ℤ) * (p.1.1 ^ 2 - p.2.1 ^ 2) := by linarith [hcomp']
          have hgprod : (p.1.1 - p.2.1) * (p.1.1 + p.2.1) = p.1.1 ^ 2 - p.2.1 ^ 2 := by ring
          have hgm' : (p.1.1 ^ 2 - p.2.1 ^ 2).natAbs = m := by
            have := hgm
            simpa only [g, hgprod] using this
          rw [hdiff, hval, Int.natAbs_mul]
          have hDabs : ((D : ℤ)).natAbs = D := by simp
          rw [hDabs, hgm']
        have hle := int_prod_eq_card_le (D * m) (Nat.mul_pos hDpos hmpos)
          (Y.image (fun q => (q.2 - q.1, q.2 + q.1))) hprop
        calc Y.card = (Y.image (fun q => (q.2 - q.1, q.2 + q.1))).card :=
              (card_image_of_injOn hinj).symm
          _ ≤ 4 * (Nat.divisors (D * m)).card := hle
      have hY' : Y.card ≤ 4 * (Nat.divisors D).card * (Nat.divisors m).card := by
        calc Y.card ≤ 4 * (Nat.divisors (D * m)).card := hY
          _ ≤ 4 * ((Nat.divisors D).card * (Nat.divisors m).card) :=
              Nat.mul_le_mul_left 4 (card_divisors_mul_le D m hDpos hmpos)
          _ = 4 * (Nat.divisors D).card * (Nat.divisors m).card := by ring
      have hinj2 : Set.InjOn (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
          ((p.1.1, p.2.1), (2 * c * p.1.2 + b * p.1.1, 2 * c * p.2.2 + b * p.2.1))) ↑Fm := by
        intro p hp q hq heq
        have h1 : (p.1.1, p.2.1) = (q.1.1, q.2.1) := congrArg Prod.fst heq
        have h2 : (2 * c * p.1.2 + b * p.1.1, 2 * c * p.2.2 + b * p.2.1)
            = (2 * c * q.1.2 + b * q.1.1, 2 * c * q.2.2 + b * q.2.1) := congrArg Prod.snd heq
        have hx1 : p.1.1 = q.1.1 := (Prod.ext_iff.mp h1).1
        have hx3 : p.2.1 = q.2.1 := (Prod.ext_iff.mp h1).2
        have hv1 : 2 * c * p.1.2 + b * p.1.1 = 2 * c * q.1.2 + b * q.1.1 :=
          (Prod.ext_iff.mp h2).1
        have hv2 : 2 * c * p.2.2 + b * p.2.1 = 2 * c * q.2.2 + b * q.2.1 :=
          (Prod.ext_iff.mp h2).2
        have h2c : (2 * c : ℤ) ≠ 0 := by omega
        have hy1 : p.1.2 = q.1.2 := by
          have hmul : (2 * c) * p.1.2 = (2 * c) * q.1.2 := by
            rw [hx1] at hv1
            linarith
          exact mul_left_cancel₀ h2c hmul
        have hy2 : p.2.2 = q.2.2 := by
          have hmul : (2 * c) * p.2.2 = (2 * c) * q.2.2 := by
            rw [hx3] at hv2
            linarith
          exact mul_left_cancel₀ h2c hmul
        exact Prod.ext (Prod.ext hx1 hy1) (Prod.ext hx3 hy2)
      have himg2 : Fm.image (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
          ((p.1.1, p.2.1),
            (2 * c * p.1.2 + b * p.1.1, 2 * c * p.2.2 + b * p.2.1))) ⊆ X ×ˢ Y := by
        intro y hy
        simp only [mem_image] at hy
        obtain ⟨p, hp, rfl⟩ := hy
        exact mem_product.mpr
          ⟨by simpa only [X] using
              mem_image_of_mem (fun p : (ℤ × ℤ) × (ℤ × ℤ) => (p.1.1, p.2.1)) hp,
           by simpa only [Y] using
              mem_image_of_mem (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
                (2 * c * p.1.2 + b * p.1.1, 2 * c * p.2.2 + b * p.2.1)) hp⟩
      calc Fm.card = (Fm.image (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
              ((p.1.1, p.2.1),
                (2 * c * p.1.2 + b * p.1.1, 2 * c * p.2.2 + b * p.2.1)))).card :=
            (card_image_of_injOn hinj2).symm
        _ ≤ (X ×ˢ Y).card := card_le_card himg2
        _ = X.card * Y.card := card_product _ _
        _ ≤ (4 * (Nat.divisors m).card) *
              (4 * (Nat.divisors D).card * (Nat.divisors m).card) := Nat.mul_le_mul hX hY'
        _ = 16 * (Nat.divisors D).card * (Nat.divisors m).card ^ 2 := by ring
    calc Pn.card ≤ ∑ m ∈ Finset.Icc 1 (M1 ^ 2), (Pn.filter (fun p => g p = m)).card := h2
      _ ≤ ∑ m ∈ Finset.Icc 1 (M1 ^ 2),
            16 * (Nat.divisors D).card * (Nat.divisors m).card ^ 2 := Finset.sum_le_sum h3
      _ = 16 * (Nat.divisors D).card *
            (∑ m ∈ Finset.Icc 1 (M1 ^ 2), (Nat.divisors m).card ^ 2) := by
          rw [Finset.mul_sum]
  have hstart : boxEnergy (rectBox M1 M2) (genForm a b c) = boxEnergy S Q := rfl
  have hfin : Pt.card + Pn.card ≤ 4 * S.card + 16 * (Nat.divisors D).card *
      (∑ m ∈ Finset.Icc 1 (M1 ^ 2), (Nat.divisors m).card ^ 2) :=
    Nat.add_le_add htriv hnontriv
  have hmain : boxEnergy (rectBox M1 M2) (genForm a b c)
      ≤ 4 * S.card + 16 * (Nat.divisors D).card *
          (∑ m ∈ Finset.Icc 1 (M1 ^ 2), (Nat.divisors m).card ^ 2) := by
    rw [hstart, hbox, hsplit]
    exact hfin
  simpa only [S, D] using hmain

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


/-- Theorem A: unconditional distinct-distance bound for general positive
definite integral forms on thin rectangles. -/
theorem general_lattice_thin_distinct_distances_unconditional
    (a b c : ℤ) (M1 M2 : ℕ) (hc : 0 < c) (hDsq : 0 < 4 * a * c - b ^ 2)
    (hM1 : 1 ≤ M1) (hM2 : 1 ≤ M2)
    (hthin : (M2 : ℝ) ≥
      16 * ((Nat.divisors ((4 * a * c - b ^ 2).toNat)).card : ℝ) * (M1 : ℝ) *
        (Real.log (((2 * M1) ^ 2 : ℕ) : ℝ) + 1) ^ 3)
    (A B : Finset (ℤ × ℤ)) (hA : A ⊆ rectBox M1 M2) (hB : B ⊆ rectBox M1 M2)
    (hAn : A.Nonempty) (hBn : B.Nonempty) :
    ((max A.card B.card : ℝ)) ^ 2
      ≤ 17 * ((rectBox M1 M2).card : ℝ) *
          ((crossDistancesQ (genForm a b c) A B).card : ℝ) := by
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
  have hCS := distinct_distances_mul_box_energy_ge A B (rectBox (2 * M1) (2 * M2)) hsub (genForm a b c)
  have hCSr : ((A.card : ℝ) * (B.card : ℝ)) ^ 2
      ≤ ((crossDistancesQ (genForm a b c) A B).card : ℝ)
        * (boxEnergy (rectBox (2 * M1) (2 * M2)) (genForm a b c) : ℝ)
        * ((min A.card B.card : ℝ)) ^ 2 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hCS
    push_cast at h
    simp only [crossDistancesQ, boxEnergy]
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
      ≤ ((crossDistancesQ (genForm a b c) A B).card : ℝ)
        * (boxEnergy (rectBox (2 * M1) (2 * M2)) (genForm a b c) : ℝ) := by
    have hsq : (0 : ℝ) < min (A.card : ℝ) (B.card : ℝ) ^ 2 :=
      sq_pos_of_pos hmin_pos
    nlinarith
  have hE1 := general_form_box_energy_le_divisor_sq_sum a b c (2 * M1) (2 * M2) hc hDsq
  have hX : 1 ≤ (2 * M1) ^ 2 := by nlinarith [hM1]
  have hS := sum_tau_sq_le_log_cube ((2 * M1) ^ 2) hX
  set L : ℝ := (Real.log (((2 * M1) ^ 2 : ℕ) : ℝ) + 1) ^ 3 with hL
  have hE1r : (boxEnergy (rectBox (2 * M1) (2 * M2)) (genForm a b c) : ℝ)
      ≤ 4 * ((rectBox (2 * M1) (2 * M2)).card : ℝ)
        + 16 * ((Nat.divisors ((4 * a * c - b ^ 2).toNat)).card : ℝ) *
            (∑ m ∈ Finset.Icc 1 ((2 * M1) ^ 2),
              ((Nat.divisors m).card ^ 2 : ℝ)) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hE1
    push_cast at h
    linarith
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
  have hM1r : (0 : ℝ) ≤ (M1 : ℝ) := by positivity
  have hM2r : (0 : ℝ) ≤ (M2 : ℝ) := by positivity
  have hSr : (∑ m ∈ Finset.Icc 1 ((2 * M1) ^ 2),
        ((Nat.divisors m).card ^ 2 : ℝ))
      ≤ (((2 * M1) ^ 2 : ℕ) : ℝ) * L := by
    rw [hL]
    exact hS
  have hSr16 : 16 * ((Nat.divisors ((4 * a * c - b ^ 2).toNat)).card : ℝ) *
        (∑ m ∈ Finset.Icc 1 ((2 * M1) ^ 2), ((Nat.divisors m).card ^ 2 : ℝ))
      ≤ 16 * ((Nat.divisors ((4 * a * c - b ^ 2).toNat)).card : ℝ) *
          ((((2 * M1) ^ 2 : ℕ) : ℝ) * L) := by
    have h := mul_le_mul_of_nonneg_left hSr
      (by positivity : (0 : ℝ) ≤ 16 * ((Nat.divisors ((4 * a * c - b ^ 2).toNat)).card : ℝ))
    linarith [h]
  have h_div_bound : 16 * ((Nat.divisors ((4 * a * c - b ^ 2).toNat)).card : ℝ) *
        (((2 * M1) ^ 2 : ℕ) : ℝ) * L
      ≤ 4 * (M1 : ℝ) * (M2 : ℝ) := by
    have hcast : (((2 * M1) ^ 2 : ℕ) : ℝ) = 4 * (M1 : ℝ) ^ 2 := by
      push_cast
      ring
    have hthin' : 16 * ((Nat.divisors ((4 * a * c - b ^ 2).toNat)).card : ℝ) *
        (M1 : ℝ) * L ≤ (M2 : ℝ) := by
      rw [hL]
      exact hthin
    rw [hcast]
    nlinarith [hthin', hM1r]
  have h_4mm : 4 * (M1 : ℝ) * (M2 : ℝ)
      ≤ (2 * (M1 : ℝ) + 1) * (2 * (M2 : ℝ) + 1) := by nlinarith
  have h_box4 : 4 * ((4 * (M1 : ℝ) + 1) * (4 * (M2 : ℝ) + 1))
      ≤ 16 * ((2 * (M1 : ℝ) + 1) * (2 * (M2 : ℝ) + 1)) := by nlinarith
  have hE : (boxEnergy (rectBox (2 * M1) (2 * M2)) (genForm a b c) : ℝ)
      ≤ 17 * ((rectBox M1 M2).card : ℝ) := by
    rw [hc1] at hE1r
    rw [hc2]
    linarith [hE1r, hSr16, h_div_bound, h_4mm, h_box4]
  have hK : 0 ≤ ((crossDistancesQ (genForm a b c) A B).card : ℝ) := by positivity
  nlinarith [hmax, hE, hK]

/-- Theorem B: positive density implies linear distinct distances. -/
theorem general_lattice_thin_positive_density_linear
    (a b c : ℤ) (M1 M2 : ℕ) (hc : 0 < c) (hDsq : 0 < 4 * a * c - b ^ 2)
    (hM1 : 1 ≤ M1) (hM2 : 1 ≤ M2)
    (hthin : (M2 : ℝ) ≥
      16 * ((Nat.divisors ((4 * a * c - b ^ 2).toNat)).card : ℝ) * (M1 : ℝ) *
        (Real.log (((2 * M1) ^ 2 : ℕ) : ℝ) + 1) ^ 3)
    (A B : Finset (ℤ × ℤ)) (hA : A ⊆ rectBox M1 M2) (hB : B ⊆ rectBox M1 M2)
    (hAn : A.Nonempty) (hBn : B.Nonempty)
    (alpha : ℝ) (halpha : 0 < alpha)
    (hAcard : (A.card : ℝ) ≥ alpha * ((rectBox M1 M2).card : ℝ)) :
    ((crossDistancesQ (genForm a b c) A B).card : ℝ) ≥ (alpha / 17) * (A.card : ℝ) := by
  have hmain := general_lattice_thin_distinct_distances_unconditional a b c M1 M2 hc hDsq
    hM1 hM2 hthin A B hA hB hAn hBn
  have hmaxA : (A.card : ℝ) ≤ (max A.card B.card : ℝ) := by exact_mod_cast le_max_left _ _
  have hR : 0 < ((rectBox M1 M2).card : ℝ) := by
    rw [rectBox_card]
    positivity
  have hsq : ((max A.card B.card : ℝ)) ^ 2
      ≥ (alpha * ((rectBox M1 M2).card : ℝ)) * (A.card : ℝ) := by
    nlinarith [hmaxA, hAcard, halpha, hR]
  nlinarith [hmain, hsq, hR, halpha]


end OMA.Erdos661
