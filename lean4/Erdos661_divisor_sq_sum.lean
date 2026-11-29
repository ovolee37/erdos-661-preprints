import Mathlib

open Finset
open scoped BigOperators

namespace OMA.Erdos661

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

end OMA.Erdos661
