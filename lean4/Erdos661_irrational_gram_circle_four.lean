import Mathlib

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

/-!
# Irrational-Gram circle fiber bound (Theorem 1.3, irrational-Gram core, homogeneous core)

This file formalizes the homogeneous Bezout core: a positive definite
binary quadratic form whose quadratic-part Q-span has dimension at least
two meets every level set in at most four integer points, and the
one-sided linear distance bound for lattice-point centers. The general
affine case with arbitrary D,E,F is paper-level in
the companion paper.
-/

namespace OMA.Erdos661

open Finset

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

/-- Lemma 1, case `β = 0`: at most four solutions of the quadratic plus `y^2` constraint. -/
theorem beta_zero_fiber_le_four (a b c γ t r : ℝ) (ha : a ≠ 0) (hγ : γ ≠ 0)
    (S : Finset (ℤ × ℤ))
    (hS : ∀ p ∈ S,
      a * (p.1 : ℝ) ^ 2 + b * (p.1 : ℝ) * (p.2 : ℝ) + c * (p.2 : ℝ) ^ 2 = t ∧
      γ * (p.2 : ℝ) ^ 2 = r) :
    S.card ≤ 4 := by
  classical
  let Y : Finset ℤ := S.image (fun p => p.2)
  have hY : Y.card ≤ 2 := by
    let T : Finset ℝ := Y.image (fun y => (y : ℝ))
    have hT : ∀ z ∈ T, z ^ 2 = r / γ := by
      intro z hz
      have hz' : z ∈ Y.image (fun y : ℤ => (y : ℝ)) := by simpa [T] using hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz'
      have hy' : y ∈ S.image (fun p => p.2) := by simpa [Y] using hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy'
      have h := (hS p hp).2
      have h1 : ((p.2 : ℝ) ^ 2) * γ = r := by linarith
      exact (eq_div_iff hγ).mpr h1
    have hTinj : Set.InjOn (fun y : ℤ => (y : ℝ)) ↑Y := by
      intro y1 hy1 y2 hy2 heq
      exact Int.cast_injective heq
    have hYeq : Y.card = T.card := by simpa [T] using (Finset.card_image_of_injOn hTinj).symm
    have hTle : T.card ≤ 2 := by
      by_cases hd : 0 ≤ r / γ
      · let s : ℝ := Real.sqrt (r / γ)
        have hs : s ^ 2 = r / γ := Real.sq_sqrt hd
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
  have hfiber : ∀ y ∈ Y, (S.filter (fun p => p.2 = y)).card ≤ 2 := by
    intro y hy
    let X : Finset ℝ := (S.filter (fun p => p.2 = y)).image (fun p => (p.1 : ℝ))
    have hX : ∀ x ∈ X, a * x ^ 2 + (b * (y : ℝ)) * x + (c * (y : ℝ) ^ 2 - t) = 0 := by
      intro x hx
      have hx' : x ∈ (S.filter (fun p => p.2 = y)).image (fun p => (p.1 : ℝ)) := by
        simpa [X] using hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx'
      have hpS : p ∈ S := (mem_filter.mp hp).1
      have hp2 : p.2 = y := (mem_filter.mp hp).2
      have h := (hS p hpS).1
      rw [hp2] at h
      linarith
    have hXle : X.card ≤ 2 := by
      have := quad_roots_card_le_two a (b * (y : ℝ)) (c * (y : ℝ) ^ 2 - t) ha X hX
      simpa using this
    have hinj : Set.InjOn (fun p : ℤ × ℤ => (p.1 : ℝ)) ↑(S.filter (fun p => p.2 = y)) := by
      intro p hp q hq heq
      have hp2 : p.2 = y := (mem_filter.mp hp).2
      have hq2 : q.2 = y := (mem_filter.mp hq).2
      exact Prod.ext (Int.cast_injective heq) (by rw [hp2, hq2])
    have hXeq : (S.filter (fun p => p.2 = y)).card = X.card :=
      (Finset.card_image_of_injOn hinj).symm
    omega
  calc S.card = ∑ y ∈ Y, (S.filter (fun p => p.2 = y)).card := by
        simpa [Y] using (Finset.card_eq_sum_card_image (fun p : ℤ × ℤ => p.2) S)
    _ ≤ ∑ y ∈ Y, 2 := Finset.sum_le_sum hfiber
    _ = Y.card * 2 := by simp
    _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 hY
    _ = 4 := by norm_num


/-- Lemma 1, case `β ≠ 0`: the quadratic plus linear equation has at most four solutions. -/
theorem beta_ne_zero_fiber_le_four (a b c β γ t r : ℝ) (ha : 0 < a) (hβ : β ≠ 0)
    (hpos : 0 < 4 * a * c - b ^ 2) (S : Finset (ℤ × ℤ))
    (hS : ∀ p ∈ S,
      a * (p.1 : ℝ) ^ 2 + b * (p.1 : ℝ) * (p.2 : ℝ) + c * (p.2 : ℝ) ^ 2 = t ∧
      β * (p.1 : ℝ) * (p.2 : ℝ) + γ * (p.2 : ℝ) ^ 2 = r) :
    S.card ≤ 4 := by
  classical
  let A : ℝ := a * γ ^ 2 - b * β * γ + c * β ^ 2
  let B : ℝ := b * β * r - 2 * a * γ * r - t * β ^ 2
  let C : ℝ := a * r ^ 2
  have hA_pos : 0 < A := by
    have h4 : 4 * a * A = (2 * a * γ - b * β) ^ 2 + (4 * a * c - b ^ 2) * β ^ 2 := by
      simp only [A]; ring
    have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
    have hdisc : 0 < (4 * a * c - b ^ 2) * β ^ 2 := mul_pos hpos hβ2
    have hsq : 0 ≤ (2 * a * γ - b * β) ^ 2 := sq_nonneg _
    have hpos4 : 0 < 4 * a * A := by rw [h4]; linarith
    nlinarith [ha, hpos4]
  have hA_ne : A ≠ 0 := ne_of_gt hA_pos
  have hYid : ∀ p ∈ S, A * ((p.2 : ℝ) ^ 2) ^ 2 + B * (p.2 : ℝ) ^ 2 + C = 0 := by
    intro p hp
    obtain ⟨hQ, hlin⟩ := hS p hp
    have h1 : β * (p.1 : ℝ) * (p.2 : ℝ) = r - γ * (p.2 : ℝ) ^ 2 := by linarith
    have h2 : β ^ 2 * (p.2 : ℝ) ^ 2 *
        (a * (p.1 : ℝ) ^ 2 + b * (p.1 : ℝ) * (p.2 : ℝ) + c * (p.2 : ℝ) ^ 2 - t) = 0 := by
      rw [hQ, sub_self, mul_zero]
    have h3 : a * (β * (p.1 : ℝ) * (p.2 : ℝ)) ^ 2
        + b * β * (p.2 : ℝ) ^ 2 * (β * (p.1 : ℝ) * (p.2 : ℝ))
        + (c * β ^ 2 * (p.2 : ℝ) ^ 2 - t * β ^ 2) * (p.2 : ℝ) ^ 2 = 0 := by
      rw [← h2]; ring
    rw [h1] at h3
    have hY : A * ((p.2 : ℝ) ^ 2) ^ 2 + B * (p.2 : ℝ) ^ 2 + C = 0 := by
      rw [← h3]; simp only [A, B, C]; ring
    exact hY
  by_cases hr : r = 0
  · -- case r = 0
    let F0 : Finset (ℤ × ℤ) := S.filter (fun p => p.2 = 0)
    let Fn : Finset (ℤ × ℤ) := S.filter (fun p => p.2 ≠ 0)
    have hsplit : S.card = F0.card + Fn.card := by
      have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun p : ℤ × ℤ => p.2 = 0)
      simpa [F0, Fn] using h.symm
    have hF0 : F0.card ≤ 2 := by
      let X : Finset ℝ := F0.image (fun p => (p.1 : ℝ))
      have hX : ∀ x ∈ X, a * x ^ 2 + (0 : ℝ) * x + (-t) = 0 := by
        intro x hx
        have hx' : x ∈ F0.image (fun p => (p.1 : ℝ)) := by simpa [X] using hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx'
        have hpS : p ∈ S := (mem_filter.mp hp).1
        have hp2 : p.2 = 0 := (mem_filter.mp hp).2
        have hQ := (hS p hpS).1
        rw [hp2] at hQ
        simp only [Int.cast_zero, mul_zero, add_zero] at hQ
        linarith
      have hXle := quad_roots_card_le_two a 0 (-t) ha.ne' X hX
      have hinj : Set.InjOn (fun p : ℤ × ℤ => (p.1 : ℝ)) ↑F0 := by
        intro p hp q hq heq
        have hp2 : p.2 = 0 := (mem_filter.mp hp).2
        have hq2 : q.2 = 0 := (mem_filter.mp hq).2
        exact Prod.ext (Int.cast_injective heq) (by rw [hp2, hq2])
      have hXeq : F0.card = X.card := (Finset.card_image_of_injOn hinj).symm
      omega
    have hFn : Fn.card ≤ 2 := by
      let Y : Finset ℝ := Fn.image (fun p => (p.2 : ℝ))
      have hYq : ∀ y ∈ Y, A * y ^ 2 + (0 : ℝ) * y + (-t * β ^ 2) = 0 := by
        intro y hy
        have hy' : y ∈ Fn.image (fun p => (p.2 : ℝ)) := by simpa [Y] using hy
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy'
        have hpS : p ∈ S := (mem_filter.mp hp).1
        have hp2 : p.2 ≠ 0 := (mem_filter.mp hp).2
        have hY := hYid p hpS
        simp only [B, C, hr, mul_zero, sub_self, zero_sub] at hY
        have hy2ne : ((p.2 : ℝ)) ^ 2 ≠ 0 := by
          have hcast : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hp2
          exact pow_ne_zero 2 hcast
        have hfac : ((p.2 : ℝ)) ^ 2 * (A * ((p.2 : ℝ)) ^ 2 - t * β ^ 2) = 0 := by
          nlinarith [hY]
        have hlin2 : A * ((p.2 : ℝ)) ^ 2 - t * β ^ 2 = 0 := by
          rcases mul_eq_zero.mp hfac with h | h
          · exact absurd h hy2ne
          · exact h
        linarith
      have hYle := quad_roots_card_le_two A 0 (-t * β ^ 2) hA_ne Y hYq
      have hinj : Set.InjOn (fun p : ℤ × ℤ => (p.2 : ℝ)) ↑Fn := by
        intro p hp q hq heq
        have heq' : (p.2 : ℝ) = (q.2 : ℝ) := heq
        have hp2 : p.2 ≠ 0 := (mem_filter.mp hp).2
        have hpS : p ∈ S := (mem_filter.mp hp).1
        have hqS : q ∈ S := (mem_filter.mp hq).1
        have hpcast : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hp2
        have h1p : β * (p.1 : ℝ) * (p.2 : ℝ) = -γ * (p.2 : ℝ) ^ 2 := by
          have := (hS p hpS).2
          rw [hr] at this
          linarith
        have h1q : β * (q.1 : ℝ) * (q.2 : ℝ) = -γ * (q.2 : ℝ) ^ 2 := by
          have := (hS q hqS).2
          rw [hr] at this
          linarith
        rw [heq'] at h1p
        have hx : (p.1 : ℝ) = (q.1 : ℝ) := by
          have hcancel : (β * (p.2 : ℝ)) * (p.1 : ℝ) = (β * (p.2 : ℝ)) * (q.1 : ℝ) := by
            rw [heq']
            linarith
          exact mul_left_cancel₀ (mul_ne_zero hβ hpcast) hcancel
        exact Prod.ext (Int.cast_injective hx) (Int.cast_injective heq)
      have hYeq : Fn.card = Y.card := (Finset.card_image_of_injOn hinj).symm
      omega
    omega
  · -- case r ≠ 0
    have hInjY : Set.InjOn (fun p : ℤ × ℤ => (p.2 : ℝ)) ↑S := by
      intro p hp q hq heq
      have heq' : (p.2 : ℝ) = (q.2 : ℝ) := heq
      have hp2 : (p.2 : ℝ) ≠ 0 := by
        intro h0
        have := (hS p hp).2
        rw [h0] at this
        simp at this
        exact hr this.symm
      have h1p : β * (p.1 : ℝ) * (p.2 : ℝ) = r - γ * (p.2 : ℝ) ^ 2 := by
        linarith [ (hS p hp).2 ]
      have h1q : β * (q.1 : ℝ) * (q.2 : ℝ) = r - γ * (q.2 : ℝ) ^ 2 := by
        linarith [ (hS q hq).2 ]
      rw [heq'] at h1p
      have hx : (p.1 : ℝ) = (q.1 : ℝ) := by
        have hcancel : (β * (p.2 : ℝ)) * (p.1 : ℝ) = (β * (p.2 : ℝ)) * (q.1 : ℝ) := by
          rw [heq']
          linarith
        exact mul_left_cancel₀ (mul_ne_zero hβ hp2) hcancel
      exact Prod.ext (Int.cast_injective hx) (Int.cast_injective heq)
    let Yset : Finset ℝ := S.image (fun p => (p.2 : ℝ) ^ 2)
    have hYquad : ∀ Y ∈ Yset, A * Y ^ 2 + B * Y + C = 0 := by
      intro Y hY
      have hY' : Y ∈ S.image (fun p => (p.2 : ℝ) ^ 2) := by simpa [Yset] using hY
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hY'
      exact hYid p hp
    have hYle : Yset.card ≤ 2 := quad_roots_card_le_two A B C hA_ne Yset hYquad
    have hfiber : ∀ Y ∈ Yset, (S.filter (fun p => (p.2 : ℝ) ^ 2 = Y)).card ≤ 2 := by
      intro Y hY
      by_cases hYnn : 0 ≤ Y
      · let s : ℝ := Real.sqrt Y
        have hs : s ^ 2 = Y := Real.sq_sqrt hYnn
        have hsub : (S.filter (fun p => (p.2 : ℝ) ^ 2 = Y)).image (fun p => (p.2 : ℝ)) ⊆
            ({s, -s} : Finset ℝ) := by
          intro z hz
          have hz' : z ∈ (S.filter (fun p => (p.2 : ℝ) ^ 2 = Y)).image (fun p => (p.2 : ℝ)) := by
            simpa using hz
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz'
          have hpy : (p.2 : ℝ) ^ 2 = Y := (mem_filter.mp hp).2
          have hzz : ((p.2 : ℝ)) ^ 2 = s ^ 2 := by rw [hpy, hs]
          have := sq_eq_sq_iff_eq_or_eq_neg.mp hzz
          simp [this]
        have hinj : Set.InjOn (fun p : ℤ × ℤ => (p.2 : ℝ)) ↑(S.filter (fun p => (p.2 : ℝ) ^ 2 = Y)) :=
          hInjY.mono (by intro p hp; exact (mem_filter.mp hp).1)
        have hcard := Finset.card_image_of_injOn hinj
        calc (S.filter (fun p => (p.2 : ℝ) ^ 2 = Y)).card
            = ((S.filter (fun p => (p.2 : ℝ) ^ 2 = Y)).image (fun p => (p.2 : ℝ))).card := hcard.symm
          _ ≤ ({s, -s} : Finset ℝ).card := card_le_card hsub
          _ ≤ 2 := by
            have := Finset.card_insert_le s ({-s} : Finset ℝ)
            simpa using this
      · have hempty : S.filter (fun p => (p.2 : ℝ) ^ 2 = Y) = ∅ := by
          ext p
          constructor
          · intro hp
            have hpy : (p.2 : ℝ) ^ 2 = Y := (mem_filter.mp hp).2
            nlinarith [sq_nonneg (p.2 : ℝ)]
          · intro hp; simp at hp
        rw [hempty]; simp
    calc S.card = ∑ Y ∈ Yset, (S.filter (fun p => (p.2 : ℝ) ^ 2 = Y)).card := by
          simpa [Yset] using (Finset.card_eq_sum_card_image (fun p : ℤ × ℤ => (p.2 : ℝ) ^ 2) S)
      _ ≤ ∑ Y ∈ Yset, 2 := Finset.sum_le_sum hfiber
      _ = Yset.card * 2 := by simp
      _ ≤ 4 := by nlinarith [hYle]


/-- Lemma 1: the quadratic equation together with one nontrivial linear equation
has at most four solutions. -/
theorem quad_and_linear_y_solutions_le_four (a b c β γ t r : ℝ)
    (ha : 0 < a) (hpos : 0 < 4 * a * c - b ^ 2) (hβγ : β ≠ 0 ∨ γ ≠ 0)
    (S : Finset (ℤ × ℤ)) :
    (S.filter (fun p =>
      a * (p.1 : ℝ) ^ 2 + b * (p.1 : ℝ) * (p.2 : ℝ) + c * (p.2 : ℝ) ^ 2 = t ∧
      β * (p.1 : ℝ) * (p.2 : ℝ) + γ * (p.2 : ℝ) ^ 2 = r)).card ≤ 4 := by
  classical
  by_cases hβ : β = 0
  · have hγ : γ ≠ 0 := by
      rcases hβγ with h | h
      · exact absurd hβ h
      · exact h
    apply beta_zero_fiber_le_four a b c γ t r ha.ne' hγ
    intro p hp
    have hp' := (mem_filter.mp hp).2
    refine ⟨hp'.1, ?_⟩
    have hlin := hp'.2
    rw [hβ] at hlin
    simpa using hlin
  · apply beta_ne_zero_fiber_le_four a b c β γ t r ha hβ hpos
    intro p hp
    exact (mem_filter.mp hp).2


/-- If `b/a` is irrational, a rational linear relation `a*K + b*D = 0` forces `D = 0`. -/
lemma rat_relation_force_right_zero (a b : ℝ) (ha : a ≠ 0)
    (hb : ¬ ∃ q : ℚ, b = (q : ℝ) * a) (K D : ℚ)
    (h : a * (K : ℝ) + b * (D : ℝ) = 0) : D = 0 := by
  by_contra hD
  apply hb
  refine ⟨-K / D, ?_⟩
  have hDreal : (D : ℝ) ≠ 0 := by
    intro h0
    exact hD (by exact_mod_cast h0)
  have hqcast : ((-K / D : ℚ) : ℝ) = -(K : ℝ) / (D : ℝ) := by
    push_cast
    ring
  rw [hqcast]
  field_simp [hDreal]
  linarith

/-- If `c ∉ ℚa + ℚb`, a rational relation `a*K1 + b*K2 + c*K3 = 0` forces `K3 = 0`. -/
lemma rat_relation_force_third_zero (a b c : ℝ) (K1 K2 K3 : ℚ)
    (hc : ¬ ∃ q0 q1 : ℚ, c = (q0 : ℝ) * a + (q1 : ℝ) * b)
    (h : a * (K1 : ℝ) + b * (K2 : ℝ) + c * (K3 : ℝ) = 0) : K3 = 0 := by
  by_contra hK3
  apply hc
  refine ⟨-K1 / K3, -K2 / K3, ?_⟩
  have hK3real : (K3 : ℝ) ≠ 0 := by
    intro h0
    exact hK3 (by exact_mod_cast h0)
  have h1 : ((-K1 / K3 : ℚ) : ℝ) = -(K1 : ℝ) / (K3 : ℝ) := by
    push_cast
    ring
  have h2 : ((-K2 / K3 : ℚ) : ℝ) = -(K2 : ℝ) / (K3 : ℝ) := by
    push_cast
    ring
  rw [h1, h2]
  field_simp [hK3real]
  linarith


/-- Lemma 2: for an irrational positive definite binary quadratic form, each
level set meets the integer lattice in at most four points. -/
theorem irrational_gram_fiber_le_four (a b c : ℝ) (ha : 0 < a)
    (hpos : 0 < 4 * a * c - b ^ 2)
    (hirr : ¬ ∃ q1 q2 : ℚ, b = (q1 : ℝ) * a ∧ c = (q2 : ℝ) * a)
    (S : Finset (ℤ × ℤ)) (t : ℝ) :
    (S.filter (fun p => a * (p.1 : ℝ) ^ 2 + b * (p.1 : ℝ) * (p.2 : ℝ) + c * (p.2 : ℝ) ^ 2 = t)).card ≤ 4 := by
  classical
  let F : Finset (ℤ × ℤ) :=
    S.filter (fun p => a * (p.1 : ℝ) ^ 2 + b * (p.1 : ℝ) * (p.2 : ℝ) + c * (p.2 : ℝ) ^ 2 = t)
  change F.card ≤ 4
  by_cases hF : F = ∅
  · rw [hF]; simp
  · obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hF
    have hp0S : p0 ∈ S := (mem_filter.mp hp0).1
    have hQ0 : a * (p0.1 : ℝ) ^ 2 + b * (p0.1 : ℝ) * (p0.2 : ℝ) + c * (p0.2 : ℝ) ^ 2 = t :=
      (mem_filter.mp hp0).2
    have hQp : ∀ p ∈ F, a * (p.1 : ℝ) ^ 2 + b * (p.1 : ℝ) * (p.2 : ℝ) + c * (p.2 : ℝ) ^ 2 = t :=
      fun p hp => (mem_filter.mp hp).2
    have hdiff : ∀ p ∈ F,
        a * ((p.1 : ℝ) ^ 2 - (p0.1 : ℝ) ^ 2)
          + b * ((p.1 : ℝ) * (p.2 : ℝ) - (p0.1 : ℝ) * (p0.2 : ℝ))
          + c * ((p.2 : ℝ) ^ 2 - (p0.2 : ℝ) ^ 2) = 0 := by
      intro p hp
      have h1 := hQp p hp
      nlinarith [h1, hQ0]
    by_cases hc2 : ∃ q0 q1 : ℚ, c = (q0 : ℝ) * a + (q1 : ℝ) * b
    · obtain ⟨q0, q1, hq⟩ := hc2
      have hb_irr : ¬ ∃ q' : ℚ, b = (q' : ℝ) * a := by
        rintro ⟨q', hq'⟩
        apply hirr
        refine ⟨q', q0 + q1 * q', hq', ?_⟩
        rw [hq, hq']
        push_cast
        ring
      have hsub : F ⊆ S.filter (fun p =>
          a * (p.1 : ℝ) ^ 2 + b * (p.1 : ℝ) * (p.2 : ℝ) + c * (p.2 : ℝ) ^ 2 = t ∧
          (1 : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) + (q1 : ℝ) * (p.2 : ℝ) ^ 2
            = (p0.1 : ℝ) * (p0.2 : ℝ) + (q1 : ℝ) * (p0.2 : ℝ) ^ 2) := by
        intro p hp
        have hpS : p ∈ S := (mem_filter.mp hp).1
        have hQp' := hQp p hp
        refine mem_filter.mpr ⟨hpS, hQp', ?_⟩
        let K : ℚ := ((p.1 : ℚ) ^ 2 - (p0.1 : ℚ) ^ 2) + q0 * ((p.2 : ℚ) ^ 2 - (p0.2 : ℚ) ^ 2)
        let D : ℚ := ((p.1 : ℚ) * (p.2 : ℚ) - (p0.1 : ℚ) * (p0.2 : ℚ)) + q1 * ((p.2 : ℚ) ^ 2 - (p0.2 : ℚ) ^ 2)
        have hKcast : (K : ℝ) = ((p.1 : ℝ) ^ 2 - (p0.1 : ℝ) ^ 2) + (q0 : ℝ) * ((p.2 : ℝ) ^ 2 - (p0.2 : ℝ) ^ 2) := by
          simp only [K]
          push_cast
          ring
        have hDcast : (D : ℝ) = ((p.1 : ℝ) * (p.2 : ℝ) - (p0.1 : ℝ) * (p0.2 : ℝ)) + (q1 : ℝ) * ((p.2 : ℝ) ^ 2 - (p0.2 : ℝ) ^ 2) := by
          simp only [D]
          push_cast
          ring
        have hmain : a * (K : ℝ) + b * (D : ℝ) = 0 := by
          rw [hKcast, hDcast]
          have hd := hdiff p hp
          rw [hq] at hd
          nlinarith [hd]
        have hD0 : D = 0 := rat_relation_force_right_zero a b ha.ne' hb_irr K D hmain
        rw [hD0] at hDcast
        push_cast at hDcast
        linarith
      calc F.card ≤ (S.filter (fun p =>
            a * (p.1 : ℝ) ^ 2 + b * (p.1 : ℝ) * (p.2 : ℝ) + c * (p.2 : ℝ) ^ 2 = t ∧
            (1 : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) + (q1 : ℝ) * (p.2 : ℝ) ^ 2
              = (p0.1 : ℝ) * (p0.2 : ℝ) + (q1 : ℝ) * (p0.2 : ℝ) ^ 2)).card := card_le_card hsub
        _ ≤ 4 := quad_and_linear_y_solutions_le_four a b c 1 (q1 : ℝ) t
            ((p0.1 : ℝ) * (p0.2 : ℝ) + (q1 : ℝ) * (p0.2 : ℝ) ^ 2) ha hpos (Or.inl one_ne_zero) S
    · by_cases hb : ∃ q : ℚ, b = (q : ℝ) * a
      · obtain ⟨q, hq⟩ := hb
        have hc_irr : ¬ ∃ q' : ℚ, c = (q' : ℝ) * a := by
          rintro ⟨q', hq'⟩
          exact hirr ⟨q, q', hq, hq'⟩
        have hsub : F ⊆ S.filter (fun p =>
            a * (p.1 : ℝ) ^ 2 + b * (p.1 : ℝ) * (p.2 : ℝ) + c * (p.2 : ℝ) ^ 2 = t ∧
            (0 : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) + (1 : ℝ) * (p.2 : ℝ) ^ 2 = (p0.2 : ℝ) ^ 2) := by
          intro p hp
          have hpS : p ∈ S := (mem_filter.mp hp).1
          have hQp' := hQp p hp
          refine mem_filter.mpr ⟨hpS, hQp', ?_⟩
          let K : ℚ := ((p.1 : ℚ) ^ 2 - (p0.1 : ℚ) ^ 2) + q * ((p.1 : ℚ) * (p.2 : ℚ) - (p0.1 : ℚ) * (p0.2 : ℚ))
          let D : ℚ := (p.2 : ℚ) ^ 2 - (p0.2 : ℚ) ^ 2
          have hKcast : (K : ℝ) = ((p.1 : ℝ) ^ 2 - (p0.1 : ℝ) ^ 2) + (q : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ) - (p0.1 : ℝ) * (p0.2 : ℝ)) := by
            simp only [K]
            push_cast
            ring
          have hDcast : (D : ℝ) = (p.2 : ℝ) ^ 2 - (p0.2 : ℝ) ^ 2 := by
            simp only [D]
            push_cast
            ring
          have hmain : a * (K : ℝ) + c * (D : ℝ) = 0 := by
            rw [hKcast, hDcast]
            have hd := hdiff p hp
            rw [hq] at hd
            nlinarith [hd]
          have hD0 : D = 0 := rat_relation_force_right_zero a c ha.ne' hc_irr K D hmain
          rw [hD0] at hDcast
          push_cast at hDcast
          have hy : (p.2 : ℝ) ^ 2 = (p0.2 : ℝ) ^ 2 := by linarith
          rw [hy]
          ring
        calc F.card ≤ (S.filter (fun p =>
              a * (p.1 : ℝ) ^ 2 + b * (p.1 : ℝ) * (p.2 : ℝ) + c * (p.2 : ℝ) ^ 2 = t ∧
              (0 : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) + (1 : ℝ) * (p.2 : ℝ) ^ 2 = (p0.2 : ℝ) ^ 2)).card := card_le_card hsub
          _ ≤ 4 := quad_and_linear_y_solutions_le_four a b c 0 1 t ((p0.2 : ℝ) ^ 2) ha hpos (Or.inr one_ne_zero) S
      · have hsub : F ⊆ S.filter (fun p =>
            a * (p.1 : ℝ) ^ 2 + b * (p.1 : ℝ) * (p.2 : ℝ) + c * (p.2 : ℝ) ^ 2 = t ∧
            (0 : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) + (1 : ℝ) * (p.2 : ℝ) ^ 2 = (p0.2 : ℝ) ^ 2) := by
          intro p hp
          have hpS : p ∈ S := (mem_filter.mp hp).1
          have hQp' := hQp p hp
          refine mem_filter.mpr ⟨hpS, hQp', ?_⟩
          let K1 : ℚ := (p.1 : ℚ) ^ 2 - (p0.1 : ℚ) ^ 2
          let K2 : ℚ := (p.1 : ℚ) * (p.2 : ℚ) - (p0.1 : ℚ) * (p0.2 : ℚ)
          let K3 : ℚ := (p.2 : ℚ) ^ 2 - (p0.2 : ℚ) ^ 2
          have hK1 : (K1 : ℝ) = (p.1 : ℝ) ^ 2 - (p0.1 : ℝ) ^ 2 := by
            simp only [K1]
            push_cast
            ring
          have hK2 : (K2 : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) - (p0.1 : ℝ) * (p0.2 : ℝ) := by
            simp only [K2]
            push_cast
            ring
          have hK3 : (K3 : ℝ) = (p.2 : ℝ) ^ 2 - (p0.2 : ℝ) ^ 2 := by
            simp only [K3]
            push_cast
            ring
          have hmain : a * (K1 : ℝ) + b * (K2 : ℝ) + c * (K3 : ℝ) = 0 := by
            rw [hK1, hK2, hK3]
            have hd := hdiff p hp
            linarith
          have hK3zero : K3 = 0 := rat_relation_force_third_zero a b c K1 K2 K3 hc2 hmain
          rw [hK3zero] at hK3
          push_cast at hK3
          have hy : (p.2 : ℝ) ^ 2 = (p0.2 : ℝ) ^ 2 := by linarith
          rw [hy]
          ring
        calc F.card ≤ (S.filter (fun p =>
              a * (p.1 : ℝ) ^ 2 + b * (p.1 : ℝ) * (p.2 : ℝ) + c * (p.2 : ℝ) ^ 2 = t ∧
              (0 : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) + (1 : ℝ) * (p.2 : ℝ) ^ 2 = (p0.2 : ℝ) ^ 2)).card := card_le_card hsub
          _ ≤ 4 := quad_and_linear_y_solutions_le_four a b c 0 1 t ((p0.2 : ℝ) ^ 2) ha hpos (Or.inr one_ne_zero) S


/-- Theorem 3: for an irrational positive definite binary quadratic form, the
number of distinct cross distances is linear in the size of either set. -/
theorem irrational_gram_distinct_distances_linear (a b c : ℝ) (ha : 0 < a)
    (hpos : 0 < 4 * a * c - b ^ 2)
    (hirr : ¬ ∃ q1 q2 : ℚ, b = (q1 : ℝ) * a ∧ c = (q2 : ℝ) * a)
    (A B : Finset (ℤ × ℤ)) (hA : A.Nonempty) :
    B.card ≤ 4 * ((A ×ˢ B).image (fun p =>
      a * ((p.1.1 : ℝ) - (p.2.1 : ℝ)) ^ 2
        + b * ((p.1.1 : ℝ) - (p.2.1 : ℝ)) * ((p.1.2 : ℝ) - (p.2.2 : ℝ))
        + c * ((p.1.2 : ℝ) - (p.2.2 : ℝ)) ^ 2)).card := by
  classical
  obtain ⟨a0, ha0⟩ := hA
  let Q : ℤ × ℤ → ℝ := fun z => a * (z.1 : ℝ) ^ 2 + b * (z.1 : ℝ) * (z.2 : ℝ) + c * (z.2 : ℝ) ^ 2
  let phi : ℤ × ℤ → ℤ × ℤ := fun z => (a0.1 - z.1, a0.2 - z.2)
  let f : ℤ × ℤ → ℝ := fun z => Q (phi z)
  let g : (ℤ × ℤ) × (ℤ × ℤ) → ℝ := fun p =>
      a * ((p.1.1 : ℝ) - (p.2.1 : ℝ)) ^ 2
        + b * ((p.1.1 : ℝ) - (p.2.1 : ℝ)) * ((p.1.2 : ℝ) - (p.2.2 : ℝ))
        + c * ((p.1.2 : ℝ) - (p.2.2 : ℝ)) ^ 2
  have hphi_inj : Function.Injective phi := by
    intro z1 z2 heq
    have heq' : (a0.1 - z1.1, a0.2 - z1.2) = (a0.1 - z2.1, a0.2 - z2.2) := heq
    have h1 : a0.1 - z1.1 = a0.1 - z2.1 := (Prod.ext_iff.mp heq').1
    have h2 : a0.2 - z1.2 = a0.2 - z2.2 := (Prod.ext_iff.mp heq').2
    exact Prod.ext (by omega) (by omega)
  have hfiber : ∀ s ∈ B.image f, (B.filter (fun z => f z = s)).card ≤ 4 := by
    intro s hs
    let S' : Finset (ℤ × ℤ) := B.image phi
    have himg_eq : (B.filter (fun z => f z = s)).image phi = S'.filter (fun w => Q w = s) := by
      ext w
      constructor
      · intro hw
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
        have hzB : z ∈ B := (mem_filter.mp hz).1
        have hzval : f z = s := (mem_filter.mp hz).2
        exact mem_filter.mpr ⟨mem_image_of_mem phi hzB, hzval⟩
      · intro hw
        have hwS' : w ∈ S' := (mem_filter.mp hw).1
        have hwQ : Q w = s := (mem_filter.mp hw).2
        obtain ⟨z, hzB, rfl⟩ := mem_image.mp hwS'
        exact mem_image_of_mem phi (mem_filter.mpr ⟨hzB, hwQ⟩)
    have hcard : (B.filter (fun z => f z = s)).card = (S'.filter (fun w => Q w = s)).card := by
      rw [← himg_eq]
      exact (Finset.card_image_of_injOn (fun z _ z2 _ heq => hphi_inj heq)).symm
    have hS' : (S'.filter (fun w => Q w = s)).card ≤ 4 := by
      simpa only [S', Q] using irrational_gram_fiber_le_four a b c ha hpos hirr S' s
    rw [hcard]
    exact hS'
  have hle : B.card ≤ 4 * (B.image f).card := by
    calc B.card = ∑ s ∈ B.image f, (B.filter (fun z => f z = s)).card :=
          Finset.card_eq_sum_card_image f B
      _ ≤ ∑ _s ∈ B.image f, 4 := Finset.sum_le_sum hfiber
      _ = 4 * (B.image f).card := by
        simp [Finset.sum_const, mul_comm]
  have hsubimg : B.image f ⊆ (A ×ˢ B).image g := by
    intro s hs
    obtain ⟨z, hzB, rfl⟩ := mem_image.mp hs
    have hfg : f z = g (a0, z) := by
      simp only [f, g, Q, phi]
      push_cast
      ring
    rw [hfg]
    exact mem_image_of_mem g (mem_product.mpr ⟨ha0, hzB⟩)
  calc B.card ≤ 4 * (B.image f).card := hle
    _ ≤ 4 * ((A ×ˢ B).image g).card := Nat.mul_le_mul_left 4 (Finset.card_le_card hsubimg)


/-- Theorem 4: Euclidean form for two linearly independent vectors with
irrational Gram ratios. -/
theorem irrational_euclid_lattice_distinct_distances_linear
    (v1 v2 : ℝ × ℝ) (hdet : v1.1 * v2.2 - v1.2 * v2.1 ≠ 0)
    (hirr : ¬ ∃ q1 q2 : ℚ,
      2 * (v1.1 * v2.1 + v1.2 * v2.2) = (q1 : ℝ) * (v1.1 ^ 2 + v1.2 ^ 2) ∧
      (v2.1 ^ 2 + v2.2 ^ 2) = (q2 : ℝ) * (v1.1 ^ 2 + v1.2 ^ 2))
    (A B : Finset (ℤ × ℤ)) (hA : A.Nonempty) :
    B.card ≤ 4 * ((A ×ˢ B).image (fun p =>
      (((p.1.1 : ℝ) - (p.2.1 : ℝ)) * v1.1 + ((p.1.2 : ℝ) - (p.2.2 : ℝ)) * v2.1) ^ 2
      + (((p.1.1 : ℝ) - (p.2.1 : ℝ)) * v1.2 + ((p.1.2 : ℝ) - (p.2.2 : ℝ)) * v2.2) ^ 2)).card := by
  classical
  let a : ℝ := v1.1 ^ 2 + v1.2 ^ 2
  let b : ℝ := 2 * (v1.1 * v2.1 + v1.2 * v2.2)
  let c : ℝ := v2.1 ^ 2 + v2.2 ^ 2
  have ha : 0 < a := by
    rcases eq_or_ne v1.1 0 with h1 | h1
    · rcases eq_or_ne v1.2 0 with h2 | h2
      · exfalso
        apply hdet
        simp [h1, h2]
      · simp only [a, h1]
        nlinarith [sq_pos_of_ne_zero h2]
    · have h1sq : 0 < v1.1 ^ 2 := sq_pos_of_ne_zero h1
      have h2sq : 0 ≤ v1.2 ^ 2 := sq_nonneg v1.2
      simp only [a]
      linarith
  have hpos : 0 < 4 * a * c - b ^ 2 := by
    have hlag : 4 * a * c - b ^ 2 = 4 * (v1.1 * v2.2 - v1.2 * v2.1) ^ 2 := by
      simp only [a, b, c]
      ring
    rw [hlag]
    nlinarith [sq_pos_of_ne_zero hdet]
  have hirr' : ¬ ∃ q1 q2 : ℚ, b = (q1 : ℝ) * a ∧ c = (q2 : ℝ) * a := by
    rintro ⟨q1, q2, h1, h2⟩
    apply hirr
    exact ⟨q1, q2, by simpa only [a, b] using h1, by simpa only [a, c] using h2⟩
  have h3 := irrational_gram_distinct_distances_linear a b c ha hpos hirr' A B hA
  have hfun : (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
      a * ((p.1.1 : ℝ) - (p.2.1 : ℝ)) ^ 2
        + b * ((p.1.1 : ℝ) - (p.2.1 : ℝ)) * ((p.1.2 : ℝ) - (p.2.2 : ℝ))
        + c * ((p.1.2 : ℝ) - (p.2.2 : ℝ)) ^ 2)
      = (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
      (((p.1.1 : ℝ) - (p.2.1 : ℝ)) * v1.1 + ((p.1.2 : ℝ) - (p.2.2 : ℝ)) * v2.1) ^ 2
      + (((p.1.1 : ℝ) - (p.2.1 : ℝ)) * v1.2 + ((p.1.2 : ℝ) - (p.2.2 : ℝ)) * v2.2) ^ 2) := by
    funext p
    simp only [a, b, c]
    ring
  rwa [hfun] at h3

end OMA.Erdos661


/-! ## Main theorem packaging

The two core statements are packaged as OMA.solution:
the homogeneous irrational-Gram circle fiber bound and the one-sided
linear distance bound for lattice-point centers. -/

theorem OMA.solution :
    (∀ (a b c : ℝ) (ha : 0 < a) (hpos : 0 < 4 * a * c - b ^ 2)
      (hirr : ¬ ∃ q1 q2 : ℚ, b = (q1 : ℝ) * a ∧ c = (q2 : ℝ) * a)
      (S : Finset (ℤ × ℤ)) (t : ℝ),
      (S.filter (fun p =>
        a * (p.1 : ℝ) ^ 2 + b * (p.1 : ℝ) * (p.2 : ℝ) + c * (p.2 : ℝ) ^ 2 = t)).card ≤ 4) ∧
    (∀ (a b c : ℝ) (ha : 0 < a) (hpos : 0 < 4 * a * c - b ^ 2)
      (hirr : ¬ ∃ q1 q2 : ℚ, b = (q1 : ℝ) * a ∧ c = (q2 : ℝ) * a)
      (A B : Finset (ℤ × ℤ)) (hA : A.Nonempty),
      B.card ≤ 4 * ((A ×ˢ B).image (fun p =>
        a * ((p.1.1 : ℝ) - (p.2.1 : ℝ)) ^ 2
          + b * ((p.1.1 : ℝ) - (p.2.1 : ℝ)) * ((p.1.2 : ℝ) - (p.2.2 : ℝ))
          + c * ((p.1.2 : ℝ) - (p.2.2 : ℝ)) ^ 2)).card) := by
  constructor
  · intro a b c ha hpos hirr S t
    exact OMA.Erdos661.irrational_gram_fiber_le_four a b c ha hpos hirr S t
  · intro a b c ha hpos hirr A B hA
    exact OMA.Erdos661.irrational_gram_distinct_distances_linear a b c ha hpos hirr A B hA
