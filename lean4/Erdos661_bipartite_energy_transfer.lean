import Mathlib

open Finset
open scoped BigOperators

namespace OMA.Erdos661

/-- The rigid motion `z ↦ u * z + t`, encoded by `(u, t)`. -/
def motionApply (g : ℂ × ℂ) (z : ℂ) : ℂ := g.1 * z + g.2

/-- Number of points of `A` mapped into `A` by the motion `g`. -/
noncomputable def motionCount (A : Finset ℂ) (g : ℂ × ℂ) : ℕ :=
  (A.filter (fun a => motionApply g a ∈ A)).card

/-- Rigid-motion Cauchy-Schwarz over any finite family of motions. -/
theorem rigid_motion_energy_cs (G : Finset (ℂ × ℂ)) (A B : Finset ℂ) :
    ((∑ g ∈ G, (motionCount A g : ℝ) * (motionCount B g : ℝ)) ^ 2)
      ≤ (∑ g ∈ G, (motionCount A g : ℝ) ^ 2)
        * (∑ g ∈ G, (motionCount B g : ℝ) ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq G (fun g => (motionCount A g : ℝ))
    (fun g => (motionCount B g : ℝ))

/-- The set of nonzero orientation-preserving rigid quadruples. -/
noncomputable def rigidQuads (A B : Finset ℂ) : Finset ((ℂ × ℂ) × (ℂ × ℂ)) :=
  ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter
    (fun p => p.1.1 ≠ p.1.2 ∧ ‖p.2.1 - p.2.2‖ = ‖p.1.1 - p.1.2‖)

/-- A norm equality produces a unit rotation and a translation mapping both
points correctly. -/
theorem exists_rigid_motion_of_norm_eq (a1 b1 a2 b2 : ℂ) (hne : a1 ≠ b1)
    (hnorm : ‖a2 - b2‖ = ‖a1 - b1‖) :
    ∃ u t : ℂ, ‖u‖ = 1 ∧ u * a1 + t = a2 ∧ u * b1 + t = b2 := by
  refine ⟨(a2 - b2) / (a1 - b1), a2 - ((a2 - b2) / (a1 - b1)) * a1, ?_, ?_, ?_⟩
  · rw [norm_div, hnorm]
    exact div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  · ring
  · have hne' : a1 - b1 ≠ 0 := sub_ne_zero.mpr hne
    have hdiv : ((a2 - b2) / (a1 - b1)) * (a1 - b1) = a2 - b2 :=
      div_mul_cancel₀ _ hne'
    calc ((a2 - b2) / (a1 - b1)) * b1 + (a2 - ((a2 - b2) / (a1 - b1)) * a1)
        = a2 - ((a2 - b2) / (a1 - b1)) * (a1 - b1) := by ring
      _ = a2 - (a2 - b2) := by rw [hdiv]
      _ = b2 := by ring

/-- Membership characterisation of `rigidQuads`. -/
theorem mem_rigidQuads_iff (A B : Finset ℂ) (p : (ℂ × ℂ) × (ℂ × ℂ)) :
    p ∈ rigidQuads A B ↔
      p.1.1 ∈ A ∧ p.1.2 ∈ B ∧ p.2.1 ∈ A ∧ p.2.2 ∈ B ∧
      p.1.1 ≠ p.1.2 ∧ ‖p.2.1 - p.2.2‖ = ‖p.1.1 - p.1.2‖ := by
  simp only [rigidQuads, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨h1, h2⟩, hne, hnorm⟩
    exact ⟨h1.1, h1.2, h2.1, h2.2, hne, hnorm⟩
  · rintro ⟨h1, h2, h3, h4, hne, hnorm⟩
    exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hne, hnorm⟩

/-- The number of nontrivial rigid quadruples. -/
noncomputable def Qneq0 (A B : Finset ℂ) : ℕ := (rigidQuads A B).card

/-- The motion encoded by a rigid quadruple `((a1,b1),(a2,b2))`:
`z ↦ u z + t` with `u = (a2-b2)/(a1-b1)`, `t = a2 - u a1`. -/
noncomputable def quadMotion (p : (ℂ × ℂ) × (ℂ × ℂ)) : ℂ × ℂ :=
  if _h : p.1.1 ≠ p.1.2 then
    ((p.2.1 - p.2.2) / (p.1.1 - p.1.2),
     p.2.1 - ((p.2.1 - p.2.2) / (p.1.1 - p.1.2)) * p.1.1)
  else (0, 0)

/-- A rigid quadruple is mapped correctly by its motion. -/
theorem quadMotion_apply (A B : Finset ℂ) (p : (ℂ × ℂ) × (ℂ × ℂ))
    (hp : p ∈ rigidQuads A B) :
    motionApply (quadMotion p) p.1.1 = p.2.1 ∧
    motionApply (quadMotion p) p.1.2 = p.2.2 := by
  obtain ⟨_, _, _, _, hne, _⟩ := (mem_rigidQuads_iff A B p).mp hp
  have hne' : p.1.1 - p.1.2 ≠ 0 := sub_ne_zero.mpr hne
  have hqm : quadMotion p = ((p.2.1 - p.2.2) / (p.1.1 - p.1.2),
      p.2.1 - ((p.2.1 - p.2.2) / (p.1.1 - p.1.2)) * p.1.1) := by
    simp only [quadMotion, dif_pos hne]
  rw [hqm]
  constructor
  · simp only [motionApply]; ring
  · simp only [motionApply]
    have hdiv : ((p.2.1 - p.2.2) / (p.1.1 - p.1.2)) * (p.1.1 - p.1.2) = p.2.1 - p.2.2 :=
      div_mul_cancel₀ _ hne'
    calc ((p.2.1 - p.2.2) / (p.1.1 - p.1.2)) * p.1.2 +
        (p.2.1 - ((p.2.1 - p.2.2) / (p.1.1 - p.1.2)) * p.1.1)
        = p.2.1 - ((p.2.1 - p.2.2) / (p.1.1 - p.1.2)) * (p.1.1 - p.1.2) := by ring
      _ = p.2.1 - (p.2.1 - p.2.2) := by rw [hdiv]
      _ = p.2.2 := by ring

/-- The rotation part of a rigid quadruple motion is a unit. -/
theorem quadMotion_unit (A B : Finset ℂ) (p : (ℂ × ℂ) × (ℂ × ℂ))
    (hp : p ∈ rigidQuads A B) : ‖(quadMotion p).1‖ = 1 := by
  obtain ⟨_, _, _, _, hne, hnorm⟩ := (mem_rigidQuads_iff A B p).mp hp
  have hqm : quadMotion p = ((p.2.1 - p.2.2) / (p.1.1 - p.1.2),
      p.2.1 - ((p.2.1 - p.2.2) / (p.1.1 - p.1.2)) * p.1.1) := by
    simp only [quadMotion, dif_pos hne]
  rw [hqm]
  simp only
  rw [norm_div, hnorm]
  exact div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))

/-- Fiber inequality for the rigid quadruples: if `G` contains all realized
motions, then `Qneq0(A,B)` is at most the sum of `m_A m_B`. -/
theorem Qneq0_le_sum (A B : Finset ℂ) (G : Finset (ℂ × ℂ))
    (hG : ∀ p ∈ rigidQuads A B, quadMotion p ∈ G) :
    (Qneq0 A B : ℝ) ≤ ∑ g ∈ G, (motionCount A g : ℝ) * (motionCount B g : ℝ) := by
  classical
  have hcard : (rigidQuads A B).card =
      ∑ g ∈ G, ((rigidQuads A B).filter (fun p => quadMotion p = g)).card :=
    Finset.card_eq_sum_card_fiberwise hG
  have hle : ∀ g ∈ G, ((rigidQuads A B).filter (fun p => quadMotion p = g)).card
      ≤ motionCount A g * motionCount B g := by
    intro g hg
    let fiber := (rigidQuads A B).filter (fun p => quadMotion p = g)
    let f : (ℂ × ℂ) × (ℂ × ℂ) → ℂ × ℂ := fun p => (p.1.1, p.1.2)
    have hinj : Set.InjOn f ↑fiber := by
      intro p hp p' hp' heq
      have hp1 : p.1.1 = p'.1.1 := congrArg Prod.fst heq
      have hp2 : p.1.2 = p'.1.2 := congrArg Prod.snd heq
      have hpm : quadMotion p = g := (mem_filter.mp hp).2
      have hp'm : quadMotion p' = g := (mem_filter.mp hp').2
      have h1 := (quadMotion_apply A B p (mem_filter.mp hp).1).1
      have h2 := (quadMotion_apply A B p' (mem_filter.mp hp').1).1
      rw [hpm, hp1] at h1
      rw [hp'm] at h2
      have ha : p.2.1 = p'.2.1 := h1.symm.trans h2
      have hb1 := (quadMotion_apply A B p (mem_filter.mp hp).1).2
      have hb2 := (quadMotion_apply A B p' (mem_filter.mp hp').1).2
      rw [hpm, hp2] at hb1
      rw [hp'm] at hb2
      have hb : p.2.2 = p'.2.2 := hb1.symm.trans hb2
      exact Prod.ext (Prod.ext hp1 hp2) (Prod.ext ha hb)
    have hsub : fiber.image f ⊆
        (A.filter (fun a => motionApply g a ∈ A)) ×ˢ
        (B.filter (fun b => motionApply g b ∈ B)) := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      have hpR : p ∈ rigidQuads A B := (mem_filter.mp hp).1
      have hpm : quadMotion p = g := (mem_filter.mp hp).2
      obtain ⟨ha, hb, ha2, hb2, _, _⟩ := (mem_rigidQuads_iff A B p).mp hpR
      have h1 := (quadMotion_apply A B p hpR).1
      have h2 := (quadMotion_apply A B p hpR).2
      rw [hpm] at h1 h2
      exact mem_product.mpr
        ⟨mem_filter.mpr ⟨ha, by rw [h1]; exact ha2⟩,
         mem_filter.mpr ⟨hb, by rw [h2]; exact hb2⟩⟩
    calc fiber.card = (fiber.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((A.filter (fun a => motionApply g a ∈ A)) ×ˢ
            (B.filter (fun b => motionApply g b ∈ B))).card := card_le_card hsub
      _ = motionCount A g * motionCount B g := by
        rw [Finset.card_product]; rfl
  have hsum : (rigidQuads A B).card ≤ ∑ g ∈ G, motionCount A g * motionCount B g := by
    rw [hcard]
    exact Finset.sum_le_sum hle
  calc (Qneq0 A B : ℝ) = ((rigidQuads A B).card : ℝ) := rfl
    _ ≤ ((∑ g ∈ G, motionCount A g * motionCount B g : ℕ) : ℝ) := by exact_mod_cast hsum
    _ = ∑ g ∈ G, (motionCount A g : ℝ) * (motionCount B g : ℝ) := by push_cast; ring

/-- The motion-energy sum `Σ m_A(g) m_B(g)`. -/
noncomputable def Qsum {ι : Type*} [Fintype ι] (mA mB : ι → ℕ) : ℝ :=
  ∑ g, (mA g : ℝ) * (mB g : ℝ)

/-- The diagonal motion energy `Σ m_A(g)(m_A(g)-1)`. -/
noncomputable def Qdiag {ι : Type*} [Fintype ι] (m : ι → ℕ) : ℝ :=
  ∑ g, (m g : ℝ) * ((m g : ℝ) - 1)

/-- Abstract transfer theorem: from the four case bounds (the Guth–Katz
consequences for `k=1,1`, `1,≥2`, `≥2,1` and the Cauchy–Schwarz case
`≥2,≥2`) follows the bipartite energy-transfer inequality. -/
theorem energy_transfer_abstract
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mA mB : ι → ℕ) (n C1 C2 C3 : ℝ)
    (h1 : (∑ g ∈ (univ.filter (fun g => mA g = 1)).filter (fun g => mB g = 1),
        (mA g : ℝ) * (mB g : ℝ)) ≤ C1 * n ^ 3)
    (h2 : (∑ g ∈ (univ.filter (fun g => mA g = 1)).filter (fun g => ¬ mB g = 1),
        (mA g : ℝ) * (mB g : ℝ)) ≤ C2 * n ^ 3)
    (h3 : (∑ g ∈ (univ.filter (fun g => ¬ mA g = 1)).filter (fun g => mB g = 1),
        (mA g : ℝ) * (mB g : ℝ)) ≤ C3 * n ^ 3)
    (h4 : (∑ g ∈ (univ.filter (fun g => ¬ mA g = 1)).filter (fun g => ¬ mB g = 1),
        (mA g : ℝ) * (mB g : ℝ)) ≤ 2 * Real.sqrt (Qdiag mA * Qdiag mB)) :
    Qsum mA mB ≤ 2 * Real.sqrt (Qdiag mA * Qdiag mB) + (C1 + C2 + C3) * n ^ 3 := by
  let S1 : Finset ι := univ.filter (fun g => mA g = 1)
  let S2 : Finset ι := univ.filter (fun g => ¬ mA g = 1)
  have hsplit1 : Qsum mA mB = (∑ g ∈ S1, (mA g : ℝ) * (mB g : ℝ)) +
      (∑ g ∈ S2, (mA g : ℝ) * (mB g : ℝ)) := by
    rw [Qsum, ← Finset.sum_filter_add_sum_filter_not (s := univ) (p := fun g => mA g = 1)]
  have hsplit2 : (∑ g ∈ S1, (mA g : ℝ) * (mB g : ℝ)) =
      (∑ g ∈ S1.filter (fun g => mB g = 1), (mA g : ℝ) * (mB g : ℝ)) +
      (∑ g ∈ S1.filter (fun g => ¬ mB g = 1), (mA g : ℝ) * (mB g : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := S1) (p := fun g => mB g = 1)]
  have hsplit3 : (∑ g ∈ S2, (mA g : ℝ) * (mB g : ℝ)) =
      (∑ g ∈ S2.filter (fun g => mB g = 1), (mA g : ℝ) * (mB g : ℝ)) +
      (∑ g ∈ S2.filter (fun g => ¬ mB g = 1), (mA g : ℝ) * (mB g : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := S2) (p := fun g => mB g = 1)]
  rw [hsplit1, hsplit2, hsplit3]
  simp only [S1, S2] at h1 h2 h3 h4 ⊢
  linarith [h1, h2, h3, h4]

/-- The geometric bipartite transfer theorem, conditional on the exact
fiber inequality `Qneq0 ≤ Σ m_A m_B` (the non-null subset of the rigid
quadruples) and on the four Guth–Katz case bounds. -/
theorem bipartite_energy_transfer
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Finset ℂ) (mA mB : ι → ℕ) (n C1 C2 C3 : ℝ)
    (hBij : (Qneq0 A B : ℝ) ≤ Qsum mA mB)
    (h1 : (∑ g ∈ (univ.filter (fun g => mA g = 1)).filter (fun g => mB g = 1),
        (mA g : ℝ) * (mB g : ℝ)) ≤ C1 * n ^ 3)
    (h2 : (∑ g ∈ (univ.filter (fun g => mA g = 1)).filter (fun g => ¬ mB g = 1),
        (mA g : ℝ) * (mB g : ℝ)) ≤ C2 * n ^ 3)
    (h3 : (∑ g ∈ (univ.filter (fun g => ¬ mA g = 1)).filter (fun g => mB g = 1),
        (mA g : ℝ) * (mB g : ℝ)) ≤ C3 * n ^ 3)
    (h4 : (∑ g ∈ (univ.filter (fun g => ¬ mA g = 1)).filter (fun g => ¬ mB g = 1),
        (mA g : ℝ) * (mB g : ℝ)) ≤ 2 * Real.sqrt (Qdiag mA * Qdiag mB)) :
    (Qneq0 A B : ℝ) ≤ 2 * Real.sqrt (Qdiag mA * Qdiag mB) + (C1 + C2 + C3) * n ^ 3 := by
  have h := energy_transfer_abstract mA mB n C1 C2 C3 h1 h2 h3 h4
  linarith

/-- Corollary 4 (linearity): if the transfer bound holds and the two
diagonal energies satisfy the stated polylog bounds, then the distance
set has linear size.  The hypothesis hD is the elementary
Cauchy–Schwarz inequality for the distance multiplicities. -/
theorem corollary4_linear
    (D : Finset ℝ) (n CA CB C : ℝ) (Q : ℝ)
    (hQ : Q ≤ (2 * Real.sqrt (CA * CB) + C) * n ^ 3)
    (hD : (n * n) ^ 2 ≤ (D.card : ℝ) * Q)
    (hn : 0 < n) (hQpos : 0 < Q)
    (hden : 0 < 2 * Real.sqrt (CA * CB) + C) :
    (D.card : ℝ) ≥ n / (2 * Real.sqrt (CA * CB) + C) := by
  have h1 : (D.card : ℝ) ≥ (n * n) ^ 2 / Q := by
    rw [ge_iff_le, div_le_iff₀ hQpos]
    exact hD
  have h2 : (n * n) ^ 2 / Q ≥ n ^ 4 / ((2 * Real.sqrt (CA * CB) + C) * n ^ 3) := by
    have h := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ n ^ 4 by positivity) hQpos hQ
    have hn4 : (n * n) ^ 2 = n ^ 4 := by ring
    rw [hn4]
    exact h
  have hfinal : (n * n) ^ 2 / Q ≥ n / (2 * Real.sqrt (CA * CB) + C) := by
    calc (n * n) ^ 2 / Q ≥ n ^ 4 / ((2 * Real.sqrt (CA * CB) + C) * n ^ 3) := h2
      _ = n / (2 * Real.sqrt (CA * CB) + C) := by
        field_simp [hn.ne', hden.ne']
  linarith

/-- Cardinality of the off-diagonal: |s.offDiag| = |s|(|s|-1). -/
theorem card_offDiag_nat (s : Finset ℂ) : s.offDiag.card = s.card * (s.card - 1) := by
  have hsub : s.diag ⊆ s ×ˢ s := by
    intro p hp
    rw [Finset.mem_diag] at hp
    exact Finset.mem_product.mpr ⟨hp.1, by rw [← hp.2]; exact hp.1⟩
  have hoff : s.offDiag = (s ×ˢ s) \ s.diag := by
    ext p
    simp only [Finset.mem_offDiag, Finset.mem_sdiff, Finset.mem_product, Finset.mem_diag]
    tauto
  have hdiagcard : s.diag.card = s.card := by
    simp [Finset.diag]
  rw [hoff, Finset.card_sdiff, Finset.card_product]
  have hdiag : s.diag ∩ (s ×ˢ s) = s.diag := Finset.inter_eq_left.mpr hsub
  rw [hdiag, hdiagcard]
  cases s.card with
  | zero => simp
  | succ n =>
    have h : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := by ring
    rw [h, Nat.add_sub_cancel]
    simp

/-- A unit motion preserves distances. -/
theorem motionApply_norm_sub (g : ℂ × ℂ) (hunit : ‖g.1‖ = 1) (a b : ℂ) :
    ‖motionApply g a - motionApply g b‖ = ‖a - b‖ := by
  have h : motionApply g a - motionApply g b = g.1 * (a - b) := by
    simp only [motionApply]; ring
  rw [h, norm_mul, hunit, one_mul]


/-- The canonical quadruple built from a motion and a pair has that motion. -/
theorem quadMotion_mk (g : ℂ × ℂ) (a b : ℂ) (hab : a ≠ b) :
    quadMotion ((a, b), (motionApply g a, motionApply g b)) = g := by
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  ext
  · simp only [quadMotion, dif_pos hab, motionApply]
    field_simp [hne]
    ring
  · simp only [quadMotion, dif_pos hab, motionApply]
    field_simp [hne]
    ring


/-- Diagonal identity: the distance energy of A equals the motion energy. -/
theorem Qneq0_diag_eq_sum (A : Finset ℂ) (G : Finset (ℂ × ℂ))
    (hG : ∀ p ∈ rigidQuads A A, quadMotion p ∈ G)
    (hunit : ∀ g ∈ G, ‖g.1‖ = 1) :
    (Qneq0 A A : ℝ) =
      ∑ g ∈ G, (motionCount A g : ℝ) * ((motionCount A g : ℝ) - 1) := by
  classical
  have hcard : (rigidQuads A A).card =
      ∑ g ∈ G, ((rigidQuads A A).filter (fun p => quadMotion p = g)).card :=
    Finset.card_eq_sum_card_fiberwise hG
  have hfiber : ∀ g ∈ G, ((rigidQuads A A).filter (fun p => quadMotion p = g)).card =
      motionCount A g * (motionCount A g - 1) := by
    intro g hg
    let F : Finset ℂ := A.filter (fun a => motionApply g a ∈ A)
    let fiber := (rigidQuads A A).filter (fun p => quadMotion p = g)
    let f : (ℂ × ℂ) × (ℂ × ℂ) → ℂ × ℂ := fun p => (p.1.1, p.1.2)
    have hinj : Set.InjOn f ↑fiber := by
      intro p hp p' hp' heq
      have hp1 : p.1.1 = p'.1.1 := congrArg Prod.fst heq
      have hp2 : p.1.2 = p'.1.2 := congrArg Prod.snd heq
      have hpm : quadMotion p = g := (mem_filter.mp hp).2
      have hp'm : quadMotion p' = g := (mem_filter.mp hp').2
      have h1 := (quadMotion_apply A A p (mem_filter.mp hp).1).1
      have h2 := (quadMotion_apply A A p' (mem_filter.mp hp').1).1
      rw [hpm, hp1] at h1
      rw [hp'm] at h2
      have ha : p.2.1 = p'.2.1 := h1.symm.trans h2
      have hb1 := (quadMotion_apply A A p (mem_filter.mp hp).1).2
      have hb2 := (quadMotion_apply A A p' (mem_filter.mp hp').1).2
      rw [hpm, hp2] at hb1
      rw [hp'm] at hb2
      have hb : p.2.2 = p'.2.2 := hb1.symm.trans hb2
      exact Prod.ext (Prod.ext hp1 hp2) (Prod.ext ha hb)
    have hsub : fiber.image f ⊆ F.offDiag := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      have hpR : p ∈ rigidQuads A A := (mem_filter.mp hp).1
      have hpm : quadMotion p = g := (mem_filter.mp hp).2
      obtain ⟨ha, hb, ha2, hb2, hne, _⟩ := (mem_rigidQuads_iff A A p).mp hpR
      have h1 := (quadMotion_apply A A p hpR).1
      have h2 := (quadMotion_apply A A p hpR).2
      rw [hpm] at h1 h2
      rw [Finset.mem_offDiag]
      exact ⟨mem_filter.mpr ⟨ha, by rw [h1]; exact ha2⟩,
             mem_filter.mpr ⟨hb, by rw [h2]; exact hb2⟩, hne⟩
    have hsurj : ∀ q ∈ F.offDiag, ∃ p ∈ fiber, f p = q := by
      intro q hq
      obtain ⟨a, b⟩ := q
      rw [Finset.mem_offDiag] at hq
      obtain ⟨haF, hbF, hab⟩ := hq
      have ha : a ∈ A := (mem_filter.mp haF).1
      have hga : motionApply g a ∈ A := (mem_filter.mp haF).2
      have hb : b ∈ A := (mem_filter.mp hbF).1
      have hgb : motionApply g b ∈ A := (mem_filter.mp hbF).2
      refine ⟨((a, b), (motionApply g a, motionApply g b)), ?_, rfl⟩
      rw [mem_filter]
      constructor
      · rw [mem_rigidQuads_iff]
        exact ⟨ha, hb, hga, hgb, hab, by
          rw [motionApply_norm_sub g (hunit g hg) a b]⟩
      · exact quadMotion_mk g a b hab
    have hoffsub : F.offDiag ⊆ fiber.image f := by
      intro q hq
      obtain ⟨p, hp, hpf⟩ := hsurj q hq
      exact mem_image.mpr ⟨p, hp, hpf⟩
    have hcard_eq : fiber.card = F.offDiag.card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact le_antisymm (Finset.card_le_card hsub) (Finset.card_le_card hoffsub)
    rw [hcard_eq, card_offDiag_nat]
    rfl
  calc (Qneq0 A A : ℝ) = ((rigidQuads A A).card : ℝ) := rfl
    _ = ∑ g ∈ G, (((rigidQuads A A).filter (fun p => quadMotion p = g)).card : ℝ) := by
      rw [hcard]
      push_cast
      rfl
    _ = ∑ g ∈ G, (motionCount A g : ℝ) * ((motionCount A g : ℝ) - 1) := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [hfiber g hg]
      push_cast
      rcases Nat.eq_zero_or_pos (motionCount A g) with h0 | hpos
      · simp [h0]
      · rw [Nat.cast_sub hpos]
        ring


/-- Motion-energy sum over a finite set of motions. -/
noncomputable def QsumOn (G : Finset (ℂ × ℂ)) (mA mB : ℂ × ℂ → ℕ) : ℝ :=
  ∑ g ∈ G, (mA g : ℝ) * (mB g : ℝ)

/-- Diagonal motion energy over a finite set of motions. -/
noncomputable def QdiagOn (G : Finset (ℂ × ℂ)) (mA : ℂ × ℂ → ℕ) : ℝ :=
  ∑ g ∈ G, (mA g : ℝ) * ((mA g : ℝ) - 1)

/-- Abstract transfer theorem over a finite motion set G. -/
theorem energy_transfer_finset
    (G : Finset (ℂ × ℂ)) (mA mB : ℂ × ℂ → ℕ) (n C1 C2 C3 : ℝ)
    (h1 : (∑ g ∈ (G.filter (fun g => mA g = 1)).filter (fun g => mB g = 1),
        (mA g : ℝ) * (mB g : ℝ)) ≤ C1 * n ^ 3)
    (h2 : (∑ g ∈ (G.filter (fun g => mA g = 1)).filter (fun g => ¬ mB g = 1),
        (mA g : ℝ) * (mB g : ℝ)) ≤ C2 * n ^ 3)
    (h3 : (∑ g ∈ (G.filter (fun g => ¬ mA g = 1)).filter (fun g => mB g = 1),
        (mA g : ℝ) * (mB g : ℝ)) ≤ C3 * n ^ 3)
    (h4 : (∑ g ∈ (G.filter (fun g => ¬ mA g = 1)).filter (fun g => ¬ mB g = 1),
        (mA g : ℝ) * (mB g : ℝ)) ≤ 2 * Real.sqrt (QdiagOn G mA * QdiagOn G mB)) :
    QsumOn G mA mB ≤ 2 * Real.sqrt (QdiagOn G mA * QdiagOn G mB) + (C1 + C2 + C3) * n ^ 3 := by
  let S1 : Finset (ℂ × ℂ) := G.filter (fun g => mA g = 1)
  let S2 : Finset (ℂ × ℂ) := G.filter (fun g => ¬ mA g = 1)
  have hsplit1 : QsumOn G mA mB = (∑ g ∈ S1, (mA g : ℝ) * (mB g : ℝ)) +
      (∑ g ∈ S2, (mA g : ℝ) * (mB g : ℝ)) := by
    rw [QsumOn, ← Finset.sum_filter_add_sum_filter_not (s := G) (p := fun g => mA g = 1)]
  have hsplit2 : (∑ g ∈ S1, (mA g : ℝ) * (mB g : ℝ)) =
      (∑ g ∈ S1.filter (fun g => mB g = 1), (mA g : ℝ) * (mB g : ℝ)) +
      (∑ g ∈ S1.filter (fun g => ¬ mB g = 1), (mA g : ℝ) * (mB g : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := S1) (p := fun g => mB g = 1)]
  have hsplit3 : (∑ g ∈ S2, (mA g : ℝ) * (mB g : ℝ)) =
      (∑ g ∈ S2.filter (fun g => mB g = 1), (mA g : ℝ) * (mB g : ℝ)) +
      (∑ g ∈ S2.filter (fun g => ¬ mB g = 1), (mA g : ℝ) * (mB g : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := S2) (p := fun g => mB g = 1)]
  rw [hsplit1, hsplit2, hsplit3]
  simp only [S1, S2] at h1 h2 h3 h4 ⊢
  linarith [h1, h2, h3, h4]


/-- Full bipartite energy-transfer inequality (Theorem 2.1), with the
diagonal identity supplied by Qneq0_diag_eq_sum. -/
theorem bipartite_energy_transfer_full
    (A B : Finset ℂ) (G : Finset (ℂ × ℂ)) (n C1 C2 C3 : ℝ)
    (hGAB : ∀ p ∈ rigidQuads A B, quadMotion p ∈ G)
    (hGAA : ∀ p ∈ rigidQuads A A, quadMotion p ∈ G)
    (hGBB : ∀ p ∈ rigidQuads B B, quadMotion p ∈ G)
    (hunit : ∀ g ∈ G, ‖g.1‖ = 1)
    (h1 : (∑ g ∈ (G.filter (fun g => motionCount A g = 1)).filter
        (fun g => motionCount B g = 1),
        (motionCount A g : ℝ) * (motionCount B g : ℝ)) ≤ C1 * n ^ 3)
    (h2 : (∑ g ∈ (G.filter (fun g => motionCount A g = 1)).filter
        (fun g => ¬ motionCount B g = 1),
        (motionCount A g : ℝ) * (motionCount B g : ℝ)) ≤ C2 * n ^ 3)
    (h3 : (∑ g ∈ (G.filter (fun g => ¬ motionCount A g = 1)).filter
        (fun g => motionCount B g = 1),
        (motionCount A g : ℝ) * (motionCount B g : ℝ)) ≤ C3 * n ^ 3) :
    (Qneq0 A B : ℝ) ≤
      2 * Real.sqrt ((Qneq0 A A : ℝ) * (Qneq0 B B : ℝ)) + (C1 + C2 + C3) * n ^ 3 := by
  have hBij : (Qneq0 A B : ℝ) ≤ QsumOn G (motionCount A) (motionCount B) := by
    simpa [QsumOn] using Qneq0_le_sum A B G hGAB
  have hdiagA : (Qneq0 A A : ℝ) = QdiagOn G (motionCount A) := by
    simpa [QdiagOn] using Qneq0_diag_eq_sum A G hGAA hunit
  have hdiagB : (Qneq0 B B : ℝ) = QdiagOn G (motionCount B) := by
    simpa [QdiagOn] using Qneq0_diag_eq_sum B G hGBB hunit
  have h4 : (∑ g ∈ (G.filter (fun g => ¬ motionCount A g = 1)).filter
        (fun g => ¬ motionCount B g = 1),
        (motionCount A g : ℝ) * (motionCount B g : ℝ)) ≤
        2 * Real.sqrt (QdiagOn G (motionCount A) * QdiagOn G (motionCount B)) := by
    let S : Finset (ℂ × ℂ) :=
      (G.filter (fun g => ¬ motionCount A g = 1)).filter
        (fun g => ¬ motionCount B g = 1)
    have hSsub : S ⊆ G := by
      intro g hg
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1
    have hdiagA_nonneg : ∀ g,
        0 ≤ (motionCount A g : ℝ) * ((motionCount A g : ℝ) - 1) := by
      intro g
      rcases Nat.eq_zero_or_pos (motionCount A g) with h0 | hpos
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ (motionCount A g : ℝ) := by exact_mod_cast hpos
        nlinarith
    have hdiagB_nonneg : ∀ g,
        0 ≤ (motionCount B g : ℝ) * ((motionCount B g : ℝ) - 1) := by
      intro g
      rcases Nat.eq_zero_or_pos (motionCount B g) with h0 | hpos
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ (motionCount B g : ℝ) := by exact_mod_cast hpos
        nlinarith
    have hA2 : (∑ g ∈ S, (motionCount A g : ℝ) ^ 2) ≤
        2 * QdiagOn G (motionCount A) := by
      have hterm : ∀ g ∈ S, (motionCount A g : ℝ) ^ 2 ≤
          2 * ((motionCount A g : ℝ) * ((motionCount A g : ℝ) - 1)) := by
        intro g hg
        have hg1 : motionCount A g ≠ 1 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
        rcases Nat.eq_zero_or_pos (motionCount A g) with h0 | hpos
        · simp [h0]
        · have h2 : 2 ≤ motionCount A g := by
            omega
          have h2' : (2 : ℝ) ≤ (motionCount A g : ℝ) := by exact_mod_cast h2
          nlinarith
      calc (∑ g ∈ S, (motionCount A g : ℝ) ^ 2)
          ≤ ∑ g ∈ S, 2 * ((motionCount A g : ℝ) * ((motionCount A g : ℝ) - 1)) :=
            Finset.sum_le_sum hterm
        _ = 2 * ∑ g ∈ S, ((motionCount A g : ℝ) * ((motionCount A g : ℝ) - 1)) := by
            rw [Finset.mul_sum]
        _ ≤ 2 * ∑ g ∈ G, ((motionCount A g : ℝ) * ((motionCount A g : ℝ) - 1)) := by
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hSsub
                (fun g _ _ => hdiagA_nonneg g))
              (by norm_num : (0 : ℝ) ≤ 2)
        _ = 2 * QdiagOn G (motionCount A) := by
            simp [QdiagOn]
    have hB2 : (∑ g ∈ S, (motionCount B g : ℝ) ^ 2) ≤
        2 * QdiagOn G (motionCount B) := by
      have hterm : ∀ g ∈ S, (motionCount B g : ℝ) ^ 2 ≤
          2 * ((motionCount B g : ℝ) * ((motionCount B g : ℝ) - 1)) := by
        intro g hg
        have hg1 : motionCount B g ≠ 1 :=
          (Finset.mem_filter.mp hg).2
        rcases Nat.eq_zero_or_pos (motionCount B g) with h0 | hpos
        · simp [h0]
        · have h2 : 2 ≤ motionCount B g := by
            omega
          have h2' : (2 : ℝ) ≤ (motionCount B g : ℝ) := by exact_mod_cast h2
          nlinarith
      calc (∑ g ∈ S, (motionCount B g : ℝ) ^ 2)
          ≤ ∑ g ∈ S, 2 * ((motionCount B g : ℝ) * ((motionCount B g : ℝ) - 1)) :=
            Finset.sum_le_sum hterm
        _ = 2 * ∑ g ∈ S, ((motionCount B g : ℝ) * ((motionCount B g : ℝ) - 1)) := by
            rw [Finset.mul_sum]
        _ ≤ 2 * ∑ g ∈ G, ((motionCount B g : ℝ) * ((motionCount B g : ℝ) - 1)) := by
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hSsub
                (fun g _ _ => hdiagB_nonneg g))
              (by norm_num : (0 : ℝ) ≤ 2)
        _ = 2 * QdiagOn G (motionCount B) := by
            simp [QdiagOn]
    have hQdiagA_nonneg : 0 ≤ QdiagOn G (motionCount A) := by
      rw [QdiagOn]
      exact Finset.sum_nonneg (fun g hg => hdiagA_nonneg g)
    have hQdiagB_nonneg : 0 ≤ QdiagOn G (motionCount B) := by
      rw [QdiagOn]
      exact Finset.sum_nonneg (fun g hg => hdiagB_nonneg g)
    have hcs := rigid_motion_energy_cs S A B
    have hnonneg : 0 ≤ ∑ g ∈ S,
        (motionCount A g : ℝ) * (motionCount B g : ℝ) := by
      apply Finset.sum_nonneg
      intro g hg
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hsq : (∑ g ∈ S,
        (motionCount A g : ℝ) * (motionCount B g : ℝ)) ^ 2 ≤
        4 * (QdiagOn G (motionCount A) * QdiagOn G (motionCount B)) := by
      calc (∑ g ∈ S, (motionCount A g : ℝ) * (motionCount B g : ℝ)) ^ 2
          ≤ (∑ g ∈ S, (motionCount A g : ℝ) ^ 2) *
              (∑ g ∈ S, (motionCount B g : ℝ) ^ 2) := hcs
        _ ≤ (2 * QdiagOn G (motionCount A)) *
              (2 * QdiagOn G (motionCount B)) := by
            exact mul_le_mul hA2 hB2 (by positivity)
              (by nlinarith [hQdiagA_nonneg])
        _ = 4 * (QdiagOn G (motionCount A) * QdiagOn G (motionCount B)) := by
            ring
    calc ∑ g ∈ S, (motionCount A g : ℝ) * (motionCount B g : ℝ)
        ≤ Real.sqrt (4 * (QdiagOn G (motionCount A) * QdiagOn G (motionCount B))) := by
          rw [← Real.sqrt_sq hnonneg]
          exact Real.sqrt_le_sqrt hsq
      _ = 2 * Real.sqrt (QdiagOn G (motionCount A) * QdiagOn G (motionCount B)) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
          norm_num
  have htrans := energy_transfer_finset G (motionCount A) (motionCount B) n C1 C2 C3
    h1 h2 h3 h4
  rw [← hdiagA, ← hdiagB] at htrans
  exact le_trans hBij htrans


/-- Corollary 4 (linearity) with the interpolated diagonal bounds:
if Q_A <= CA n^3 / L and Q_B <= CB n^3 L, then the transfer bound
gives a linear lower bound for the distance set. -/
theorem corollary4_linear_from_diagonal
    (D : Finset ℝ) (n CA CB C L QAA QBB Q : ℝ)
    (hL : 0 < L) (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hQBB : 0 ≤ QBB)
    (hQA : QAA ≤ CA * n ^ 3 / L)
    (hQB : QBB ≤ CB * n ^ 3 * L)
    (hQ : Q ≤ 2 * Real.sqrt (QAA * QBB) + C * n ^ 3)
    (hD : (n * n) ^ 2 ≤ (D.card : ℝ) * Q)
    (hn : 0 < n) (hQpos : 0 < Q)
    (hden : 0 < 2 * Real.sqrt (CA * CB) + C) :
    (D.card : ℝ) ≥ n / (2 * Real.sqrt (CA * CB) + C) := by
  have hprod : QAA * QBB ≤ CA * CB * n ^ 6 := by
    have h1 : QAA * QBB ≤ (CA * n ^ 3 / L) * (CB * n ^ 3 * L) :=
      mul_le_mul hQA hQB hQBB
        (div_nonneg (mul_nonneg hCA (pow_nonneg (le_of_lt hn) 3)) (le_of_lt hL))
    have h2 : (CA * n ^ 3 / L) * (CB * n ^ 3 * L) = CA * CB * n ^ 6 := by
      field_simp [ne_of_gt hL]
    linarith
  have hsqrt : Real.sqrt (QAA * QBB) ≤ Real.sqrt (CA * CB) * n ^ 3 := by
    have h1 : Real.sqrt (QAA * QBB) ≤ Real.sqrt (CA * CB * n ^ 6) := Real.sqrt_le_sqrt hprod
    have h2 : Real.sqrt (CA * CB * n ^ 6) = Real.sqrt (CA * CB) * n ^ 3 := by
      rw [Real.sqrt_mul (mul_nonneg hCA hCB)]
      rw [show n ^ 6 = (n ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ n ^ 3)]
    linarith
  have hQ' : Q ≤ (2 * Real.sqrt (CA * CB) + C) * n ^ 3 := by
    have h1 : Q ≤ 2 * Real.sqrt (QAA * QBB) + C * n ^ 3 := hQ
    have h2 : 2 * Real.sqrt (QAA * QBB) + C * n ^ 3 ≤
        2 * (Real.sqrt (CA * CB) * n ^ 3) + C * n ^ 3 := by linarith [hsqrt]
    have h3 : 2 * (Real.sqrt (CA * CB) * n ^ 3) + C * n ^ 3 =
        (2 * Real.sqrt (CA * CB) + C) * n ^ 3 := by ring
    linarith
  exact corollary4_linear D n CA CB C Q hQ' hD hn hQpos hden

end OMA.Erdos661
