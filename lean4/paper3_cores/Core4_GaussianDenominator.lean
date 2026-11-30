import Mathlib

/-!
Gaussian norm multiplicativity, unit separation, and sublattice
determinant divisibility

Scope note: the determinant divisibility is proved in the Bezout form
`n ∣ det(u1,u2)` from `gcd(gcd(P1,P2), n) = 1` and `n ∣ P·u1`,
`n ∣ P·u2`.  The specialization `q' = q / gcd(q,2)` is
`gaussian_denominator_det`.  The general claim `q ∣ det(u1,u2)` for an
arbitrary `q` is not asserted.

Fully proved:

* the norm multiplicativity `N(z w) = N(z) N(w)` for Gaussian integers,
* the unit separation `N(εu - u) ≥ 2 N(u) ≥ 2` for every non-trivial
  unit `ε ∈ {-1, i, -i}` and every `u ≠ 0`.
-/

namespace Core4

/-- The Gaussian norm `N(a,b) = a^2 + b^2`. -/
def N (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + z.2 ^ 2

/-- Multiplication in `ℤ[i]`, explicitly on pairs. -/
def mul (z w : ℤ × ℤ) : ℤ × ℤ :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- The unit `i` as the rotation `(a,b) → (-b,a)`. -/
def rot (z : ℤ × ℤ) : ℤ × ℤ := (-z.2, z.1)

/-- The unit `-i` as the rotation `(a,b) → (b,-a)`. -/
def rotNeg (z : ℤ × ℤ) : ℤ × ℤ := (z.2, -z.1)

/-- Norm multiplicativity. -/
theorem norm_mul (z w : ℤ × ℤ) : N (mul z w) = N z * N w := by
  dsimp [N, mul]
  ring

/-- `N(u) ≥ 1` for `u ≠ 0`. -/
theorem norm_pos (u : ℤ × ℤ) (hu : u ≠ 0) : 1 ≤ N u := by
  rcases u with ⟨a, b⟩
  dsimp [N] at *
  by_contra h
  push Not at h
  have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  exact hu (by simp [ha, hb])

/-- Unit separation for `ε = i`. -/
theorem unit_sep_rot (u : ℤ × ℤ) (hu : u ≠ 0) :
    2 * N u ≤ N (rot u - u) := by
  rcases u with ⟨a, b⟩
  dsimp [N, rot] at *
  nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]

/-- Unit separation for `ε = -i`. -/
theorem unit_sep_rotNeg (u : ℤ × ℤ) (hu : u ≠ 0) :
    2 * N u ≤ N (rotNeg u - u) := by
  rcases u with ⟨a, b⟩
  dsimp [N, rotNeg] at *
  nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]

/-- Unit separation for `ε = -1`. -/
theorem unit_sep_neg (u : ℤ × ℤ) (hu : u ≠ 0) :
    2 * N u ≤ N (-u - u) := by
  rcases u with ⟨a, b⟩
  dsimp [N] at *
  nlinarith [sq_nonneg a, sq_nonneg b]

/-- Summary: every non-trivial unit gives distance at least `√2`, i.e.
`N ≥ 2 N(u) ≥ 2`. -/
theorem unit_separation (u : ℤ × ℤ) (hu : u ≠ 0) :
    (2 * N u ≤ N (rot u - u)) ∧
    (2 * N u ≤ N (rotNeg u - u)) ∧
    (2 * N u ≤ N (-u - u)) ∧
    2 ≤ N (rot u - u) := by
  refine ⟨unit_sep_rot u hu, unit_sep_rotNeg u hu, unit_sep_neg u hu, ?_⟩
  have h1 : 1 ≤ N u := norm_pos u hu
  have h2 := unit_sep_rot u hu
  nlinarith

/-- The scalar product `P · u`. -/
def dot (P u : ℤ × ℤ) : ℤ := P.1 * u.1 + P.2 * u.2

/-- The determinant `det(u1,u2)`. -/
def det (u1 u2 : ℤ × ℤ) : ℤ := u1.1 * u2.2 - u1.2 * u2.1

/-- Determinant divisibility (Bezout): from `gcd(p1,p2,n) = 1`,
`n ∣ P·u1` and `n ∣ P·u2`, one gets `n ∣ det(u1,u2)`. -/
theorem dvd_det_of_dvd_dot (n : ℤ) (P u1 u2 : ℤ × ℤ)
    (hcop : Int.gcd (Int.gcd P.1 P.2 : ℤ) n = 1)
    (h1 : n ∣ dot P u1) (h2 : n ∣ dot P u2) :
    n ∣ det u1 u2 := by
  obtain ⟨p1, p2⟩ := P
  have hg := Int.gcd_eq_gcd_ab p1 p2
  have hh := Int.gcd_eq_gcd_ab (Int.gcd p1 p2 : ℤ) n
  rw [hcop, Nat.cast_one] at hh
  have hp1 : n ∣ p1 * det u1 u2 := by
    have e : p1 * det u1 u2 = dot (p1, p2) u1 * u2.2 - dot (p1, p2) u2 * u1.2 := by
      simp only [dot, det]
      ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have hp2 : n ∣ p2 * det u1 u2 := by
    have e : p2 * det u1 u2 = dot (p1, p2) u2 * u1.1 - dot (p1, p2) u1 * u2.1 := by
      simp only [dot, det]
      ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_left h1 _)
  have key : det u1 u2 =
      (Int.gcdA p1 p2 * Int.gcdA (Int.gcd p1 p2 : ℤ) n) * (p1 * det u1 u2) +
      (Int.gcdB p1 p2 * Int.gcdA (Int.gcd p1 p2 : ℤ) n) * (p2 * det u1 u2) +
      (Int.gcdB (Int.gcd p1 p2 : ℤ) n * det u1 u2) * n := by
    linear_combination det u1 u2 * hh +
      det u1 u2 * Int.gcdA (Int.gcd p1 p2 : ℤ) n * hg
  rw [key]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right hp1 _) (dvd_mul_of_dvd_right hp2 _))
    (dvd_mul_left n _)

/-- Specialization to `q' = q / gcd(q,2)`: for `gcd(p1,p2,q') = 1` and
`q' ∣ P·u1`, `q' ∣ P·u2`, one gets `q' ∣ det(u1,u2)`. -/
theorem gaussian_denominator_det (q : ℤ) (P u1 u2 : ℤ × ℤ)
    (hcop : Int.gcd (Int.gcd P.1 P.2 : ℤ) (q / (Int.gcd q 2 : ℤ)) = 1)
    (h1 : q / (Int.gcd q 2 : ℤ) ∣ dot P u1)
    (h2 : q / (Int.gcd q 2 : ℤ) ∣ dot P u2) :
    q / (Int.gcd q 2 : ℤ) ∣ det u1 u2 :=
  dvd_det_of_dvd_dot _ P u1 u2 hcop h1 h2

end Core4
