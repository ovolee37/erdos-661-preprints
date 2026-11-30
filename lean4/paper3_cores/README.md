# Companion Lean 4.33.1 Verification Cores

Four self-contained Lean 4.33.1 modules accompanying the preprint *Pinned Distance Dichotomy for All Two-Dimensional Lattices and Polynomial-Density Landau--Ramanujan Bounds* by Leon Thanh Le. Each file imports only `Mathlib` and contains no `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, or `partial`.

| File | Main results |
|---|---|
| `Core1_RationalCircumcenter.lean` | Cramer coordinates of the circumcenter; three equidistant non-collinear lattice points force a rational center; `|A| <= 2 |D(A,{b})|` for irrational `b`. |
| `Core2_SymmetricPigeonhole.lean` | Four-quadrant box bound for the translates `A + j v`; `(k+1)|A| > 4 L^2` forces `a1 - a2 = j v` with `1 <= j <= k`. |
| `Core3_MultiplicityCancellation.lean` | Exact `1/|F_m|` cancellation over `Q`; pointwise vector multiplicity `<= (ceil(L/M))^2` for `A subset [0,L)^2` and `B subset M Z^2`. |
| `Core4_GaussianDenominator.lean` | Gaussian norm multiplicativity; unit separation `N(eps u - u) >= 2 N(u) >= 2` for `eps in {-1,i,-i}`; Bezout determinant divisibility `n | det(u1,u2)` and its `q/gcd(q,2)` specialization. |

## Verification

Compile each file directly with Lean 4.33.1 (`lean` / `lean.exe`):

```text
lean -j 2 Core1_RationalCircumcenter.lean
lean -j 2 Core2_SymmetricPigeonhole.lean
lean -j 2 Core3_MultiplicityCancellation.lean
lean -j 2 Core4_GaussianDenominator.lean
```

All four files compile cleanly with exit code `0` and zero warnings; all exported theorems depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
