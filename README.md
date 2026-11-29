# Distinct Distances for Dense Lattice Subsets, Bipartite Energy Transfer, and Verified Lean 4 Cores (Erdős Problem #661)

[![Paper 1 DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24649528.svg)](https://doi.org/10.5281/zenodo.24649528)
[![Paper 2 DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24649574.svg)](https://doi.org/10.5281/zenodo.24649574)
[![License: CC BY 4.0](https://img.shields.io/badge/License-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)

**Author:** Leon Thanh Le  
**Date:** November 29, 2026

This repository hosts the two companion preprints, reproducible LaTeX sources, and nine independently compiled Lean 4.33.1 formalization files archived on Zenodo concerning the bipartite (one-sided) Erdős distinct-distances problem ([Erdős Problem #661](https://www.erdosproblems.com/661)).

---

## Published Preprints (Zenodo)

### Paper 1 — *Optimal One-Sided Distinct Distances for Dense Subsets of Rank-Two Lattices*
- **PDF:** [`paper1/paper1_Leon_Thanh_Le.pdf`](paper1/paper1_Leon_Thanh_Le.pdf) (46 pages, 1 figure)
- **LaTeX Source:** [`paper1/source/`](paper1/source/) (`main.tex`, `intro.tex`, `part_a.tex`, `part_b.tex`, `part_c.tex`, `main.bbl`)
- **Zenodo Record (v1):** https://zenodo.org/records/24649528
- **Version DOI:** [`10.5281/zenodo.24649528`](https://doi.org/10.5281/zenodo.24649528) (Concept DOI: [`10.5281/zenodo.24649527`](https://doi.org/10.5281/zenodo.24649527))

**Main results:**
- For $A \subseteq [0,L)^2 \cap \mathbb{Z}^2$ with $|A| \ge \alpha L^2$ and **every** $B \subset \mathbb{R}^2$ with $|B| = L^2$,
  $$|D(A,B)| \ge c(\alpha,\varepsilon)\,\frac{L^2}{(\ln L)^{1/2+\varepsilon}},$$
  matching the Landau–Ramanujan exponent $1/2$ up to $\varepsilon$.
- A direct corollary gives $|D(A,B)| \ge c\,L^2 / (\ln L)^{3/5+\eta}$ for $0 < \eta < \ln 2 - 3/5$.
- For general rank-two lattices and lattice boxes of aspect ratio $\rho = L_2/L_1 \ge 1$, three regimes cover the rational Gram case:
  1. $\rho \le (\ln n)^{3/2-\delta}$: exponent $1/2 + \varepsilon$ (ineffective threshold due to Hecke–Siegel–Walfisz);
  2. $(\ln n)^{3/2-\delta} < \rho < (\ln n)^{5/2}$: exponent $\ln 2 + \varepsilon$ (fully effective);
  3. $\rho \ge (\ln n)^{5/2}$: exponent $1/2$ (fully effective; linear for $\rho \ge (\ln n)^3$).
- The irrational Gram case is linear ($\Omega(n)$) for all aspect ratios.

---

### Paper 2 — *Bipartite Energy Transfer, Irrational GAP Products, and Verified Lean 4 Cores for the Erdős Distinct-Distances Problem*
- **PDF:** [`paper2/paper2_Leon_Thanh_Le.pdf`](paper2/paper2_Leon_Thanh_Le.pdf) (13 pages)
- **LaTeX Source:** [`paper2/source/`](paper2/source/) (`main.tex`, `main.bbl`)
- **Lean 4.33.1 Cores:** [`lean4/`](lean4/) (9 standalone `.lean` files, 5,806 lines, 273,703 bytes, `0 sorry`)
- **Zenodo Record (v1):** https://zenodo.org/records/24649574
- **Version DOI:** [`10.5281/zenodo.24649574`](https://doi.org/10.5281/zenodo.24649574) (Concept DOI: [`10.5281/zenodo.24649573`](https://doi.org/10.5281/zenodo.24649573))

**Main results:**
- **Part I:** Positive-density and structural foundations on $\mathbb{Z}[i]$, all rectangles and rank-two lattice parallelograms, three-scale multi-strip GAPs in $\mathbb{Z}^2$ (including the AP-free regime), and a bipartite bisector symmetry bound.
- **Part II:** Bipartite energy-transfer inequality $Q_{\neq 0}(A,B) \le 2\sqrt{Q_A Q_B} + C n^3$ and linear two-dimensional corollaries.
- **Part III:** Linear distinct-distance bounds for irrational GAP products in degree $\ge 3$, in the asymmetric case, and in rank $d$.
- **Part IV:** Lean 4.33.1 formalization snapshot of nine algebraic and combinatorial cores (`9/9 EXIT=0`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only). Analytic number-theoretic inputs are cited rather than formalized.

---

## Lean 4.33.1 Verification

All nine files in [`lean4/`](lean4/) compile independently as single files against Lean `v4.33.1` + Mathlib with zero `sorry` and only the standard axioms `[propext, Classical.choice, Quot.sound]` (see [`lean4/README_LEAN4.txt`](lean4/README_LEAN4.txt)):

| File | Description |
|---|---|
| `Erdos661_divisor_sq_sum.lean` | Divisor-square sum and Cauchy–Schwarz collision bounds |
| `Erdos661_euler_parseval_bridge.lean` | Euler–Parseval bridge and finite Fourier identities |
| `Erdos661_thin_rectangle_unconditional.lean` | Unconditional linear distinct distances on thin $\mathbb{Z}^2$ rectangles |
| `Erdos661_general_lattice_thin_unconditional.lean` | Unconditional linear distinct distances on thin rank-two lattices |
| `Erdos661_irrational_shift_and_gram.lean` | Irrational shift and Gram-matrix collision reductions |
| `Erdos661_irrational_gram_circle_four.lean` | Four-point circle rigidity for irrational Gram matrices |
| `Erdos661_bipartite_energy_transfer.lean` | Bipartite energy-transfer inequality and combinatorial cores |
| `Erdos661_deg3_gap_product_linear.lean` | Linear distinct distances for degree-$\ge 3$ irrational GAP products |
| `Erdos661_asym_gap_product_linear.lean` | Linear distinct distances for asymmetric irrational GAP products |

With `LEAN_PATH` pointing to a prebuilt Mathlib `.olean` installation for Lean 4.33.1:

```bash
lean lean4/<file.lean>
```

---

## Reproducing the PDFs

Each `source/` folder contains a pre-generated `main.bbl` matching the Zenodo archive:

```bash
cd paper1/source && pdflatex main.tex && pdflatex main.tex
cd paper2/source && pdflatex main.tex && pdflatex main.tex
```

---

## Disclosure

Generative AI language models were used to assist with proof exploration, Lean 4 formalization, adversarial verification, exposition, and LaTeX preparation, alongside Python and SymPy scripts for checking exponent balances and bibliographic metadata. All nine Lean 4.33.1 files compile independently with zero `sorry` and depend only on the standard axioms. The author assumes full responsibility for all mathematical statements, proofs, and references.

---

## Citation

```bibtex
@misc{le2026onesided,
  author       = {Le, Leon Thanh},
  title        = {Optimal One-Sided Distinct Distances for Dense Subsets of Rank-Two Lattices},
  year         = {2026},
  month        = nov,
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24649528},
  url          = {https://doi.org/10.5281/zenodo.24649528}
}

@misc{le2026energy,
  author       = {Le, Leon Thanh},
  title        = {Bipartite Energy Transfer, Irrational GAP Products, and Verified Lean 4 Cores for the Erd\H{o}s Distinct-Distances Problem},
  year         = {2026},
  month        = nov,
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24649574},
  url          = {https://doi.org/10.5281/zenodo.24649574}
}
```

## License

This repository and all included preprints, LaTeX sources, and Lean 4 files are licensed under the **Creative Commons Attribution 4.0 International (CC BY 4.0)** license. See [`LICENSE`](LICENSE).
