Lean 4 formalization snapshot for Paper 2
Author: Leon Thanh Le

This archive contains nine Lean 4 source files (5,806 lines, 273,703 bytes)
that formalize the algebraic and combinatorial cores of Paper 2.

Requirements
------------
Lean 4.33.1 and a Mathlib build compatible with that version.

Checking
--------
Each file imports only Mathlib and can be checked individually:

    lean <file.lean>

with the Mathlib build directories on LEAN_PATH. No lake build is required.

Status
------
All nine files check with exit code 0. There are 0 occurrences of sorry,
0 custom axioms, and 0 uses of native_decide. The entry points depend only
on the standard axioms [propext, Classical.choice, Quot.sound].

Files
-----
Erdos661_asym_gap_product_linear.lean
Erdos661_bipartite_energy_transfer.lean
Erdos661_deg3_gap_product_linear.lean
Erdos661_divisor_sq_sum.lean
Erdos661_euler_parseval_bridge.lean
Erdos661_general_lattice_thin_unconditional.lean
Erdos661_irrational_gram_circle_four.lean
Erdos661_irrational_shift_and_gram.lean
Erdos661_thin_rectangle_unconditional.lean
