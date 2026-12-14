# Exact Linear Thresholds for Defining Binary Phylogenetic Trees with $r$-State Characters

Preprint and verification repository by Nathan Orlando Gowda (Universitas Padjadjaran), addressing Conjecture 7.1, Problem 7.2, and Problem 7.3 of Li and Long (`arXiv:2606.06905`, 2026) on the Semple–Steel threshold $n_r$ for defining binary phylogenetic trees with convex $r$-state characters.

## Verification Status Table

| Result in Paper | Status | Notes on Coverage |
|---|---|---|
| **Theorem 1** (Exact linear threshold $n_r = 3r + 1$ for all $r \ge 4$: $d_r(n) = \lceil(n-3)/(r-1)\rceil$ whenever $n \ge 3r+1$) | PROVEN BY HAND; CHECKED IN LEAN 4 (core combinatorics & closure); CHECKED BY COMPUTER | Parity-flipping balance DP, Even-Odd Slot lemma, even/odd-$k$ capacity theorems, threshold reduction (`BalancedPathColoring.lean`), and semidyadic closure soundness + caterpillar closure (`QuartetClosure.lean`) are formalized in Lean 4. Tree-decomposition assembly and algorithmic verification across random/extremal trees are proved in the paper and tested in Python (`verify_threshold.py`). |
| **Theorem 2** (Equitable 4-character theorem for all $m \ge 1$ internal edges) | PROVEN BY HAND; CHECKED BY COMPUTER | Proved analytically in the paper and verified in Python. Not formalized in Lean. |
| **Theorem 3** (Logarithmic lower bound $\Delta(\Gamma(Q)) \ge 4(h+1) = 4\log_2(m+3)-8$ on balanced double-binary trees $T_h$, disproving constant-degree existence in Problem 7.2) | PROVEN BY HAND; CHECKED IN LEAN 4 (depth lower bound); CHECKED BY COMPUTER | Depth lower bound formalized in `BalancedPathColoring.lean`; tree construction and full conflict-graph proof given in the paper and verified in Python. |

## Files

- [`paper/semple_steel_threshold.tex`](paper/semple_steel_threshold.tex) and [`paper/semple_steel_threshold.pdf`](paper/semple_steel_threshold.pdf): Manuscript.
- [`lean/BalancedPathColoring.lean`](lean/BalancedPathColoring.lean): Lean 4.36.0 core verification of the parity-flipping balance DP, Even-Odd Slot lemma, even/odd-$k$ capacity bounds, threshold reduction, and Problem 7.2 depth lower bound.
- [`lean/QuartetClosure.lean`](lean/QuartetClosure.lean): Lean 4.36.0 core verification of semidyadic quartet closure soundness and the caterpillar closure theorem. Does **not** formalize the full general-tree graph data structure or the equitable 4-character theorem.
- [`code/verify_threshold.py`](code/verify_threshold.py): Independent Python verification suite.

## Reproducing the Verification

```bash
lean lean/BalancedPathColoring.lean
lean lean/QuartetClosure.lean
python code/verify_threshold.py
```

## License & Disclosure

Released under the MIT License (see `LICENSE`).

AI tools were used to assist with the computations, verification code, and drafting. The author takes full responsibility for the content.
