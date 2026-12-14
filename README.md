# Exact Semple–Steel Thresholds for $r$-State Phylogenetic Characters

Companion manuscript, Lean 4 formalization, and verification scripts for:

> **Nathan Orlando Gowda**, *Exact Linear Thresholds for Defining Binary Phylogenetic Trees with $r$-State Characters* (December 2026).

## Main Results

Let $d_r(n)$ be the maximum, over all unrooted binary phylogenetic trees on $n$ leaves, of the minimum number of convex $r$-state characters required to uniquely define the tree, and let $n_r$ be the least threshold $N$ such that the Semple–Steel lower bound $d_r(n) = \lceil (n-3)/(r-1) \rceil$ holds for every $n \ge N$. Building on Bordewich–Semple (2015), Huber–Linz–Moulton–Semple (2024), Long–Wang (2025), and Li–Long (2026), we resolve all three open questions of Li and Long (`arXiv:2606.06905`):

1. **Exact Threshold ($n_r = 3r + 1$ for all $r \ge 4$):** Whenever $n \ge 3r + 1$, an explicit linear-time construction partitions the $m = n - 3$ internal edges of any binary phylogenetic tree into $k = \lceil m/(r-1) \rceil$ matchings of size at most $r - 1$ whose displayed $r$-state characters have semidyadic quartet closure equal to $\mathcal{Q}(T)$, uniquely defining $T$. This settles Conjecture 7.1 and Problem 7.3 with the sharp constant $C = 3$.
2. **Equitable Four-Character Theorem:** Every binary phylogenetic tree with $m \ge 1$ internal edges admits an equitable 4-partition of its internal edges (block sizes in $\{\lfloor m/4 \rfloor, \lceil m/4 \rceil\}$) whose four displayed characters define $T$ via semidyadic closure, sharpening Huber–Moulton–Steel (2005).
3. **Logarithmic Lower Bound for Edge-Quartet Conflict Graphs:** On balanced double-binary trees $T_h$ with $n = 2^{h+3}$ leaves ($m = 2^{h+3} - 3$), every edge-quartet certificate $Q$ satisfies $\Delta(\Gamma(Q)) \ge 4(h+1) = 4\log_2(m+3) - 8$, refuting Problem 7.2 and showing that the $O(\log m)$ conflict degree of Li–Long is asymptotically tight.

## Repository Structure

```
paper/
  semple_steel_threshold.tex   LaTeX source of the manuscript
  semple_steel_threshold.pdf   Compiled PDF
lean/
  BalancedPathColoring.lean    Lean 4 formalization of the parity-flipping balance DP,
                               Even-Odd Slot lemma, even/odd-k capacity theorems,
                               threshold reduction, and Problem 7.2 depth lower bound
  QuartetClosure.lean          Lean 4 formalization of semidyadic closure soundness and
                               the universal caterpillar closure theorem
code/
  verify_threshold.py          Independent Python implementation and verification suite
```

## Reproducing the Verification

Requires Lean 4 (tested with `v4.36.0`) and Python 3:

```bash
lean lean/BalancedPathColoring.lean
lean lean/QuartetClosure.lean
python code/verify_threshold.py
```

## License

MIT License (see `LICENSE`).
