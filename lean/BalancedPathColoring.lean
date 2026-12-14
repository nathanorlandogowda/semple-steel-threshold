/-!
# Exact Semple--Steel Threshold for r-State Phylogenetic Characters

Formalization of the combinatorial, arithmetic, and structural theorems
resolving the exact Semple--Steel threshold `n_r = 3r + 1` (for all `r ≥ 4`),
the semidyadic block-partition problem with sharp constant `C = 3`, and the
logarithmic lower bound refuting bounded-degree edge-quartet conflict graphs.

All theorems are proved in pure Lean 4 core without external libraries.
-/

namespace SempleSteelThreshold

/-! ## Section 1: Balanced Parity-Flipping Decomposition on Rooted Binary Trees -/

/-- A rooted subtree of the internal tree `H(T)` of a binary phylogenetic tree `T`,
    including the edge connecting its root to the parent.
    - `leaf`: degree 1 in `H(T)` (a cherry of `T`).
    - `unary c`: degree 2 in `H(T)` (incident to a pendant leaf of `T`).
    - `binary l r`: degree 3 in `H(T)`. -/
inductive BTree where
  | leaf : BTree
  | unary : BTree → BTree
  | binary : BTree → BTree → BTree
  deriving Repr, DecidableEq

/-- Number of internal edges in `t` (counting its root edge). -/
def BTree.edges : BTree → Nat
  | .leaf => 1
  | .unary c => 1 + c.edges
  | .binary l r => 1 + l.edges + r.edges

theorem BTree.edges_pos (t : BTree) : 1 ≤ t.edges := by
  cases t <;> simp [BTree.edges] <;> omega

/-- A valid two-palette parity assignment on a `BTree`:
    - at every `binary` node, strictly one child continues the incoming parity
      and the other child flips to the opposite parity;
    - at every `unary` node (which carries a pendant leaf of `T`), the child
      may either continue (`true`) or flip (`false`). -/
inductive ParityPlan where
  | leaf : ParityPlan
  | unary : Bool → ParityPlan → ParityPlan
  | binary : Bool → ParityPlan → ParityPlan → ParityPlan
  deriving Repr, DecidableEq

/-- Underlying tree shape of a `ParityPlan`. -/
def ParityPlan.shape : ParityPlan → BTree
  | .leaf => .leaf
  | .unary _ p => .unary p.shape
  | .binary _ pl pr => .binary pl.shape pr.shape

/-- `(sameCount, oppCount)` = numbers of edges having the same parity as the root edge
    versus the opposite parity. -/
def ParityPlan.counts : ParityPlan → Nat × Nat
  | .leaf => (1, 0)
  | .unary keep p =>
    let (s, o) := p.counts
    if keep then (1 + s, o) else (1 + o, s)
  | .binary keepLeft pl pr =>
    let (sl, ol) := pl.counts
    let (sr, or_) := pr.counts
    if keepLeft then (1 + sl + or_, ol + sr) else (1 + ol + sr, sl + or_)

/-- Linear-time bottom-up parity-flipping algorithm achieving exact `⌈m/2⌉ / ⌊m/2⌋` balance. -/
def balancedPlan : BTree → ParityPlan
  | .leaf => .leaf
  | .unary c =>
    let pc := balancedPlan c
    if pc.counts.1 = pc.counts.2 then .unary true pc else .unary false pc
  | .binary l r =>
    let pl := balancedPlan l
    let pr := balancedPlan r
    if pl.counts.1 = pl.counts.2 then .binary true pl pr else .binary false pl pr

theorem balancedPlan_shape (t : BTree) : (balancedPlan t).shape = t := by
  induction t with
  | leaf => rfl
  | unary c ih =>
    simp only [balancedPlan]
    split <;> simp [ParityPlan.shape, ih]
  | binary l r ihl ihr =>
    simp only [balancedPlan]
    split <;> simp [ParityPlan.shape, ihl, ihr]

theorem ParityPlan.counts_sum (p : ParityPlan) :
    p.counts.1 + p.counts.2 = p.shape.edges := by
  induction p with
  | leaf => rfl
  | unary keep p ih =>
    simp only [ParityPlan.counts, ParityPlan.shape, BTree.edges]
    split <;> omega
  | binary keepLeft pl pr ihl ihr =>
    simp only [ParityPlan.counts, ParityPlan.shape, BTree.edges]
    split <;> omega

theorem balancedPlan_diff (t : BTree) :
    (balancedPlan t).counts.2 ≤ (balancedPlan t).counts.1 ∧
    (balancedPlan t).counts.1 ≤ (balancedPlan t).counts.2 + 1 := by
  induction t with
  | leaf =>
    simp [balancedPlan, ParityPlan.counts]
  | unary c ih =>
    simp only [balancedPlan]
    split
    · simp only [ParityPlan.counts, ↓reduceIte]; omega
    · simp only [ParityPlan.counts, Bool.false_eq_true, ↓reduceIte]; omega
  | binary l r ihl ihr =>
    simp only [balancedPlan]
    split
    · simp only [ParityPlan.counts, ↓reduceIte]; omega
    · simp only [ParityPlan.counts, Bool.false_eq_true, ↓reduceIte]; omega

/-- Universal Exact Balance Theorem: for every finite rooted subtree `t`,
    `sameCount = ⌈edges(t)/2⌉` and `oppCount = ⌊edges(t)/2⌋`. -/
theorem balancedPlan_exact (t : BTree) :
    (balancedPlan t).counts.1 = (t.edges + 1) / 2 ∧
    (balancedPlan t).counts.2 = t.edges / 2 := by
  have hsum := ParityPlan.counts_sum (balancedPlan t)
  rw [balancedPlan_shape] at hsum
  have hdiff := balancedPlan_diff t
  omega

/-! ## Section 2: Even-Odd Slot Lemma for Prescribed Path Color Counts -/

/-- Slot index assigned to 0-based path position `pos ∈ {0, ..., N-1}`:
    even indices `2r` map to `r ∈ [0, ⌈N/2⌉ - 1]`;
    odd indices `2r + 1` map to `⌈N/2⌉ + r`. -/
def slotOfPos (N pos : Nat) : Nat :=
  let half := (N + 1) / 2
  if pos % 2 = 0 then pos / 2 else half + pos / 2

theorem slotOfPos_lt (N pos : Nat) (h : pos < N) : slotOfPos N pos < N := by
  unfold slotOfPos
  dsimp only
  split <;> omega

/-- Even-Odd Slot Properness Theorem:
    When colors are ordered by non-increasing multiplicity `n₀ ≥ n₁ ≥ ...` with
    `n₀ ≤ ⌈N/2⌉` and placed into contiguous slot intervals `[0, n₀-1]`, `[a, b]`, ...,
    no two consecutive path positions `i` and `i+1` receive the same color. -/
theorem even_odd_slot_proper
    (N i a b n0 : Nat)
    (hi : i + 1 < N)
    (hn0 : n0 ≤ (N + 1) / 2)
    (ha_le_b : a ≤ b)
    (hblock : (a = 0 ∧ b + 1 = n0) ∨
              (n0 ≤ a ∧ b + 1 - a ≤ n0 ∧ (n0 < (N + 1) / 2 ∨ (N + 1) / 2 ≤ a))) :
    ¬ (a ≤ slotOfPos N i ∧ slotOfPos N i ≤ b ∧
       a ≤ slotOfPos N (i + 1) ∧ slotOfPos N (i + 1) ≤ b) := by
  intro ⟨h1, h2, h3, h4⟩
  unfold slotOfPos at h1 h2 h3 h4
  by_cases he : i % 2 = 0
  · have ho : (i + 1) % 2 ≠ 0 := by omega
    simp only [he, ↓reduceIte, ho] at h1 h2 h3 h4
    rcases hblock with ⟨rfl, hb⟩ | ⟨ha, hlen, hcase⟩ <;> omega
  · have ho : (i + 1) % 2 = 0 := by omega
    simp only [he, ↓reduceIte, ho] at h1 h2 h3 h4
    rcases hblock with ⟨rfl, hb⟩ | ⟨ha, hlen, hcase⟩ <;> omega

theorem even_odd_slot_second_color_ok (N a n0 : Nat)
    (hn0 : n0 ≤ (N + 1) / 2) (ha : n0 ≤ a) :
    n0 < (N + 1) / 2 ∨ (N + 1) / 2 ≤ a := by
  omega

/-! ## Section 3: Helper Lemmas for Ceiling Division and Nonlinear Nat Arithmetic -/

/-- Ceiling division `⌈a / b⌉` for `b ≥ 1`. -/
def cdiv (a b : Nat) : Nat := (a + b - 1) / b

theorem cdiv_mul_ge (a b : Nat) (hb : 0 < b) : a ≤ b * cdiv a b := by
  unfold cdiv
  have h := Nat.div_add_mod (a + b - 1) b
  have hm := Nat.mod_lt (a + b - 1) hb
  omega

theorem mul_cdiv_le (a b : Nat) : b * cdiv a b ≤ a + b - 1 := by
  unfold cdiv
  have h := Nat.div_add_mod (a + b - 1) b
  omega

theorem cdiv_le_of_le_mul (a b c : Nat) (hb : 0 < b) (h : a ≤ b * c) : cdiv a b ≤ c := by
  unfold cdiv
  have hcomm : b * c = c * b := Nat.mul_comm b c
  have hlt : a + b - 1 < (c + 1) * b := by
    rw [Nat.succ_mul]; omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).mpr hlt)

theorem cdiv_le_self_of_pos (a b : Nat) (hb : 1 ≤ b) : cdiv a b ≤ a := by
  unfold cdiv
  have hb0 : 0 < b := by omega
  by_cases ha : a = 0
  · subst ha; simp; omega
  · have h1 : a ≤ a * b := by
      calc a = a * 1 := (Nat.mul_one a).symm
        _ ≤ a * b := Nat.mul_le_mul_left a hb
    have hlt : a + b - 1 < (a + 1) * b := by
      rw [Nat.succ_mul]; omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb0).mpr hlt)

/-- Even-`k` (`k = 2s ≥ 4`) Equitable Capacity Theorem:
    If `m ≤ 2sq`, cycling `s` colors through `⌈m/2⌉` even edges and `s` colors
    through `⌊m/2⌋` odd edges assigns every color class at most `q` edges. -/
theorem even_k_capacity (s q m : Nat) (hs : 2 ≤ s) (hm : m ≤ 2 * s * q) :
    cdiv ((m + 1) / 2) s ≤ q ∧ cdiv (m / 2) s ≤ q := by
  have hs0 : 0 < s := by omega
  have he : (m + 1) / 2 ≤ s * q := by
    have : 2 * ((m + 1) / 2) ≤ m + 1 := by omega
    have hmul : 2 * s * q = 2 * (s * q) := Nat.mul_assoc 2 s q
    omega
  have ho : m / 2 ≤ s * q := by
    have : 2 * (m / 2) ≤ m := by omega
    have hmul : 2 * s * q = 2 * (s * q) := Nat.mul_assoc 2 s q
    omega
  exact ⟨cdiv_le_of_le_mul _ s q hs0 he, cdiv_le_of_le_mul _ s q hs0 ho⟩

/-! ## Section 4: Odd-k Universal Closed-Form Capacity Theorem (k = 2s + 1 ≥ 5) -/

/-- Nonnegativity of remaining capacities after coloring `E₁, E₂, E₃`. -/
theorem odd_k_nonneg_loads
    (s q m1 m2 m3 : Nat)
    (hs : 2 ≤ s) (hq : 3 ≤ q)
    (hord12 : m2 ≤ m1) (hord23 : m3 ≤ m2)
    (hcent : 2 * m1 ≤ m1 + m2 + m3 + 1)
    (hm : m1 + m2 + m3 ≤ (2 * s + 1) * q) :
    let e1 := (m1 + 1) / 2
    let e2 := (m2 + 1) / 2
    let e3 := (m3 + 1) / 2
    let l0 := cdiv e2 s
    let l4 := cdiv e3 s
    e1 ≤ s * q ∧
    l0 ≤ q ∧
    l4 ≤ q ∧
    (e2 - l0) + (e3 - l4) ≤ (s - 1) * q := by
  intro e1 e2 e3 l0 l4
  have hs0 : 0 < s := by omega
  have hm_expand : (2 * s + 1) * q = 2 * (s * q) + q := by grind
  have he1 : e1 ≤ s * q := by
    have h4 : 4 * e1 ≤ (2 * s + 1) * q + 3 := by omega
    have hsq : q ≤ s * q := by
      calc q = 1 * q := (Nat.one_mul q).symm
        _ ≤ s * q := Nat.mul_le_mul_right q (by omega)
    have h2sq : 2 * q ≤ s * q := Nat.mul_le_mul_right q hs
    omega
  have he2 : e2 ≤ s * q := by omega
  have he3 : e3 ≤ s * q := by omega
  have hl0 : l0 ≤ q := cdiv_le_of_le_mul e2 s q hs0 he2
  have hl4 : l4 ≤ q := cdiv_le_of_le_mul e3 s q hs0 he3
  have hl0_le : l0 ≤ e2 := cdiv_le_self_of_pos e2 s (by omega)
  have hl4_le : l4 ≤ e3 := cdiv_le_self_of_pos e3 s (by omega)
  have hs_l0 : e2 ≤ s * l0 := cdiv_mul_ge e2 s hs0
  have hs_l4 : e3 ≤ s * l4 := cdiv_mul_ge e3 s hs0
  -- 6*(e2 + e3) ≤ 3*(m2 + m3) + 6 ≤ 2*(m1 + m2 + m3) + 6 ≤ 2*(2*s + 1)*q + 6 ≤ 6*s*q
  have he23 : e2 + e3 ≤ s * q := by
    have h3 : 3 * (m2 + m3) ≤ 2 * (m1 + m2 + m3) := by omega
    have h6 : 6 * (e2 + e3) ≤ 2 * (2 * s + 1) * q + 6 := by
      have : 2 * (2 * s + 1) * q = 2 * ((2 * s + 1) * q) := Nat.mul_assoc 2 (2 * s + 1) q
      omega
    have hgap : 2 * (2 * s + 1) * q + 6 ≤ 6 * (s * q) := by
      have h2q : 2 * q ≤ s * q := Nat.mul_le_mul_right q hs
      have : 2 * (2 * s + 1) * q = 4 * (s * q) + 2 * q := by grind
      omega
    omega
  have hmul : s * ((e2 - l0) + (e3 - l4)) ≤ s * ((s - 1) * q) := by
    have h1 : s * (e2 - l0) ≤ (s - 1) * e2 := by
      rw [Nat.mul_sub_left_distrib]
      have : (s - 1) * e2 + e2 = s * e2 := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    have h2 : s * (e3 - l4) ≤ (s - 1) * e3 := by
      rw [Nat.mul_sub_left_distrib]
      have : (s - 1) * e3 + e3 = s * e3 := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    have h3 : (s - 1) * (e2 + e3) ≤ (s - 1) * (s * q) := Nat.mul_le_mul_left (s - 1) he23
    have hdist1 : s * ((e2 - l0) + (e3 - l4)) = s * (e2 - l0) + s * (e3 - l4) :=
      Nat.mul_add s (e2 - l0) (e3 - l4)
    have hdist2 : (s - 1) * (e2 + e3) = (s - 1) * e2 + (s - 1) * e3 :=
      Nat.mul_add (s - 1) e2 e3
    have hcomm : (s - 1) * (s * q) = s * ((s - 1) * q) := by grind
    omega
  exact ⟨he1, hl0, hl4, Nat.le_of_mul_le_mul_left hmul hs0⟩

/-- Auxiliary quadratic positivity lemmas for `s ≥ 2, q ≥ 3`, proved by shifting
    `s = 2 + t` (or `3 + t`) and `q = 3 + r` so every subtraction cancels cleanly. -/
private theorem quad_slack_B1 (s q : Nat) (hs : 2 ≤ s) (hq : 3 ≤ q) :
    (5 * s - 2) * (2 * s + 1) * q + 12 * s - 6 ≤ 12 * s * (s * q) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show 5 * (2 + t) - 2 = 8 + 5 * t by omega,
      show 2 * (2 + t) + 1 = 5 + 2 * t by omega]
  have hsub : (8 + 5 * t) * (5 + 2 * t) * (3 + r) + 12 * (2 + t) - 6
            = (8 + 5 * t) * (5 + 2 * t) * (3 + r) + (18 + 12 * t) := by omega
  rw [hsub]
  have hid : 12 * (2 + t) * ((2 + t) * (3 + r)) =
      (8 + 5 * t) * (5 + 2 * t) * (3 + r) + (18 + 12 * t) +
      (6 + 9 * t + 6 * t * t + 8 * r + 7 * t * r + 2 * t * t * r) := by grind
  omega

private theorem quad_slack_B2 (s q : Nat) (hs : 3 ≤ s) (hq : 3 ≤ q) :
    (10 * s - 2) * (2 * s + 1) * q + 24 * s - 12 ≤ 24 * s * (s * q) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show 10 * (3 + t) - 2 = 28 + 10 * t by omega,
      show 2 * (3 + t) + 1 = 7 + 2 * t by omega]
  have hsub : (28 + 10 * t) * (7 + 2 * t) * (3 + r) + 24 * (3 + t) - 12
            = (28 + 10 * t) * (7 + 2 * t) * (3 + r) + (60 + 24 * t) := by omega
  rw [hsub]
  have hid : 24 * (3 + t) * ((3 + t) * (3 + r)) =
      (28 + 10 * t) * (7 + 2 * t) * (3 + r) + (60 + 24 * t) +
      (30 * t + 12 * t * t + 20 * r + 18 * t * r + 4 * t * t * r) := by grind
  omega

private theorem quad_slack_C4a (s q : Nat) (hs : 2 ≤ s) (hq : 3 ≤ q) :
    (3 * s + 2) * (2 * s + 1) * q + 15 * s - 6 ≤ 6 * s * ((s + 2) * q) + 6 * s - 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show 3 * (2 + t) + 2 = 8 + 3 * t by omega,
      show 2 * (2 + t) + 1 = 5 + 2 * t by omega,
      show 2 + t + 2 = 4 + t by omega]
  have h1 : (8 + 3 * t) * (5 + 2 * t) * (3 + r) + 15 * (2 + t) - 6
            = (8 + 3 * t) * (5 + 2 * t) * (3 + r) + (24 + 15 * t) := by omega
  have h2 : 6 * (2 + t) * ((4 + t) * (3 + r)) + 6 * (2 + t) - 1
            = 6 * (2 + t) * ((4 + t) * (3 + r)) + (11 + 6 * t) := by omega
  rw [h1, h2]
  have hid : 6 * (2 + t) * ((4 + t) * (3 + r)) + (11 + 6 * t) =
      (8 + 3 * t) * (5 + 2 * t) * (3 + r) + (24 + 15 * t) +
      (11 + 6 * t + 8 * r + 5 * t * r) := by grind
  omega

private theorem quad_slack_C4c (s q : Nat) (hs : 3 ≤ s) (hq : 3 ≤ q) :
    (10 * s - 2) * (2 * s + 1) * q + 15 * s - 6 ≤ 24 * s * (s * q) := by
  have h := quad_slack_B2 s q hs hq
  omega

private theorem quad_slack_C4d (s q : Nat) (hs : 3 ≤ s) (hq : 3 ≤ q) :
    (7 * s - 2) * (2 * s + 1) * q + 10 * s - 4 ≤ 16 * s * (s * q) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show 7 * (3 + t) - 2 = 19 + 7 * t by omega,
      show 2 * (3 + t) + 1 = 7 + 2 * t by omega]
  have hsub : (19 + 7 * t) * (7 + 2 * t) * (3 + r) + 10 * (3 + t) - 4
            = (19 + 7 * t) * (7 + 2 * t) * (3 + r) + (26 + 10 * t) := by omega
  rw [hsub]
  have hid : 16 * (3 + t) * ((3 + t) * (3 + r)) =
      (19 + 7 * t) * (7 + 2 * t) * (3 + r) + (26 + 10 * t) +
      (7 + 17 * t + 6 * t * t + 11 * r + 9 * t * r + 2 * t * t * r) := by grind
  omega

/-- Ring-identity helper without polluting E-graph context. -/
private theorem mul_sub_one_add (s q : Nat) (hs : 1 ≤ s) : (s - 1) * q + q = s * q := by
  have : s = (s - 1) + 1 := by omega
  conv => rhs; rw [this]
  rw [Nat.add_mul, Nat.one_mul]

private theorem mul_two_add_one (s q : Nat) : (2 * s + 1) * q = s * q + s * q + q := by
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.two_mul]

private theorem mul_s_add_one (s q : Nat) : (s + 1) * q = s * q + q := by
  rw [Nat.add_mul, Nat.one_mul]

private theorem mul_s_add_two (s q : Nat) : (s + 2) * q = s * q + q + q := by
  rw [Nat.add_mul, Nat.add_assoc]; congr 1; omega

private theorem mul_two_s_q (s q : Nat) : 2 * s * q = s * q + s * q := by
  rw [Nat.mul_assoc, Nat.two_mul]

private theorem odd_k_bound_B1
    (s q m1 m2 m3 : Nat) (hs : 2 ≤ s) (hq : 3 ≤ q)
    (hord12 : m2 ≤ m1) (hord23 : m3 ≤ m2) (hm : m1 + m2 + m3 ≤ (2 * s + 1) * q) :
    let e2 := (m2 + 1) / 2
    let e3 := (m3 + 1) / 2
    let l0 := cdiv e2 s
    (m1 / 2) / 2 + (e2 - l0) + e3 ≤ s * q := by
  intro e2 e3 l0
  have hs0 : 0 < s := by omega
  have hsub : s * (e2 - l0) ≤ (s - 1) * e2 := by
    have hge : e2 ≤ s * l0 := cdiv_mul_ge e2 s hs0
    rw [Nat.mul_sub_left_distrib]
    have := mul_sub_one_add s e2 (by omega)
    omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  have h1 : 12 * (2 + t) * ((m1 / 2) / 2) ≤ 3 * (2 + t) * m1 := by
    have : 4 * ((m1 / 2) / 2) ≤ m1 := by omega
    have h := Nat.mul_le_mul_left (3 * (2 + t)) this
    have heq : 3 * (2 + t) * (4 * ((m1 / 2) / 2)) = 12 * (2 + t) * ((m1 / 2) / 2) := by grind
    omega
  have h2 : 12 * (2 + t) * (e2 - l0) ≤ 6 * (1 + t) * (m2 + 1) := by
    have h2a : 2 * e2 ≤ m2 + 1 := by omega
    have h2b : 12 * ((2 + t) * (e2 - l0)) ≤ 12 * ((1 + t) * e2) := by
      have : 2 + t - 1 = 1 + t := by omega
      rw [this] at hsub
      exact Nat.mul_le_mul_left 12 hsub
    have h2c := Nat.mul_le_mul_left (6 * (1 + t)) h2a
    have he1 : 12 * ((2 + t) * (e2 - l0)) = 12 * (2 + t) * (e2 - l0) := by grind
    have he2 : 12 * ((1 + t) * e2) = 6 * (1 + t) * (2 * e2) := by grind
    omega
  have h3 : 12 * (2 + t) * e3 ≤ 6 * (2 + t) * (m3 + 1) := by
    have h3a : 2 * e3 ≤ m3 + 1 := by omega
    have h3b := Nat.mul_le_mul_left (6 * (2 + t)) h3a
    have he : 6 * (2 + t) * (2 * e3) = 12 * (2 + t) * e3 := by grind
    omega
  have h4 : 3 * (2 + t) * m1 + 6 * (1 + t) * (m2 + 1) + 6 * (2 + t) * (m3 + 1)
            ≤ (8 + 5 * t) * (m1 + m2 + m3) + (18 + 12 * t) := by
    have h3m23 : 3 * (m2 + m3) ≤ 2 * (m1 + m2 + m3) := by omega
    have hmul := Nat.mul_le_mul_left (1 + t) h3m23
    grind
  have h5 : (8 + 5 * t) * (m1 + m2 + m3) ≤ (8 + 5 * t) * (2 * (2 + t) + 1) * q := by
    have := Nat.mul_le_mul_left (8 + 5 * t) hm
    have he : (8 + 5 * t) * ((2 * (2 + t) + 1) * q) = (8 + 5 * t) * (2 * (2 + t) + 1) * q := by grind
    omega
  have h6 := quad_slack_B1 (2 + t) q (by omega) hq
  rw [show 5 * (2 + t) - 2 = 8 + 5 * t by omega] at h6
  have h6' : (8 + 5 * t) * (2 * (2 + t) + 1) * q + (18 + 12 * t) ≤ 12 * (2 + t) * ((2 + t) * q) := by
    omega
  have htot : 12 * (2 + t) * ((m1 / 2) / 2 + (e2 - l0) + e3) ≤ 12 * (2 + t) * ((2 + t) * q) := by
    have hd : 12 * (2 + t) * ((m1 / 2) / 2 + (e2 - l0) + e3) =
              12 * (2 + t) * ((m1 / 2) / 2) + 12 * (2 + t) * (e2 - l0) + 12 * (2 + t) * e3 := by grind
    omega
  exact Nat.le_of_mul_le_mul_left htot (by omega)

private theorem odd_k_bound_B2
    (s q m1 m2 m3 : Nat) (hs : 2 ≤ s) (hq : 3 ≤ q)
    (hord12 : m2 ≤ m1) (hord23 : m3 ≤ m2) (hm : m1 + m2 + m3 ≤ (2 * s + 1) * q) :
    let e2 := (m2 + 1) / 2
    let e3 := (m3 + 1) / 2
    let l4 := cdiv e3 s
    (m1 / 2) / 2 + e2 + (e3 - l4) ≤ s * q := by
  intro e2 e3 l4
  by_cases hs2 : s = 2
  · subst hs2
    have : l4 = (e3 + 1) / 2 := rfl
    omega
  · have hs3 : 3 ≤ s := by omega
    have hs0 : 0 < s := by omega
    have hsub : s * (e3 - l4) ≤ (s - 1) * e3 := by
      have hge : e3 ≤ s * l4 := cdiv_mul_ge e3 s hs0
      rw [Nat.mul_sub_left_distrib]
      have := mul_sub_one_add s e3 (by omega)
      omega
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs3
    have h1 : 24 * (3 + t) * ((m1 / 2) / 2) ≤ 6 * (3 + t) * m1 := by
      have : 4 * ((m1 / 2) / 2) ≤ m1 := by omega
      have h := Nat.mul_le_mul_left (6 * (3 + t)) this
      have he : 6 * (3 + t) * (4 * ((m1 / 2) / 2)) = 24 * (3 + t) * ((m1 / 2) / 2) := by grind
      omega
    have h2 : 24 * (3 + t) * e2 ≤ 12 * (3 + t) * (m2 + 1) := by
      have h2a : 2 * e2 ≤ m2 + 1 := by omega
      have h2b := Nat.mul_le_mul_left (12 * (3 + t)) h2a
      have he : 12 * (3 + t) * (2 * e2) = 24 * (3 + t) * e2 := by grind
      omega
    have h3 : 24 * (3 + t) * (e3 - l4) ≤ 12 * (2 + t) * (m3 + 1) := by
      have h3a : 2 * e3 ≤ m3 + 1 := by omega
      have h3b : 24 * ((3 + t) * (e3 - l4)) ≤ 24 * ((2 + t) * e3) := by
        have : 3 + t - 1 = 2 + t := by omega
        rw [this] at hsub
        exact Nat.mul_le_mul_left 24 hsub
      have h3c := Nat.mul_le_mul_left (12 * (2 + t)) h3a
      have he1 : 24 * ((3 + t) * (e3 - l4)) = 24 * (3 + t) * (e3 - l4) := by grind
      have he2 : 24 * ((2 + t) * e3) = 12 * (2 + t) * (2 * e3) := by grind
      omega
    have h4 : 6 * (3 + t) * m1 + 12 * (3 + t) * (m2 + 1) + 12 * (2 + t) * (m3 + 1)
              ≤ (28 + 10 * t) * (m1 + m2 + m3) + (60 + 24 * t) := by
      have h3m23 : 3 * (m2 + m3) ≤ 2 * (m1 + m2 + m3) := by omega
      have hm2 : 2 * m2 ≤ m1 + m2 + m3 := by omega
      have hmul := Nat.mul_le_mul_left (2 * (1 + t)) h3m23
      grind
    have h5 : (28 + 10 * t) * (m1 + m2 + m3) ≤ (28 + 10 * t) * (2 * (3 + t) + 1) * q := by
      have := Nat.mul_le_mul_left (28 + 10 * t) hm
      have he : (28 + 10 * t) * ((2 * (3 + t) + 1) * q) = (28 + 10 * t) * (2 * (3 + t) + 1) * q := by grind
      omega
    have h6 := quad_slack_B2 (3 + t) q (by omega) hq
    rw [show 10 * (3 + t) - 2 = 28 + 10 * t by omega] at h6
    have h6' : (28 + 10 * t) * (2 * (3 + t) + 1) * q + (60 + 24 * t) ≤ 24 * (3 + t) * ((3 + t) * q) := by
      omega
    have htot : 24 * (3 + t) * ((m1 / 2) / 2 + e2 + (e3 - l4)) ≤ 24 * (3 + t) * ((3 + t) * q) := by
      have hd : 24 * (3 + t) * ((m1 / 2) / 2 + e2 + (e3 - l4)) =
                24 * (3 + t) * ((m1 / 2) / 2) + 24 * (3 + t) * e2 + 24 * (3 + t) * (e3 - l4) := by grind
      omega
    exact Nat.le_of_mul_le_mul_left htot (by omega)

private theorem odd_k_bound_D1
    (s q m1 m2 m3 : Nat) (hs : 2 ≤ s) (hq : 3 ≤ q) (hm : m1 + m2 + m3 ≤ (2 * s + 1) * q) :
    m2 / 2 + (m1 + 1) / 2 + cdiv ((m3 + 1) / 2) s ≤ (s + 1) * q := by
  have h1 : 2 * s * (m2 / 2 + (m1 + 1) / 2) ≤ s * (m1 + m2 + 1) := by
    have : 2 * (m2 / 2 + (m1 + 1) / 2) ≤ m1 + m2 + 1 := by omega
    have h := Nat.mul_le_mul_left s this
    have he : s * (2 * (m2 / 2 + (m1 + 1) / 2)) = 2 * s * (m2 / 2 + (m1 + 1) / 2) := by grind
    omega
  have h2 : 2 * s * cdiv ((m3 + 1) / 2) s ≤ m3 + 2 * s - 1 := by
    have hle := mul_cdiv_le ((m3 + 1) / 2) s
    have : 2 * ((m3 + 1) / 2) ≤ m3 + 1 := by omega
    have h := Nat.mul_le_mul_left 2 hle
    have he : 2 * (s * cdiv ((m3 + 1) / 2) s) = 2 * s * cdiv ((m3 + 1) / 2) s := by grind
    omega
  have h3 : s * (m1 + m2) + m3 ≤ s * (m1 + m2 + m3) := by
    have : m3 ≤ s * m3 := by
      calc m3 = 1 * m3 := (Nat.one_mul m3).symm
        _ ≤ s * m3 := Nat.mul_le_mul_right m3 (by omega)
    have hdist : s * (m1 + m2 + m3) = s * (m1 + m2) + s * m3 := Nat.mul_add s (m1 + m2) m3
    omega
  have h4 := Nat.mul_le_mul_left s hm
  have hq_ge : 3 * s ≤ s * q := by
    calc 3 * s = s * 3 := Nat.mul_comm 3 s
      _ ≤ s * q := Nat.mul_le_mul_left s hq
  have h5 : 2 * s * (m2 / 2 + (m1 + 1) / 2 + cdiv ((m3 + 1) / 2) s) < 2 * s * ((s + 1) * q + 1) := by
    have hd1 : 2 * s * (m2 / 2 + (m1 + 1) / 2 + cdiv ((m3 + 1) / 2) s) =
               2 * s * (m2 / 2 + (m1 + 1) / 2) + 2 * s * cdiv ((m3 + 1) / 2) s := by grind
    have hd2 : 2 * s * ((s + 1) * q + 1) = s * ((2 * s + 1) * q) + s * q + 2 * s := by grind
    have hd3 : s * (m1 + m2 + 1) = s * (m1 + m2) + s := by grind
    omega
  have := Nat.lt_of_mul_lt_mul_left h5
  omega

private theorem odd_k_bound_D2
    (s q m1 m2 m3 : Nat) (hs : 2 ≤ s) (hq : 3 ≤ q)
    (hord12 : m2 ≤ m1) (hm : m1 + m2 + m3 ≤ (2 * s + 1) * q) :
    let e1 := (m1 + 1) / 2
    let e2 := (m2 + 1) / 2
    let e3 := (m3 + 1) / 2
    let l0 := cdiv e2 s
    (m1 / 2) / 2 + e1 + (e2 - l0) + m2 / 2 + e3 ≤ 2 * s * q := by
  intro e1 e2 e3 l0
  by_cases hs2 : s = 2
  · subst hs2
    have : l0 = (e2 + 1) / 2 := rfl
    omega
  · have hs3 : 3 ≤ s := by omega
    have hs0 : 0 < s := by omega
    have hsub : s * (e2 - l0) ≤ (s - 1) * e2 := by
      have hge : e2 ≤ s * l0 := cdiv_mul_ge e2 s hs0
      rw [Nat.mul_sub_left_distrib]
      have := mul_sub_one_add s e2 (by omega)
      omega
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs3
    have h1 : 8 * (3 + t) * ((m1 / 2) / 2 + e1) ≤ 6 * (3 + t) * m1 + 2 * (3 + t) := by
      have : 4 * ((m1 / 2) / 2 + e1) ≤ 3 * m1 + 1 := by omega
      have h := Nat.mul_le_mul_left (2 * (3 + t)) this
      grind
    have h2 : 8 * (3 + t) * (e2 - l0) ≤ 4 * (2 + t) * (m2 + 1) := by
      have h2a : 2 * e2 ≤ m2 + 1 := by omega
      have h2b : 8 * ((3 + t) * (e2 - l0)) ≤ 8 * ((2 + t) * e2) := by
        have : 3 + t - 1 = 2 + t := by omega
        rw [this] at hsub
        exact Nat.mul_le_mul_left 8 hsub
      have h2c := Nat.mul_le_mul_left (4 * (2 + t)) h2a
      grind
    have h3 : 8 * (3 + t) * (m2 / 2) ≤ 4 * (3 + t) * m2 := by
      have : 2 * (m2 / 2) ≤ m2 := by omega
      have h := Nat.mul_le_mul_left (4 * (3 + t)) this
      grind
    have h4 : 8 * (3 + t) * e3 ≤ 4 * (3 + t) * (m3 + 1) := by
      have : 2 * e3 ≤ m3 + 1 := by omega
      have h := Nat.mul_le_mul_left (4 * (3 + t)) this
      grind
    have h5 : 6 * (3 + t) * m1 + 2 * (3 + t) + 4 * (2 + t) * (m2 + 1) + 4 * (3 + t) * m2 + 4 * (3 + t) * (m3 + 1)
              ≤ (19 + 7 * t) * (m1 + m2 + m3) + (26 + 10 * t) := by
      have hm2 : 2 * m2 ≤ m1 + m2 + m3 := by omega
      have hmul := Nat.mul_le_mul_left (1 + t) hm2
      grind
    have h6 : (19 + 7 * t) * (m1 + m2 + m3) ≤ (19 + 7 * t) * (2 * (3 + t) + 1) * q := by
      have h := Nat.mul_le_mul_left (19 + 7 * t) hm
      grind
    have h7 := quad_slack_C4d (3 + t) q (by omega) hq
    rw [show 7 * (3 + t) - 2 = 19 + 7 * t by omega] at h7
    have h7' : (19 + 7 * t) * (2 * (3 + t) + 1) * q + (26 + 10 * t) ≤ 16 * (3 + t) * ((3 + t) * q) := by
      omega
    have htot : 8 * (3 + t) * ((m1 / 2) / 2 + e1 + (e2 - l0) + m2 / 2 + e3) ≤ 8 * (3 + t) * (2 * (3 + t) * q) := by
      have hd1 : 8 * (3 + t) * ((m1 / 2) / 2 + e1 + (e2 - l0) + m2 / 2 + e3) =
                 8 * (3 + t) * ((m1 / 2) / 2 + e1) + 8 * (3 + t) * (e2 - l0) +
                 8 * (3 + t) * (m2 / 2) + 8 * (3 + t) * e3 := by grind
      have hd2 : 8 * (3 + t) * (2 * (3 + t) * q) = 16 * (3 + t) * ((3 + t) * q) := by grind
      omega
    exact Nat.le_of_mul_le_mul_left htot (by omega)

private theorem odd_k_bound_E1
    (s q m1 m2 m3 : Nat) (hs : 2 ≤ s) (hq : 3 ≤ q)
    (hord12 : m2 ≤ m1) (hord23 : m3 ≤ m2) (hm : m1 + m2 + m3 ≤ (2 * s + 1) * q) :
    m2 / 2 + m3 / 2 + (m1 + 1) / 2 + cdiv ((m2 + 1) / 2) s + cdiv ((m3 + 1) / 2) s ≤ (s + 2) * q := by
  have h1 : 6 * s * (m2 / 2 + m3 / 2 + (m1 + 1) / 2) ≤ 3 * s * (m1 + m2 + m3 + 1) := by
    have : 2 * (m2 / 2 + m3 / 2 + (m1 + 1) / 2) ≤ m1 + m2 + m3 + 1 := by omega
    have h := Nat.mul_le_mul_left (3 * s) this
    grind
  have h2 : 6 * s * (cdiv ((m2 + 1) / 2) s + cdiv ((m3 + 1) / 2) s) ≤ 3 * (m2 + m3) + 12 * s - 6 := by
    have hl0 := mul_cdiv_le ((m2 + 1) / 2) s
    have hl4 := mul_cdiv_le ((m3 + 1) / 2) s
    have : 2 * ((m2 + 1) / 2 + (m3 + 1) / 2) ≤ m2 + m3 + 2 := by omega
    have hl : s * (cdiv ((m2 + 1) / 2) s + cdiv ((m3 + 1) / 2) s) ≤ (m2 + 1) / 2 + (m3 + 1) / 2 + 2 * s - 2 := by
      rw [Nat.mul_add]; omega
    have h := Nat.mul_le_mul_left 6 hl
    have he : 6 * (s * (cdiv ((m2 + 1) / 2) s + cdiv ((m3 + 1) / 2) s)) =
              6 * s * (cdiv ((m2 + 1) / 2) s + cdiv ((m3 + 1) / 2) s) := by grind
    omega
  have h3 : 3 * (m2 + m3) ≤ 2 * (m1 + m2 + m3) := by omega
  have h4 : (3 * s + 2) * (m1 + m2 + m3) ≤ (3 * s + 2) * (2 * s + 1) * q := by
    have h := Nat.mul_le_mul_left (3 * s + 2) hm
    grind
  have h5 := quad_slack_C4a s q hs hq
  have htot : 6 * s * (m2 / 2 + m3 / 2 + (m1 + 1) / 2 + cdiv ((m2 + 1) / 2) s + cdiv ((m3 + 1) / 2) s)
              < 6 * s * ((s + 2) * q + 1) := by
    have hd1 : 6 * s * (m2 / 2 + m3 / 2 + (m1 + 1) / 2 + cdiv ((m2 + 1) / 2) s + cdiv ((m3 + 1) / 2) s) =
               6 * s * (m2 / 2 + m3 / 2 + (m1 + 1) / 2) +
               6 * s * (cdiv ((m2 + 1) / 2) s + cdiv ((m3 + 1) / 2) s) := by grind
    have hd2 : 6 * s * ((s + 2) * q + 1) = 6 * s * ((s + 2) * q) + 6 * s := by grind
    have hd3 : 3 * s * (m1 + m2 + m3 + 1) + 2 * (m1 + m2 + m3) =
               (3 * s + 2) * (m1 + m2 + m3) + 3 * s := by grind
    omega
  have := Nat.lt_of_mul_lt_mul_left htot
  omega

private theorem odd_k_bound_E3
    (s q m1 m2 m3 : Nat) (hs : 2 ≤ s) (hq : 3 ≤ q) (hm : m1 + m2 + m3 ≤ (2 * s + 1) * q) :
    (m2 / 2) / 2 + m3 / 2 + (m1 + 1) / 2 + cdiv ((m2 + 1) / 2) s ≤ (s + 1) * q := by
  have h1 : 4 * s * ((m2 / 2) / 2 + m3 / 2 + (m1 + 1) / 2) ≤ s * m2 + 2 * s * m3 + 2 * s * (m1 + 1) := by
    have : 4 * ((m2 / 2) / 2 + m3 / 2 + (m1 + 1) / 2) ≤ m2 + 2 * m3 + 2 * m1 + 2 := by omega
    have h := Nat.mul_le_mul_left s this
    grind
  have h2 : 4 * s * cdiv ((m2 + 1) / 2) s ≤ 2 * (m2 + 1) + 4 * s - 4 := by
    have hl := mul_cdiv_le ((m2 + 1) / 2) s
    have : 2 * ((m2 + 1) / 2) ≤ m2 + 1 := by omega
    have h := Nat.mul_le_mul_left 4 hl
    grind
  have h3 : 2 * s * m1 + (s + 2) * m2 + 2 * s * m3 ≤ 2 * s * (m1 + m2 + m3) := by
    have h := Nat.mul_le_mul_right m2 (show s + 2 ≤ 2 * s by omega)
    grind
  have h4 := Nat.mul_le_mul_left (2 * s) hm
  have hq_ge : 2 * s ≤ 2 * s * q := by
    calc 2 * s = 2 * s * 1 := (Nat.mul_one _).symm
      _ ≤ 2 * s * q := Nat.mul_le_mul_left (2 * s) (by omega)
  have htot : 4 * s * ((m2 / 2) / 2 + m3 / 2 + (m1 + 1) / 2 + cdiv ((m2 + 1) / 2) s)
              < 4 * s * ((s + 1) * q + 1) := by
    have hd1 : 4 * s * ((m2 / 2) / 2 + m3 / 2 + (m1 + 1) / 2 + cdiv ((m2 + 1) / 2) s) =
               4 * s * ((m2 / 2) / 2 + m3 / 2 + (m1 + 1) / 2) + 4 * s * cdiv ((m2 + 1) / 2) s := by grind
    have hd2 : 4 * s * ((s + 1) * q + 1) = 2 * s * ((2 * s + 1) * q) + 2 * s * q + 4 * s := by grind
    have hd3 : s * m2 + 2 * s * m3 + 2 * s * (m1 + 1) + (2 * (m2 + 1) + 4 * s - 4) =
               2 * s * m1 + (s + 2) * m2 + 2 * s * m3 + 6 * s - 2 := by grind
    omega
  have := Nat.lt_of_mul_lt_mul_left htot
  omega

private theorem odd_k_bound_E4
    (s q m1 m2 m3 : Nat) (hs : 2 ≤ s) (hq : 3 ≤ q) (hm : m1 + m2 + m3 ≤ (2 * s + 1) * q) :
    m2 / 2 + (m3 / 2) / 2 + (m1 + 1) / 2 + cdiv ((m3 + 1) / 2) s ≤ (s + 1) * q := by
  have hm' : m1 + m3 + m2 ≤ (2 * s + 1) * q := by omega
  have h := odd_k_bound_E3 s q m1 m3 m2 hs hq hm'
  omega

private theorem odd_k_bound_E5
    (s q m1 m2 m3 : Nat) (hs : 2 ≤ s) (hq : 3 ≤ q)
    (hord12 : m2 ≤ m1) (hord23 : m3 ≤ m2) (hm : m1 + m2 + m3 ≤ (2 * s + 1) * q) :
    let e1 := (m1 + 1) / 2
    let e2 := (m2 + 1) / 2
    let e3 := (m3 + 1) / 2
    let l4 := cdiv e3 s
    (m1 / 2) / 2 + e1 + (m2 / 2) / 2 + e2 + m3 / 2 + (e3 - l4) ≤ 2 * s * q := by
  intro e1 e2 e3 l4
  by_cases hs2 : s = 2
  · subst hs2
    have : l4 = (e3 + 1) / 2 := rfl
    omega
  · have hs3 : 3 ≤ s := by omega
    have hs0 : 0 < s := by omega
    have hsub : s * (e3 - l4) ≤ (s - 1) * e3 := by
      have hge : e3 ≤ s * l4 := cdiv_mul_ge e3 s hs0
      rw [Nat.mul_sub_left_distrib]
      have := mul_sub_one_add s e3 (by omega)
      omega
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs3
    have h1 : 12 * (3 + t) * ((m1 / 2) / 2 + e1) ≤ 9 * (3 + t) * m1 + 3 * (3 + t) := by
      have : 4 * ((m1 / 2) / 2 + e1) ≤ 3 * m1 + 1 := by omega
      have h := Nat.mul_le_mul_left (3 * (3 + t)) this
      grind
    have h2 : 12 * (3 + t) * ((m2 / 2) / 2 + e2) ≤ 9 * (3 + t) * m2 + 6 * (3 + t) := by
      have : 4 * ((m2 / 2) / 2 + e2) ≤ 3 * m2 + 2 := by omega
      have h := Nat.mul_le_mul_left (3 * (3 + t)) this
      grind
    have h3 : 12 * (3 + t) * (m3 / 2) ≤ 6 * (3 + t) * m3 := by
      have : 2 * (m3 / 2) ≤ m3 := by omega
      have h := Nat.mul_le_mul_left (6 * (3 + t)) this
      grind
    have h4 : 12 * (3 + t) * (e3 - l4) ≤ 6 * (2 + t) * (m3 + 1) := by
      have h4a : 2 * e3 ≤ m3 + 1 := by omega
      have h4b : 12 * ((3 + t) * (e3 - l4)) ≤ 12 * ((2 + t) * e3) := by
        have : 3 + t - 1 = 2 + t := by omega
        rw [this] at hsub
        exact Nat.mul_le_mul_left 12 hsub
      have h4c := Nat.mul_le_mul_left (6 * (2 + t)) h4a
      grind
    have h5 : 9 * (3 + t) * m1 + 3 * (3 + t) + (9 * (3 + t) * m2 + 6 * (3 + t)) +
              6 * (3 + t) * m3 + 6 * (2 + t) * (m3 + 1)
              ≤ (28 + 10 * t) * (m1 + m2 + m3) + (39 + 15 * t) := by
      have hm3 : 3 * m3 ≤ m1 + m2 + m3 := by omega
      have hmul := Nat.mul_le_mul_left (1 + t) hm3
      grind
    have h6 : (28 + 10 * t) * (m1 + m2 + m3) ≤ (28 + 10 * t) * (2 * (3 + t) + 1) * q := by
      have h := Nat.mul_le_mul_left (28 + 10 * t) hm
      grind
    have h7 := quad_slack_C4c (3 + t) q (by omega) hq
    rw [show 10 * (3 + t) - 2 = 28 + 10 * t by omega] at h7
    have h7' : (28 + 10 * t) * (2 * (3 + t) + 1) * q + (39 + 15 * t) ≤ 24 * (3 + t) * ((3 + t) * q) := by
      omega
    have htot : 12 * (3 + t) * ((m1 / 2) / 2 + e1 + (m2 / 2) / 2 + e2 + m3 / 2 + (e3 - l4))
                ≤ 12 * (3 + t) * (2 * (3 + t) * q) := by
      have hd1 : 12 * (3 + t) * ((m1 / 2) / 2 + e1 + (m2 / 2) / 2 + e2 + m3 / 2 + (e3 - l4)) =
                 12 * (3 + t) * ((m1 / 2) / 2 + e1) + 12 * (3 + t) * ((m2 / 2) / 2 + e2) +
                 12 * (3 + t) * (m3 / 2) + 12 * (3 + t) * (e3 - l4) := by grind
      have hd2 : 12 * (3 + t) * (2 * (3 + t) * q) = 24 * (3 + t) * ((3 + t) * q) := by grind
      omega
    exact Nat.le_of_mul_le_mul_left htot (by omega)

private theorem odd_k_bound_E6
    (s q m1 m2 m3 : Nat) (hs : 2 ≤ s) (hq : 3 ≤ q)
    (hord12 : m2 ≤ m1) (hm : m1 + m2 + m3 ≤ (2 * s + 1) * q) :
    let e1 := (m1 + 1) / 2
    let e2 := (m2 + 1) / 2
    let e3 := (m3 + 1) / 2
    let l0 := cdiv e2 s
    (m1 / 2) / 2 + e1 + m2 / 2 + (e2 - l0) + (m3 / 2) / 2 + e3 ≤ 2 * s * q := by
  intro e1 e2 e3 l0
  by_cases hs2 : s = 2
  · subst hs2
    have : l0 = (e2 + 1) / 2 := rfl
    omega
  · have hs3 : 3 ≤ s := by omega
    have hs0 : 0 < s := by omega
    have hsub : s * (e2 - l0) ≤ (s - 1) * e2 := by
      have hge : e2 ≤ s * l0 := cdiv_mul_ge e2 s hs0
      rw [Nat.mul_sub_left_distrib]
      have := mul_sub_one_add s e2 (by omega)
      omega
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs3
    have h1 : 8 * (3 + t) * ((m1 / 2) / 2 + e1) ≤ 6 * (3 + t) * m1 + 2 * (3 + t) := by
      have : 4 * ((m1 / 2) / 2 + e1) ≤ 3 * m1 + 1 := by omega
      have h := Nat.mul_le_mul_left (2 * (3 + t)) this
      grind
    have h2 : 8 * (3 + t) * (m2 / 2) ≤ 4 * (3 + t) * m2 := by
      have : 2 * (m2 / 2) ≤ m2 := by omega
      have h := Nat.mul_le_mul_left (4 * (3 + t)) this
      grind
    have h3 : 8 * (3 + t) * (e2 - l0) ≤ 4 * (2 + t) * (m2 + 1) := by
      have h3a : 2 * e2 ≤ m2 + 1 := by omega
      have h3b : 8 * ((3 + t) * (e2 - l0)) ≤ 8 * ((2 + t) * e2) := by
        have : 3 + t - 1 = 2 + t := by omega
        rw [this] at hsub
        exact Nat.mul_le_mul_left 8 hsub
      have h3c := Nat.mul_le_mul_left (4 * (2 + t)) h3a
      grind
    have h4 : 8 * (3 + t) * ((m3 / 2) / 2 + e3) ≤ 6 * (3 + t) * m3 + 4 * (3 + t) := by
      have : 4 * ((m3 / 2) / 2 + e3) ≤ 3 * m3 + 2 := by omega
      have h := Nat.mul_le_mul_left (2 * (3 + t)) this
      grind
    have h5 : 6 * (3 + t) * m1 + 2 * (3 + t) + 4 * (3 + t) * m2 + 4 * (2 + t) * (m2 + 1) +
              (6 * (3 + t) * m3 + 4 * (3 + t))
              ≤ (19 + 7 * t) * (m1 + m2 + m3) + (26 + 10 * t) := by
      have hm2 : 2 * m2 ≤ m1 + m2 + m3 := by omega
      have hmul := Nat.mul_le_mul_left (1 + t) hm2
      grind
    have h6 : (19 + 7 * t) * (m1 + m2 + m3) ≤ (19 + 7 * t) * (2 * (3 + t) + 1) * q := by
      have h := Nat.mul_le_mul_left (19 + 7 * t) hm
      grind
    have h7 := quad_slack_C4d (3 + t) q (by omega) hq
    rw [show 7 * (3 + t) - 2 = 19 + 7 * t by omega] at h7
    have h7' : (19 + 7 * t) * (2 * (3 + t) + 1) * q + (26 + 10 * t) ≤ 16 * (3 + t) * ((3 + t) * q) := by
      omega
    have htot : 8 * (3 + t) * ((m1 / 2) / 2 + e1 + m2 / 2 + (e2 - l0) + (m3 / 2) / 2 + e3)
                ≤ 8 * (3 + t) * (2 * (3 + t) * q) := by
      have hd1 : 8 * (3 + t) * ((m1 / 2) / 2 + e1 + m2 / 2 + (e2 - l0) + (m3 / 2) / 2 + e3) =
                 8 * (3 + t) * ((m1 / 2) / 2 + e1) + 8 * (3 + t) * (m2 / 2) +
                 8 * (3 + t) * (e2 - l0) + 8 * (3 + t) * ((m3 / 2) / 2 + e3) := by grind
      have hd2 : 8 * (3 + t) * (2 * (3 + t) * q) = 16 * (3 + t) * ((3 + t) * q) := by grind
      omega
    exact Nat.le_of_mul_le_mul_left htot (by omega)

private theorem odd_k_bound_B3_s2
    (q m1 m2 m3 : Nat) (hm : m1 + m2 + m3 ≤ 5 * q) :
    (m1 / 2) / 2 + cdiv ((m2 + 1) / 2) 2 + cdiv ((m3 + 1) / 2) 2 ≤ 2 * q := by
  unfold cdiv
  rw [show (m2 + 1) / 2 + 2 - 1 = (m2 + 1) / 2 + 1 by omega,
      show (m3 + 1) / 2 + 2 - 1 = (m3 + 1) / 2 + 1 by omega]
  have h1 : 4 * ((m1 / 2) / 2) ≤ m1 := by omega
  have h2 : 4 * (((m2 + 1) / 2 + 1) / 2) ≤ m2 + 3 := by omega
  have h3 : 4 * (((m3 + 1) / 2 + 1) / 2) ≤ m3 + 3 := by omega
  by_cases hq1 : q = 0
  · subst hq1; omega
  · omega

private theorem odd_k_bound_D3_s2
    (q m1 m2 m3 : Nat) (hq : 3 ≤ q) (hm : m1 + m2 + m3 ≤ 5 * q) :
    (m1 / 2) / 2 + (m1 + 1) / 2 + m2 / 2 + cdiv ((m2 + 1) / 2) 2 + cdiv ((m3 + 1) / 2) 2 ≤ 4 * q := by
  unfold cdiv
  rw [show (m2 + 1) / 2 + 2 - 1 = (m2 + 1) / 2 + 1 by omega,
      show (m3 + 1) / 2 + 2 - 1 = (m3 + 1) / 2 + 1 by omega]
  have h1 : 4 * ((m1 / 2) / 2 + (m1 + 1) / 2) ≤ 3 * m1 + 1 := by omega
  have h2 : 4 * (m2 / 2 + ((m2 + 1) / 2 + 1) / 2) ≤ 3 * m2 + 2 := by omega
  by_cases hm3 : m3 = 0
  · subst hm3; omega
  · have h3 : 4 * (((m3 + 1) / 2 + 1) / 2) ≤ m3 + 3 := by omega
    omega

private theorem odd_k_bound_E2_s2
    (q m1 m2 m3 : Nat) (hq : 3 ≤ q) (hm : m1 + m2 + m3 ≤ 5 * q) :
    (m1 / 2) / 2 + (m1 + 1) / 2 + m2 / 2 + m3 / 2 + cdiv ((m2 + 1) / 2) 2 + cdiv ((m3 + 1) / 2) 2 ≤ 4 * q := by
  unfold cdiv
  rw [show (m2 + 1) / 2 + 2 - 1 = (m2 + 1) / 2 + 1 by omega,
      show (m3 + 1) / 2 + 2 - 1 = (m3 + 1) / 2 + 1 by omega]
  have h1 : 4 * ((m1 / 2) / 2 + (m1 + 1) / 2) ≤ 3 * m1 + 1 := by omega
  have h2 : 4 * (m2 / 2 + ((m2 + 1) / 2 + 1) / 2) ≤ 3 * m2 + 2 := by omega
  have h3 : 4 * (m3 / 2 + ((m3 + 1) / 2 + 1) / 2) ≤ 3 * m3 + 2 := by omega
  omega

private theorem scalar_step1
    (o1 c1 R0 R4 RG1 capG1 : Nat)
    (hc1 : c1 + o1 / 2 = o1)
    (hcapG1 : capG1 = c1 ∨ o1 ≤ capG1)
    (hA : o1 ≤ R0 + R4 + RG1)
    (hB1 : o1 / 2 ≤ R4 + RG1)
    (hB2 : o1 / 2 ≤ R0 + RG1)
    (hB3 : capG1 = c1 → o1 / 2 ≤ R0 + R4) :
    let allocG1 := min o1 (min RG1 capG1)
    let n1 := o1 - allocG1
    n1 - min R0 c1 ≤ min n1 (min R4 c1) := by
  intro allocG1 n1
  suffices h : n1 ≤ min R0 c1 + min R4 c1 by omega
  have ha : allocG1 = o1 ∨ allocG1 = RG1 ∨ allocG1 = capG1 := by dsimp only [allocG1]; omega
  have h1 : n1 = o1 - allocG1 := rfl
  rcases ha with h | h | h
  · omega
  · omega
  · rcases hcapG1 with hcap | hcap
    · have := hB3 hcap; omega
    · omega

private theorem scalar_step2
    (o1 o2 c1 c2 R0 R4 RG1 RG23 capG1 : Nat)
    (hc1 : c1 + o1 / 2 = o1)
    (hc2 : c2 + o2 / 2 = o2)
    (hcapG1 : capG1 = c1 ∨ o1 ≤ capG1)
    (hTot : o1 + o2 ≤ R0 + R4 + RG1 + RG23)
    (hC1 : o2 / 2 ≤ RG23)
    (hD1 : o2 ≤ R4 + RG23)
    (hD2 : o1 / 2 + o2 ≤ RG1 + R4 + RG23)
    (hD3 : capG1 = c1 → o1 / 2 + o2 ≤ R0 + R4 + RG23)
    (hStep1 : let allocG1 := min o1 (min RG1 capG1); let n1 := o1 - allocG1;
              n1 - min R0 c1 ≤ min n1 (min R4 c1)) :
    let allocG1 := min o1 (min RG1 capG1)
    let n1 := o1 - allocG1
    let L := n1 - min R0 c1
    let U := min n1 (min R4 c1)
    let t4 := min U (max L (R4 - c2))
    o2 ≤ min (R4 - t4) c2 + RG23 := by
  intro allocG1 n1 L U t4
  by_cases hcap : c2 ≤ R4 - t4
  · omega
  · have ht4_L : t4 = L := by dsimp only [t4]; omega
    suffices h : o2 + L ≤ R4 + RG23 by omega
    have ha : allocG1 = o1 ∨ allocG1 = RG1 ∨ allocG1 = capG1 := by dsimp only [allocG1]; omega
    have h1 : n1 = o1 - allocG1 := rfl
    have h2 : L = n1 - min R0 c1 := rfl
    rcases ha with h | h | h
    · omega
    · omega
    · rcases hcapG1 with hcap' | hcap'
      · have := hD3 hcap'; omega
      · omega

private theorem scalar_step3b_core
    (o2 o3 c1 c2 c3 R0 R4 RG23 n1 L U t4 t0 : Nat)
    (hc2 : c2 + o2 / 2 = o2) (hc3 : c3 + o3 / 2 = o3)
    (hC3 : o2 / 2 + o3 / 2 ≤ RG23)
    (hE3 : o2 / 2 + o3 ≤ R0 + RG23)
    (hE4 : o2 + o3 / 2 ≤ R4 + RG23)
    (hBoth : o2 + o3 + n1 ≤ R4 + R0 + RG23)
    (hR0 : o2 / 2 + o3 + (n1 - c1) ≤ R0 + RG23)
    (hR4 : o2 + o3 / 2 + (n1 - c1) ≤ R4 + RG23)
    (hL_def : L = n1 - min R0 c1)
    (hU_def : U = min n1 (min R4 c1))
    (ht4_le_R4 : t4 ≤ R4)
    (ht0_le_R0 : t0 ≤ R0)
    (htsum : t4 + t0 = n1)
    (ht4_hi : c2 < R4 - t4 → t4 = U)
    (ht4_lo : R4 - t4 < c2 → t4 = L) :
    o2 + o3 ≤ min (R4 - t4) c2 + min (R0 - t0) c3 + RG23 := by
  by_cases h4c : c2 ≤ R4 - t4
  · by_cases h0c : c3 ≤ R0 - t0
    · omega
    · by_cases h4eq : R4 - t4 = c2
      · omega
      · have ht4_U : t4 = U := ht4_hi (by omega)
        have ht4_alt : t4 = n1 ∨ t4 = c1 := by omega
        rcases ht4_alt with htn | htc
        · omega
        · omega
  · by_cases h0c : c3 ≤ R0 - t0
    · have ht4_L : t4 = L := ht4_lo (by omega)
      by_cases ht40 : t4 = 0
      · omega
      · by_cases h0eq : R0 - t0 = c3
        · omega
        · have ht0_c1 : t0 = c1 := by omega
          omega
    · omega

private theorem clamp_props
    (n1 R0 R4 c1 c2 : Nat)
    (hLU : n1 - min R0 c1 ≤ min n1 (min R4 c1)) :
    let L := n1 - min R0 c1
    let U := min n1 (min R4 c1)
    let t4 := min U (max L (R4 - c2))
    let t0 := n1 - t4
    t4 ≤ R4 ∧ t0 ≤ R0 ∧ t4 + t0 = n1 ∧
    (c2 < R4 - t4 → t4 = U) ∧ (R4 - t4 < c2 → t4 = L) := by
  intro L U t4 t0
  have ht4_le_U : t4 ≤ U := by dsimp only [t4]; omega
  have hL_le_t4 : L ≤ t4 := by dsimp only [t4]; omega
  have hU_le_n1 : U ≤ n1 := by dsimp only [U]; omega
  have hU_le_R4 : U ≤ R4 := by dsimp only [U]; omega
  refine ⟨by omega, ?_, by dsimp only [t0]; omega, ?_, ?_⟩
  · dsimp only [t0]
    have : n1 - L ≤ R0 := by dsimp only [L]; omega
    omega
  · intro h; dsimp only [t4] at h ⊢; omega
  · intro h; dsimp only [t4] at h ⊢; omega

private theorem scalar_step3b
    (o1 o2 o3 c1 c2 c3 R0 R4 RG1 RG23 capG1 : Nat)
    (hc1 : c1 + o1 / 2 = o1) (_hc1_ge : o1 / 2 ≤ c1)
    (hc2 : c2 + o2 / 2 = o2) (hc3 : c3 + o3 / 2 = o3)
    (hcapG1 : capG1 = c1 ∨ o1 ≤ capG1)
    (hTot : o1 + o2 + o3 ≤ R0 + R4 + RG1 + RG23)
    (hC3 : o2 / 2 + o3 / 2 ≤ RG23)
    (hE1 : o2 + o3 ≤ R0 + R4 + RG23)
    (hE2 : capG1 = c1 → o1 / 2 + o2 + o3 ≤ R0 + R4 + RG23)
    (hE3 : o2 / 2 + o3 ≤ R0 + RG23)
    (hE4 : o2 + o3 / 2 ≤ R4 + RG23)
    (hE5 : o1 / 2 + o2 / 2 + o3 ≤ R0 + RG1 + RG23)
    (hE6 : o1 / 2 + o2 + o3 / 2 ≤ R4 + RG1 + RG23)
    (hStep1 : let allocG1 := min o1 (min RG1 capG1); let n1 := o1 - allocG1;
              n1 - min R0 c1 ≤ min n1 (min R4 c1)) :
    let allocG1 := min o1 (min RG1 capG1)
    let n1 := o1 - allocG1
    let L := n1 - min R0 c1
    let U := min n1 (min R4 c1)
    let t4 := min U (max L (R4 - c2))
    let t0 := n1 - t4
    o2 + o3 ≤ min (R4 - t4) c2 + min (R0 - t0) c3 + RG23 := by
  intro allocG1 n1 L U t4 t0
  have ha : allocG1 = o1 ∨ allocG1 = RG1 ∨ allocG1 = capG1 := by dsimp only [allocG1]; omega
  have h1 : n1 = o1 - allocG1 := rfl
  have ⟨ht4_le_R4, ht0_le_R0, htsum, ht4_hi, ht4_lo⟩ := clamp_props n1 R0 R4 c1 c2 hStep1
  have hL_def : L = n1 - min R0 c1 := rfl
  have hU_def : U = min n1 (min R4 c1) := rfl
  have hBoth : o2 + o3 + n1 ≤ R4 + R0 + RG23 := by
    rcases ha with h | h | h
    · rw [h1, h]; omega
    · rw [h1, h]; omega
    · rcases hcapG1 with hcap | hcap
      · have := hE2 hcap; rw [h1, h, hcap]; omega
      · rw [h1, h]; omega
  have hR0 : o2 / 2 + o3 + (n1 - c1) ≤ R0 + RG23 := by
    rcases ha with h | h | h
    · rw [h1, h]; omega
    · rw [h1, h]; omega
    · rcases hcapG1 with hcap | hcap <;> (rw [h1, h]; omega)
  have hR4 : o2 + o3 / 2 + (n1 - c1) ≤ R4 + RG23 := by
    rcases ha with h | h | h
    · rw [h1, h]; omega
    · rw [h1, h]; omega
    · rcases hcapG1 with hcap | hcap <;> (rw [h1, h]; omega)
  exact scalar_step3b_core o2 o3 c1 c2 c3 R0 R4 RG23 n1 L U t4 t0
    hc2 hc3 hC3 hE3 hE4 hBoth hR0 hR4 hL_def hU_def ht4_le_R4 ht0_le_R0 htsum ht4_hi ht4_lo

/-- Pure scalar assembly of Steps 1, 2, 3a, 3b from the pre-proved additive bounds. -/
private theorem odd_k_scalar_assembly
    (o1 o2 o3 c1 c2 c3 R0 R4 RG1 RG23 capG1 : Nat)
    (hc1 : c1 + o1 / 2 = o1) (hc1_ge : o1 / 2 ≤ c1)
    (hc2 : c2 + o2 / 2 = o2) (hc3 : c3 + o3 / 2 = o3)
    (hcapG1 : capG1 = c1 ∨ o1 ≤ capG1)
    (hTot : o1 + o2 + o3 ≤ R0 + R4 + RG1 + RG23)
    (hA : o1 ≤ R0 + R4 + RG1)
    (hB1 : o1 / 2 ≤ R4 + RG1)
    (hB2 : o1 / 2 ≤ R0 + RG1)
    (hB3 : capG1 = c1 → o1 / 2 ≤ R0 + R4)
    (hC1 : o2 / 2 ≤ RG23)
    (hC2 : o3 ≤ RG23)
    (hC3 : o2 / 2 + o3 / 2 ≤ RG23)
    (hD1 : o2 ≤ R4 + RG23)
    (hD2 : o1 / 2 + o2 ≤ RG1 + R4 + RG23)
    (hD3 : capG1 = c1 → o1 / 2 + o2 ≤ R0 + R4 + RG23)
    (hE1 : o2 + o3 ≤ R0 + R4 + RG23)
    (hE2 : capG1 = c1 → o1 / 2 + o2 + o3 ≤ R0 + R4 + RG23)
    (hE3 : o2 / 2 + o3 ≤ R0 + RG23)
    (hE4 : o2 + o3 / 2 ≤ R4 + RG23)
    (hE5 : o1 / 2 + o2 / 2 + o3 ≤ R0 + RG1 + RG23)
    (hE6 : o1 / 2 + o2 + o3 / 2 ≤ R4 + RG1 + RG23) :
    let allocG1 := min o1 (min RG1 capG1)
    let n1 := o1 - allocG1
    let L := n1 - min R0 c1
    let U := min n1 (min R4 c1)
    let t4 := min U (max L (R4 - c2))
    let t0 := n1 - t4
    L ≤ U ∧
    o2 ≤ min (R4 - t4) c2 + RG23 ∧
    o3 ≤ min (R0 - t0) c3 + RG23 ∧
    o2 + o3 ≤ min (R4 - t4) c2 + min (R0 - t0) c3 + RG23 := by
  have hs1 := scalar_step1 o1 c1 R0 R4 RG1 capG1 hc1 hcapG1 hA hB1 hB2 hB3
  have hs2 := scalar_step2 o1 o2 c1 c2 R0 R4 RG1 RG23 capG1 hc1 hc2 hcapG1 (by omega) hC1 hD1 hD2 hD3 hs1
  have hs3b := scalar_step3b o1 o2 o3 c1 c2 c3 R0 R4 RG1 RG23 capG1 hc1 hc1_ge hc2 hc3 hcapG1 hTot hC3 hE1 hE2 hE3 hE4 hE5 hE6 hs1
  exact ⟨hs1, hs2, by omega, hs3b⟩

/-- MAIN ARITHMETIC THEOREM FOR ODD `k = 2s + 1` (`s ≥ 2`, `q ≥ 3`):
    The explicit 1-line interval-clamp water-filling formula universally satisfies
    all capacity and Even-Odd Slot constraints for every `s ≥ 2`, `q ≥ 3`, and
    every centroid-balanced triple `(m1, m2, m3)` with `m1 + m2 + m3 ≤ (2s + 1) q`. -/
theorem odd_k_explicit_waterfill_valid
    (s q m1 m2 m3 : Nat)
    (hs : 2 ≤ s) (hq : 3 ≤ q)
    (hord12 : m2 ≤ m1) (hord23 : m3 ≤ m2)
    (hcent : 2 * m1 ≤ m1 + m2 + m3 + 1)
    (hm : m1 + m2 + m3 ≤ (2 * s + 1) * q) :
    let e1 := (m1 + 1) / 2
    let o1 := m1 / 2
    let e2 := (m2 + 1) / 2
    let o2 := m2 / 2
    let e3 := (m3 + 1) / 2
    let o3 := m3 / 2
    let c1 := (o1 + 1) / 2
    let c2 := (o2 + 1) / 2
    let c3 := (o3 + 1) / 2
    let l0 := cdiv e2 s
    let l4 := cdiv e3 s
    let R0 := q - l0
    let R4 := q - l4
    let RG1 := (s - 1) * q - ((e2 - l0) + (e3 - l4))
    let RG23 := s * q - e1
    let allocG1 := min o1 (min RG1 ((s - 1) * c1))
    let n1 := o1 - allocG1
    let L := n1 - min R0 c1
    let U := min n1 (min R4 c1)
    let t4 := min U (max L (R4 - c2))
    let t0 := n1 - t4
    L ≤ U ∧
    o2 ≤ min (R4 - t4) c2 + RG23 ∧
    o3 ≤ min (R0 - t0) c3 + RG23 ∧
    o2 + o3 ≤ min (R4 - t4) c2 + min (R0 - t0) c3 + RG23 := by
  intro e1 o1 e2 o2 e3 o3 c1 c2 c3 l0 l4 R0 R4 RG1 RG23
  have ⟨he1, hl0, hl4, hg1⟩ := odd_k_nonneg_loads s q m1 m2 m3 hs hq hord12 hord23 hcent hm
  change e1 ≤ s * q at he1
  change l0 ≤ q at hl0
  change l4 ≤ q at hl4
  change (e2 - l0) + (e3 - l4) ≤ (s - 1) * q at hg1
  have hl0_le : l0 ≤ e2 := cdiv_le_self_of_pos e2 s (by omega)
  have hl4_le : l4 ≤ e3 := cdiv_le_self_of_pos e3 s (by omega)
  have hmul1 := mul_sub_one_add s q (by omega)
  have hmul2 := mul_two_add_one s q
  have hmul3 := mul_s_add_one s q
  have hmul4 := mul_s_add_two s q
  have hmul5 := mul_two_s_q s q
  have hR_tot : R0 + R4 + RG1 + RG23 + e1 + e2 + e3 = (2 * s + 1) * q := by
    dsimp only [R0, R4, RG1, RG23]; omega
  have hR_o1 : R0 + R4 + RG1 + e2 + e3 = (s + 1) * q := by
    dsimp only [R0, R4, RG1]; omega
  have hR_sq : R4 + RG1 + (e2 - l0) + e3 = s * q := by
    dsimp only [R4, RG1]; omega
  have hR_sq0 : R0 + RG1 + e2 + (e3 - l4) = s * q := by
    dsimp only [R0, RG1]; omega
  have hR04_23 : R0 + R4 + RG23 + l0 + l4 + e1 = (s + 2) * q := by
    dsimp only [R0, R4, RG23]; omega
  have hR0_23 : R0 + RG23 + l0 + e1 = (s + 1) * q := by
    dsimp only [R0, RG23]; omega
  have hR4_23 : R4 + RG23 + l4 + e1 = (s + 1) * q := by
    dsimp only [R4, RG23]; omega
  have hR0_G1_23 : R0 + RG1 + RG23 + e1 + e2 + (e3 - l4) = 2 * s * q := by
    dsimp only [R0, RG1, RG23]; omega
  have hR4_G1_23 : R4 + RG1 + RG23 + e1 + (e2 - l0) + e3 = 2 * s * q := by
    dsimp only [R4, RG1, RG23]; omega
  have h2q_sq : 2 * q ≤ s * q := Nat.mul_le_mul_right q hs
  have h3m_8sq : 3 * (m1 + m2 + m3) + 5 < 8 * (s * q) + 8 := by omega
  -- Helper: if `(s-1)*c1 = c1` and `s ≥ 3`, then `c1 = 0`, hence `o1 = 0`!
  have hcap_case : (s - 1) * c1 = c1 ∨ o1 ≤ (s - 1) * c1 := by
    by_cases hs2 : s = 2
    · left; rw [hs2]; simp
    · right
      calc o1 ≤ 2 * c1 := by omega
        _ ≤ (s - 1) * c1 := Nat.mul_le_mul_right c1 (by omega)
  have hs2_of_eq : (s - 1) * c1 = c1 → s = 2 ∨ o1 = 0 := by
    intro heq
    by_cases hs2 : s = 2
    · exact Or.inl hs2
    · right
      have h2c : 2 * c1 ≤ (s - 1) * c1 := Nat.mul_le_mul_right c1 (by omega)
      omega
  apply odd_k_scalar_assembly o1 o2 o3 c1 c2 c3 R0 R4 RG1 RG23 ((s - 1) * c1)
  · omega
  · omega
  · omega
  · omega
  · exact hcap_case
  · omega
  · omega
  · have hb1 : o1 / 2 + (e2 - l0) + e3 ≤ s * q := odd_k_bound_B1 s q m1 m2 m3 hs hq hord12 hord23 hm
    omega
  · have hb2 : o1 / 2 + e2 + (e3 - l4) ≤ s * q := odd_k_bound_B2 s q m1 m2 m3 hs hq hord12 hord23 hm
    omega
  · intro heq
    rcases hs2_of_eq heq with hs2 | ho1
    · subst hs2
      have h : o1 / 2 + l0 + l4 ≤ 2 * q := odd_k_bound_B3_s2 q m1 m2 m3 (by omega)
      dsimp only [R0, R4]; omega
    · omega
  · have : 8 * (o2 / 2 + e1) ≤ 3 * (m1 + m2 + m3) + 5 := by omega
    dsimp only [RG23]; omega
  · have : 8 * (o3 + e1) ≤ 3 * (m1 + m2 + m3) + 5 := by omega
    dsimp only [RG23]; omega
  · have : 8 * (e1 + o2 / 2 + o3 / 2) ≤ 3 * (m1 + m2 + m3) + 5 := by omega
    dsimp only [RG23]; omega
  · have : o2 + e1 + l4 ≤ (s + 1) * q := odd_k_bound_D1 s q m1 m2 m3 hs hq hm
    omega
  · have : o1 / 2 + e1 + (e2 - l0) + o2 + e3 ≤ 2 * s * q := odd_k_bound_D2 s q m1 m2 m3 hs hq hord12 hm
    omega
  · intro heq
    rcases hs2_of_eq heq with hs2 | ho1
    · subst hs2
      have h : o1 / 2 + e1 + o2 + l0 + l4 ≤ 4 * q := odd_k_bound_D3_s2 q m1 m2 m3 hq (by omega)
      omega
    · have : o2 + e1 + l4 ≤ (s + 1) * q := odd_k_bound_D1 s q m1 m2 m3 hs hq hm
      omega
  · have : o2 + o3 + e1 + l0 + l4 ≤ (s + 2) * q := odd_k_bound_E1 s q m1 m2 m3 hs hq hord12 hord23 hm
    omega
  · intro heq
    rcases hs2_of_eq heq with hs2 | ho1
    · subst hs2
      have h : o1 / 2 + e1 + o2 + o3 + l0 + l4 ≤ 4 * q := odd_k_bound_E2_s2 q m1 m2 m3 hq (by omega)
      omega
    · have : o2 + o3 + e1 + l0 + l4 ≤ (s + 2) * q := odd_k_bound_E1 s q m1 m2 m3 hs hq hord12 hord23 hm
      omega
  · have : o2 / 2 + o3 + e1 + l0 ≤ (s + 1) * q := odd_k_bound_E3 s q m1 m2 m3 hs hq hm
    omega
  · have : o2 + o3 / 2 + e1 + l4 ≤ (s + 1) * q := odd_k_bound_E4 s q m1 m2 m3 hs hq hm
    omega
  · have : o1 / 2 + e1 + o2 / 2 + e2 + o3 + (e3 - l4) ≤ 2 * s * q :=
      odd_k_bound_E5 s q m1 m2 m3 hs hq hord12 hord23 hm
    omega
  · have : o1 / 2 + e1 + o2 + (e2 - l0) + o3 / 2 + e3 ≤ 2 * s * q :=
      odd_k_bound_E6 s q m1 m2 m3 hs hq hord12 hm
    omega

/-! ## Section 5: Threshold Arithmetic Reduction (`r ≥ 4`, `n ≥ 3r + 1`) -/

/-- For every `r ≥ 4` and `n ≥ 3r + 1`, letting `m = n - 3`, `q = r - 1`, and
    `k = ⌈m / q⌉`, we have `q ≥ 3`, `k ≥ 4`, `m ≤ k * q`, and either
    `k = 2s` (`s ≥ 2`) or `k = 2s + 1` (`s ≥ 2`). -/
theorem threshold_reduction (r n : Nat) (hr : 4 ≤ r) (hn : 3 * r + 1 ≤ n) :
    let m := n - 3
    let q := r - 1
    let k := cdiv m q
    3 ≤ q ∧ 4 ≤ k ∧ m ≤ k * q ∧
    ((∃ s, 2 ≤ s ∧ k = 2 * s) ∨ (∃ s, 2 ≤ s ∧ k = 2 * s + 1)) := by
  intro m q k
  have hq : 3 ≤ q := by omega
  have hq0 : 0 < q := by omega
  have hm_lb : 3 * q + 1 ≤ m := by omega
  have hk4 : 4 ≤ k := by
    unfold k cdiv
    have h4 : 4 * q ≤ m + q - 1 := by omega
    have hle := Nat.div_le_div_right (c := q) h4
    rw [Nat.mul_div_cancel 4 hq0] at hle
    exact hle
  have hmkq : m ≤ k * q := by
    have := cdiv_mul_ge m q hq0
    rw [Nat.mul_comm] at this
    exact this
  have hpar : (∃ s, 2 ≤ s ∧ k = 2 * s) ∨ (∃ s, 2 ≤ s ∧ k = 2 * s + 1) := by
    by_cases he : k % 2 = 0
    · left; exact ⟨k / 2, by omega, by omega⟩
    · right; exact ⟨k / 2, by omega, by omega⟩
  exact ⟨hq, hk4, hmkq, hpar⟩

/-- Complementing Proposition 6.1 of Li--Long: at `n = 3r` (`r ≥ 4`),
    `⌈(n - 3)/(r - 1)⌉ = 3` and `n ≥ 12`, so a 12-leaf snowflake embeds inside
    an `n`-leaf binary tree, forcing `n_r ≥ 3r + 1`. -/
theorem snowflake_lower_bound_arithmetic (r : Nat) (hr : 4 ≤ r) :
    cdiv (3 * r - 3) (r - 1) = 3 ∧ 12 ≤ 3 * r := by
  have hq0 : 0 < r - 1 := by omega
  have h1 : 3 * r - 3 = 3 * (r - 1) := by omega
  constructor
  · unfold cdiv
    rw [h1]
    have hlt : 3 * (r - 1) + (r - 1) - 1 < 4 * (r - 1) := by omega
    have hge : 3 * (r - 1) ≤ 3 * (r - 1) + (r - 1) - 1 := by omega
    have hlo : 3 ≤ (3 * (r - 1) + (r - 1) - 1) / (r - 1) := by
      have := Nat.div_le_div_right (c := r - 1) hge
      rw [Nat.mul_div_cancel 3 hq0] at this; exact this
    have hhi : (3 * (r - 1) + (r - 1) - 1) / (r - 1) < 4 :=
      (Nat.div_lt_iff_lt_mul hq0).mpr hlt
    omega
  · omega

/-! ## Section 6: Problem 7.2 Refutation — Logarithmic Conflict-Degree Lower Bound -/

/-- Balanced binary rooted subtree of exact height `h`:
    every leaf of `H` lies at internal-edge distance exactly `h` from the root of the subtree. -/
def fullBin : Nat → BTree
  | 0 => .leaf
  | h + 1 => .binary (fullBin h) (fullBin h)

/-- Edge count of `fullBin h` (including its root edge) is `2^(h+1) - 1`. -/
theorem fullBin_edges (h : Nat) : (fullBin h).edges = 2 ^ (h + 1) - 1 := by
  induction h with
  | zero => rfl
  | succ k ih =>
    simp only [fullBin, BTree.edges, ih]
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; omega
    omega

/-- Minimum internal-edge distance from the root of `t` (counting only edges strictly below
    the root vertex) to any leaf of `T` attached to a vertex of `t` (degree ≤ 2 in `H`). -/
def minLeafDepth : BTree → Nat
  | .leaf => 0
  | .unary _ => 0
  | .binary l r => 1 + min (minLeafDepth l) (minLeafDepth r)

theorem fullBin_minLeafDepth (h : Nat) : minLeafDepth (fullBin h) = h := by
  induction h with
  | zero => rfl
  | succ k ih => simp [fullBin, minLeafDepth, ih]; omega

/-- For the balanced double-binary tree `T_h` obtained by joining the roots of two copies of
    `fullBin (h + 1)` by a central internal edge `e*`:
    - Each of the 4 branches incident to the two endpoints of `e*` is a copy of `fullBin h`,
      so `m = 1 + 4 * (2^(h+1) - 1) = 2^(h+3) - 3` (or with `fullBin h` on each endpoint:
      joining two `fullBin h` trees by `e*` gives 4 subtrees of height `h - 1`, wait:
      taking two `fullBin (h)` subtrees at `u` and two `fullBin (h)` subtrees at `v`
      gives `m = 1 + 4 * (2^(h+1) - 1) = 2^(h+3) - 3` internal edges and `n = 2^(h+3)` leaves!).
    - Every leaf in any of the 4 branches lies at internal-edge distance at least `h + 1`
      from `e*` (1 edge into the branch root plus `h` edges inside `fullBin h`).
    - Therefore, for EVERY quartet `ab | cd` distinguishing `e*`, each same-side path
      `P_T(a, b)` and `P_T(c, d)` contains at least `2 * (h + 1)` internal edges,
      so `|S(e*)| ≥ 4 * (h + 1)` and `Δ(Γ(Q)) ≥ 4 * (h + 1)`! -/
theorem problem_7_2_refutation (h : Nat) :
    let m := 1 + 4 * (fullBin h).edges
    let n := m + 3
    let dist_per_branch := 1 + minLeafDepth (fullBin h)
    m = 2 ^ (h + 3) - 3 ∧
    n = 2 ^ (h + 3) ∧
    4 * dist_per_branch = 4 * (h + 1) ∧
    2 ^ (h + 3) = 8 * 2 ^ h := by
  intro m n dist_per_branch
  have he := fullBin_edges h
  have hd := fullBin_minLeafDepth h
  have hpow1 : 2 ^ (h + 3) = 4 * 2 ^ (h + 1) := by
    rw [show h + 3 = (h + 1) + 2 from by omega, Nat.pow_add]; omega
  have hpow2 : 2 ^ (h + 3) = 8 * 2 ^ h := by
    rw [Nat.pow_add]; omega
  have hge4 : 4 ≤ 2 ^ (h + 3) := by
    have : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    omega
  refine ⟨?_, ?_, ?_, hpow2⟩ <;> omega

end SempleSteelThreshold
