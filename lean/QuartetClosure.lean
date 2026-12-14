/-!
# Semidyadic Quartet Closure, Soundness, and Caterpillar Closure

Formalizes:
1. Abstract binary phylogenetic tree splits and quartet display.
2. Inductive definition of semidyadic closure `SemidyadicClosure Q₀` under
   rules (D1) and (D2), with symmetry of quartets.
3. Soundness Theorem: if every quartet in `Q₀` is displayed by a split system
   (phylogenetic tree `T'`), then every quartet in `SemidyadicClosure Q₀` is
   also displayed by `T'`.
4. Universal Caterpillar Closure Theorem: for any ordered taxon sequence
   `0, 1, ..., L + 2`, the `L` consecutive local quartets
     `{t, t+1} | {t+2, t+3}`  (`t = 0, ..., L - 1`)
   generate EVERY ordered quartet `{a, b} | {c, d}` (`a < b < c < d ≤ L + 2`)
   inside the semidyadic closure!
-/

namespace QuartetClosure

/-- An ordered quartet `ab | cd` on taxon type `α`. -/
structure Quartet (α : Type) where
  a : α
  b : α
  c : α
  d : α
  deriving Repr, DecidableEq

/-- Semidyadic closure of an initial quartet set `Q₀`, including standard
    quartet symmetries and the two dyadic inference rules:
    - (D1): `ab | cd` and `ab | ce` ⇒ `ab | de`
    - (D2): `ab | cd` and `ac | de` ⇒ `ab | ce`, `ab | de`, `bc | de`. -/
inductive SemidyadicClosure {α : Type} (Q₀ : Quartet α → Prop) : Quartet α → Prop where
  | base {q : Quartet α} : Q₀ q → SemidyadicClosure Q₀ q
  | swapL {a b c d : α} :
      SemidyadicClosure Q₀ ⟨a, b, c, d⟩ → SemidyadicClosure Q₀ ⟨b, a, c, d⟩
  | swapR {a b c d : α} :
      SemidyadicClosure Q₀ ⟨a, b, c, d⟩ → SemidyadicClosure Q₀ ⟨a, b, d, c⟩
  | flip {a b c d : α} :
      SemidyadicClosure Q₀ ⟨a, b, c, d⟩ → SemidyadicClosure Q₀ ⟨c, d, a, b⟩
  | d1 {a b c d e : α} :
      SemidyadicClosure Q₀ ⟨a, b, c, d⟩ →
      SemidyadicClosure Q₀ ⟨a, b, c, e⟩ →
      SemidyadicClosure Q₀ ⟨a, b, d, e⟩
  | d2_abce {a b c d e : α} :
      SemidyadicClosure Q₀ ⟨a, b, c, d⟩ →
      SemidyadicClosure Q₀ ⟨a, c, d, e⟩ →
      SemidyadicClosure Q₀ ⟨a, b, c, e⟩
  | d2_abde {a b c d e : α} :
      SemidyadicClosure Q₀ ⟨a, b, c, d⟩ →
      SemidyadicClosure Q₀ ⟨a, c, d, e⟩ →
      SemidyadicClosure Q₀ ⟨a, b, d, e⟩
  | d2_bcde {a b c d e : α} :
      SemidyadicClosure Q₀ ⟨a, b, c, d⟩ →
      SemidyadicClosure Q₀ ⟨a, c, d, e⟩ →
      SemidyadicClosure Q₀ ⟨b, c, d, e⟩

/-! ## Section 1: Soundness of Semidyadic Closure on Phylogenetic Split Systems -/

/-- A split on `α` is represented by a Boolean indicator `s : α → Bool`.
    It displays quartet `ab | cd` when `s a = s b`, `s c = s d`, and `s a ≠ s c`. -/
def SplitDisplays {α : Type} (s : α → Bool) (q : Quartet α) : Prop :=
  s q.a = s q.b ∧ s q.c = s q.d ∧ s q.a ≠ s q.c

/-- Compatibility of two splits (the classical pairwise Buneman condition):
    at least one of the four intersections `(false,false)`, `(false,true)`,
    `(true,false)`, `(true,true)` is empty. -/
def SplitsCompatible {α : Type} (s₁ s₂ : α → Bool) : Prop :=
  (∀ x, ¬ (s₁ x = false ∧ s₂ x = false)) ∨
  (∀ x, ¬ (s₁ x = false ∧ s₂ x = true)) ∨
  (∀ x, ¬ (s₁ x = true ∧ s₂ x = false)) ∨
  (∀ x, ¬ (s₁ x = true ∧ s₂ x = true))

/-- A compatible split system `Σ` (such as the splits of any phylogenetic tree `T'`). -/
structure SplitSystem (α : Type) where
  mem : (α → Bool) → Prop
  compat : ∀ s₁ s₂, mem s₁ → mem s₂ → SplitsCompatible s₁ s₂

/-- A split system displays a quartet `q` if some split in the system displays `q`. -/
def SystemDisplays {α : Type} (S : SplitSystem α) (q : Quartet α) : Prop :=
  ∃ s, S.mem s ∧ SplitDisplays s q

/-- Helper: if two compatible splits display `ab | cd` and `ab | ce`, then one of
    the two splits already displays `ab | de`! -/
private theorem compat_d1 {α : Type} {s₁ s₂ : α → Bool} {a b c d e : α}
    (hc : SplitsCompatible s₁ s₂)
    (h1 : SplitDisplays s₁ ⟨a, b, c, d⟩)
    (h2 : SplitDisplays s₂ ⟨a, b, c, e⟩) :
    SplitDisplays s₁ ⟨a, b, d, e⟩ ∨ SplitDisplays s₂ ⟨a, b, d, e⟩ := by
  rcases h1 with ⟨hab1, hcd1, hne1⟩
  rcases h2 with ⟨hab2, hce2, hne2⟩
  dsimp at hab1 hcd1 hne1 hab2 hce2 hne2
  by_cases h : s₁ e = s₁ d
  · left
    exact ⟨hab1, h.symm, by rw [← hcd1]; exact hne1⟩
  · by_cases h' : s₂ d = s₂ e
    · right
      exact ⟨hab2, h', by rw [h', ← hce2]; exact hne2⟩
    · exfalso
      cases ha1 : s₁ a <;> cases hc1 : s₁ c <;> cases hd1 : s₁ d <;> cases he1 : s₁ e <;>
      cases ha2 : s₂ a <;> cases hc2 : s₂ c <;> cases hd2 : s₂ d <;> cases he2 : s₂ e <;>
      (try simp_all) <;>
      (rcases hc with hf | hf | hf | hf <;>
       first
       | exact hf a (by simp_all)
       | exact hf c (by simp_all)
       | exact hf d (by simp_all)
       | exact hf e (by simp_all))

/-- Helper: if two compatible splits display `ab | cd` and `ac | de`, then:
    - `s₁` already displays `ab | ce` and `ab | de`, and
    - `s₂` already displays `bc | de`! -/
private theorem compat_d2 {α : Type} {s₁ s₂ : α → Bool} {a b c d e : α}
    (hc : SplitsCompatible s₁ s₂)
    (h1 : SplitDisplays s₁ ⟨a, b, c, d⟩)
    (h2 : SplitDisplays s₂ ⟨a, c, d, e⟩) :
    SplitDisplays s₁ ⟨a, b, c, e⟩ ∧
    SplitDisplays s₁ ⟨a, b, d, e⟩ ∧
    SplitDisplays s₂ ⟨b, c, d, e⟩ := by
  rcases h1 with ⟨hab1, hcd1, hne1⟩
  rcases h2 with ⟨hac2, hde2, hne2⟩
  dsimp at hab1 hcd1 hne1 hac2 hde2 hne2
  -- Exhaustive Boolean truth table on `(s₁ a, s₁ c, s₁ e, s₂ a, s₂ b, s₂ d)`!
  have hs1e : s₁ e = s₁ c := by
    cases ha1 : s₁ a <;> cases hc1 : s₁ c <;> cases he1 : s₁ e <;>
    cases ha2 : s₂ a <;> cases hd2 : s₂ d <;>
    (try simp_all) <;>
    (rcases hc with h | h | h | h <;>
     first
     | exact False.elim (h a (by simp_all))
     | exact False.elim (h c (by simp_all))
     | exact False.elim (h d (by simp_all))
     | exact False.elim (h e (by simp_all)))
  have hs2b : s₂ b = s₂ a := by
    cases ha1 : s₁ a <;> cases hc1 : s₁ c <;> cases ha2 : s₂ a <;>
    cases hb2 : s₂ b <;> cases hd2 : s₂ d <;>
    (try simp_all) <;>
    (rcases hc with h | h | h | h <;>
     first
     | exact False.elim (h a (by simp_all))
     | exact False.elim (h b (by simp_all))
     | exact False.elim (h c (by simp_all))
     | exact False.elim (h d (by simp_all)))
  refine ⟨⟨hab1, hs1e.symm, hne1⟩, ⟨hab1, by rw [← hcd1, hs1e], by rw [← hcd1]; exact hne1⟩,
          ⟨by rw [hs2b, hac2], hde2, by rw [hs2b]; exact hne2⟩⟩

/-- Soundness of Semidyadic Closure: every compatible split system (phylogenetic tree)
    displaying `Q₀` automatically displays every quartet in `SemidyadicClosure Q₀`. -/
theorem semidyadic_sound {α : Type} (S : SplitSystem α) (Q₀ : Quartet α → Prop)
    (hbase : ∀ q, Q₀ q → SystemDisplays S q) :
    ∀ q, SemidyadicClosure Q₀ q → SystemDisplays S q := by
  intro q hq
  induction hq with
  | base h => exact hbase _ h
  | swapL _ ih =>
    rcases ih with ⟨s, hs, hab, hcd, hne⟩
    exact ⟨s, hs, hab.symm, hcd, by rw [← hab]; exact hne⟩
  | swapR _ ih =>
    rcases ih with ⟨s, hs, hab, hcd, hne⟩
    exact ⟨s, hs, hab, hcd.symm, by rw [← hcd]; exact hne⟩
  | flip _ ih =>
    rcases ih with ⟨s, hs, hab, hcd, hne⟩
    exact ⟨s, hs, hcd, hab, Ne.symm hne⟩
  | d1 _ _ ih1 ih2 =>
    rcases ih1 with ⟨s₁, hs₁, h1⟩
    rcases ih2 with ⟨s₂, hs₂, h2⟩
    rcases compat_d1 (S.compat s₁ s₂ hs₁ hs₂) h1 h2 with h | h
    · exact ⟨s₁, hs₁, h⟩
    · exact ⟨s₂, hs₂, h⟩
  | d2_abce _ _ ih1 ih2 =>
    rcases ih1 with ⟨s₁, hs₁, h1⟩
    rcases ih2 with ⟨s₂, hs₂, h2⟩
    exact ⟨s₁, hs₁, (compat_d2 (S.compat s₁ s₂ hs₁ hs₂) h1 h2).1⟩
  | d2_abde _ _ ih1 ih2 =>
    rcases ih1 with ⟨s₁, hs₁, h1⟩
    rcases ih2 with ⟨s₂, hs₂, h2⟩
    exact ⟨s₁, hs₁, (compat_d2 (S.compat s₁ s₂ hs₁ hs₂) h1 h2).2.1⟩
  | d2_bcde _ _ ih1 ih2 =>
    rcases ih1 with ⟨s₁, hs₁, h1⟩
    rcases ih2 with ⟨s₂, hs₂, h2⟩
    exact ⟨s₂, hs₂, (compat_d2 (S.compat s₁ s₂ hs₁ hs₂) h1 h2).2.2⟩

/-! ## Section 2: Universal Caterpillar Semidyadic Closure Theorem -/

/-- The `L` consecutive local quartets along a caterpillar with ordered leaves `0, 1, ..., L + 2`:
    `Q_cat L` consists of `⟨t, t+1, t+2, t+3⟩` for `t < L`. -/
def CatLocal (L : Nat) (q : Quartet Nat) : Prop :=
  ∃ t, t < L ∧ q = ⟨t, t + 1, t + 2, t + 3⟩

/-- Universal Caterpillar Semidyadic Closure Theorem:
    For EVERY `L ≥ 1` and EVERY ordered 4-tuple `a < b < c < d ≤ L + 2`,
    the quartet `ab | cd` lies in `SemidyadicClosure (CatLocal L)`.
    Proved by a 10-line strong induction on `span = d - a`. -/
theorem caterpillar_closure (L : Nat) :
    ∀ span a b c d,
      d - a = span → a < b → b < c → c < d → d ≤ L + 2 →
      SemidyadicClosure (CatLocal L) ⟨a, b, c, d⟩ := by
  intro span
  induction span using Nat.strongRecOn with
  | ind span ih =>
    intro a b c d hspan hab hbc hcd hd
    by_cases hbase : span = 3
    · have hb : b = a + 1 := by omega
      have hc : c = a + 2 := by omega
      have hdeq : d = a + 3 := by omega
      subst hb; subst hc; subst hdeq
      exact SemidyadicClosure.base ⟨a, by omega, rfl⟩
    · by_cases h1 : a + 1 < b
      · -- Subcase 1: x = a + 1 satisfies a < x < b < c < d
        have q1 := ih (c - a) (by omega) a (a + 1) b c rfl (by omega) h1 hbc (by omega)
        have q2 := ih (d - (a + 1)) (by omega) (a + 1) b c d rfl h1 hbc hcd hd
        exact SemidyadicClosure.d2_bcde (SemidyadicClosure.swapL q1) q2
      · by_cases h2 : b + 1 < c
        · -- Subcase 2: x = b + 1 satisfies a < b < x < c < d
          have q1 := ih (c - a) (by omega) a b (b + 1) c rfl hab (by omega) h2 (by omega)
          have q2 := ih (d - b) (by omega) b (b + 1) c d rfl (by omega) h2 hcd hd
          exact SemidyadicClosure.swapL (SemidyadicClosure.d2_abde (SemidyadicClosure.swapL q1) q2)
        · -- Subcase 3: c + 1 < d, so x = c + 1 satisfies a < b < c < x < d
          have h3 : c + 1 < d := by omega
          have q1 := ih ((c + 1) - a) (by omega) a b c (c + 1) rfl hab hbc (by omega) (by omega)
          have q2 := ih (d - b) (by omega) b c (c + 1) d rfl hbc (by omega) h3 hd
          exact SemidyadicClosure.swapL (SemidyadicClosure.d2_abce (SemidyadicClosure.swapL q1) q2)

end QuartetClosure
