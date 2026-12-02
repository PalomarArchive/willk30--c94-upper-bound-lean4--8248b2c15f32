module

public import C94.Separation

/-!
# C94 — quota invariants of the concrete v4 machine (PROOF.md § "Quotas and basic classes")

Proved as invariants of every reachable state of `v4 τ hτ`:

* `QS` : for every small class `j` and supported type `i`,
  `n_i ≤ α_i n + 1` (deviation `e_i ≤ 1`), where `n = Σ_i n_i`;
* `QT` : the same for every tiny band;
* `QL` : for every large class, `P ≤ ⌊d n⌋` and `d n - P ≤ 2` (hence `0 ≤ dn - P ≤ 2` and
  `a n ≤ S ≤ a n + 2`).

These are exactly the hypotheses `he` of `pool_charge_bound`, `small_class_deficit`,
`tiny_band_deficit` and the quota hypotheses of `suffix_counts`, `threshold_potential`,
`anchor_charge` (Charging/ThresholdClass/AnchorDiscount).
-/

@[expose] public section

namespace C94

open Classical

def QS (τ : Table) (nS : ℕ → ℕ → ℕ) : Prop :=
  ∀ j, τ.L < j → j ≤ τ.M → ∀ i ∈ τ.stypes j,
    (nS j i : ℝ) ≤ τ.salpha j i * (∑ k ∈ τ.stypes j, (nS j k : ℝ)) + 1

def QT (τ : Table) (nT : ℕ → ℕ → ℕ) : Prop :=
  ∀ k, ∀ i ∈ τ.ttypes, (nT k i : ℝ) ≤ τ.talpha i * (∑ l ∈ τ.ttypes, (nT k l : ℝ)) + 1

def QL (τ : Table) (nL pL : ℕ → ℕ) : Prop :=
  ∀ j, pL j ≤ ⌊τ.d j * nL j⌋₊ ∧ τ.d j * nL j - pL j ≤ 2

structure QInv (τ : Table) (s : State) : Prop where
  qs : QS τ s.nS
  qt : QT τ s.nT
  ql : QL τ s.nL s.pL

lemma QInv.of_ctr {τ : Table} {s s' : State} (h : QInv τ s) (h1 : s'.nS = s.nS)
    (h2 : s'.nT = s.nT) (h3 : s'.nL = s.nL) (h4 : s'.pL = s.pL) : QInv τ s' :=
  ⟨h1 ▸ h.qs, h2 ▸ h.qt, h3 ▸ h4 ▸ h.ql⟩

section Lemmas
variable {τ : Table} (hτ : τ.WF)
include hτ

omit hτ in
lemma QL_incP {nL pL : ℕ → ℕ} (h : QL τ nL pL) {j : ℕ} (hlt : pL j < ⌊τ.d j * nL j⌋₊) :
    QL τ nL (Function.update pL j (pL j + 1)) := by
  intro j'
  by_cases hj : j' = j
  · subst hj
    simp only [Function.update_self]
    refine ⟨hlt, ?_⟩
    have := (h j').2; push_cast; linarith
  · rw [Function.update_of_ne hj]; exact h j'

lemma QL_incN {nL pL : ℕ → ℕ} (h : QL τ nL pL) {j : ℕ} (heq : pL j = ⌊τ.d j * nL j⌋₊) :
    QL τ (Function.update nL j (nL j + 1)) pL := by
  intro j'
  by_cases hj : j' = j
  · subst hj
    simp only [Function.update_self]
    have hd := hτ.d_pos j'; have hd1 := hτ.d_le j'
    refine ⟨?_, ?_⟩
    · rw [heq]; exact Nat.floor_le_floor (by push_cast; nlinarith)
    · have : τ.d j' * nL j' - pL j' < 1 := by
        rw [heq]; have := Nat.lt_floor_add_one (τ.d j' * nL j'); linarith
      push_cast; linarith
  · rw [Function.update_of_ne hj]; exact h j'

lemma QL_newPair {nL pL : ℕ → ℕ} (h : QL τ nL pL) {j : ℕ} (hlt : pL j < ⌊τ.d j * nL j⌋₊) :
    QL τ (Function.update nL j (nL j + 1)) (Function.update pL j (pL j + 1)) := by
  intro j'
  by_cases hj : j' = j
  · subst hj
    simp only [Function.update_self]
    have hd := hτ.d_pos j'; have hd1 := hτ.d_le j'
    refine ⟨le_trans hlt (Nat.floor_le_floor (by push_cast; nlinarith)), ?_⟩
    have := (h j').2; push_cast; linarith
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact h j'

lemma QS_inc {nS : ℕ → ℕ → ℕ} (h : QS τ nS) {j : ℕ} (hjL : τ.L < j) (hjM : j ≤ τ.M) :
    QS τ (Function.update nS j (Function.update (nS j) (chooseType (τ.stypes j) (τ.salpha j) (nS j))
      (nS j (chooseType (τ.stypes j) (τ.salpha j) (nS j)) + 1))) := by
  intro j' hj'L hj'M i hi
  by_cases hj : j' = j
  · subst hj
    simp only [Function.update_self]
    have hα : ∀ i ∈ τ.stypes j', 0 ≤ τ.salpha j' i := fun i _ => hτ.salpha_nonneg j' i
    have hmem := chooseType_mem (α := τ.salpha j') (n := nS j') (hτ.stypes_ne j' hjL hjM)
    have hspec := chooseType_spec (n := nS j') hα (hτ.salpha_sum j' hjL hjM)
    exact quota_step _ _ hα (nS j') (h j' hjL hjM) _ hmem hspec.2 i hi
  · simp only [Function.update_of_ne hj]; exact h j' hj'L hj'M i hi

lemma QT_inc {nT : ℕ → ℕ → ℕ} (h : QT τ nT) (k : ℕ) :
    QT τ (Function.update nT k (Function.update (nT k) (chooseType τ.ttypes τ.talpha (nT k))
      (nT k (chooseType τ.ttypes τ.talpha (nT k)) + 1))) := by
  intro k' i hi
  by_cases hk : k' = k
  · subst hk
    simp only [Function.update_self]
    have hα : ∀ i ∈ τ.ttypes, 0 ≤ τ.talpha i := fun i _ => hτ.talpha_nonneg i
    have hmem := chooseType_mem (α := τ.talpha) (n := nT k') hτ.ttypes_ne
    have hspec := chooseType_spec (n := nT k') hα hτ.talpha_sum
    exact quota_step _ _ hα (nT k') (h k') _ hmem hspec.2 i hi
  · simp only [Function.update_of_ne hk]; exact h k' i hi

end Lemmas

/-! ## Counter behaviour of the rules -/

section Rules
variable {τ : Table}

lemma placeNeg_ctr (s : State) (c : Cont) :
    (placeNeg τ s c).nS = s.nS ∧ (placeNeg τ s c).nT = s.nT ∧ (placeNeg τ s c).nL = s.nL ∧
      ((placeNeg τ s c).pL = s.pL ∨ ∃ j, s.pL j < ⌊τ.d j * s.nL j⌋₊ ∧
        (placeNeg τ s c).pL = Function.update s.pL j (s.pL j + 1)) := by
  unfold placeNeg
  split
  · exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
  · split
    · rename_i B hB
      have hmem := List.mem_filter.1 (mem_of_argmax hB)
      obtain ⟨-, j, hk, hlt, -⟩ := of_decide_eq_true hmem.2
      simp only [hk]
      exact ⟨rfl, rfl, rfl, Or.inr ⟨j, hlt, rfl⟩⟩
    · exact ⟨rfl, rfl, rfl, Or.inl rfl⟩

lemma placePos_ctr (s : State) (c : Cont) :
    (placePos s c).nS = s.nS ∧ (placePos s c).nT = s.nT ∧ (placePos s c).nL = s.nL ∧
      (placePos s c).pL = s.pL := by
  unfold placePos
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

lemma placeOrd_ctr (s : State) (c : Cont) :
    (placeOrd τ s c).nS = s.nS ∧ (placeOrd τ s c).nT = s.nT ∧ (placeOrd τ s c).nL = s.nL ∧
      ((placeOrd τ s c).pL = s.pL ∨ ∃ j, s.pL j < ⌊τ.d j * s.nL j⌋₊ ∧
        (placeOrd τ s c).pL = Function.update s.pL j (s.pL j + 1)) := by
  unfold placeOrd
  split_ifs
  · obtain ⟨h1, h2, h3, h4⟩ := placePos_ctr s c; exact ⟨h1, h2, h3, Or.inl h4⟩
  · exact placeNeg_ctr s c

variable (hτ : τ.WF)
include hτ

omit hτ in
lemma QL_placeOrd {s : State} (h : QL τ s.nL s.pL) (c : Cont) :
    QL τ (placeOrd τ s c).nL (placeOrd τ s c).pL := by
  obtain ⟨-, -, h3, h4⟩ := placeOrd_ctr (τ := τ) s c
  rw [h3]
  rcases h4 with h4 | ⟨j, hlt, h4⟩
  · rw [h4]; exact h
  · rw [h4]; exact QL_incP h hlt

omit hτ in
theorem qinv_stepHuge {s : State} (h : QInv τ s) (x : Item) : QInv τ (stepHuge s x) := by
  unfold stepHuge; split <;> exact h.of_ctr rfl rfl rfl rfl

theorem qinv_stepLarge {s : State} (h : QInv τ s) (j : ℕ) (x : Item) :
    QInv τ (stepLarge τ s j x) := by
  unfold stepLarge
  split
  · exact h.of_ctr rfl rfl rfl rfl
  · split_ifs with hP
    · split
      · exact ⟨h.qs, h.qt, QL_incN hτ h.ql hP⟩
      · exact ⟨h.qs, h.qt, QL_incN hτ h.ql hP⟩
    · have hlt : s.pL j < ⌊τ.d j * s.nL j⌋₊ := lt_of_le_of_ne (h.ql j).1 hP
      split
      · exact ⟨h.qs, h.qt, QL_newPair hτ h.ql hlt⟩
      · split
        · exact ⟨h.qs, h.qt, QL_incP h.ql hlt⟩
        · exact ⟨h.qs, h.qt, QL_newPair hτ h.ql hlt⟩

theorem qinv_stepSmall {s : State} (h : QInv τ s) {j : ℕ} (hjL : τ.L < j) (hjM : j ≤ τ.M)
    (x : Item) : QInv τ (stepSmall τ s j x) := by
  unfold stepSmall
  split
  · exact h.of_ctr rfl rfl rfl rfl
  · obtain ⟨h1, h2, -, -⟩ := placeOrd_ctr (τ := τ) s
      ⟨Kind.small j (chooseType (τ.stypes j) (τ.salpha j) (s.nS j)),
        (chooseType (τ.stypes j) (τ.salpha j) (s.nS j) : ℝ) * τ.ub j, [x], s.time⟩
    refine ⟨?_, ?_, QL_placeOrd h.ql _⟩
    · show QS τ (Function.update (placeOrd τ s _).nS j _)
      rw [h1]; exact QS_inc hτ h.qs hjL hjM
    · show QT τ (placeOrd τ s _).nT
      rw [h2]; exact h.qt

theorem qinv_stepTiny {s : State} (h : QInv τ s) (k : ℕ) (x : Item) :
    QInv τ (stepTiny τ s k x) := by
  unfold stepTiny
  split
  · exact h.of_ctr rfl rfl rfl rfl
  · obtain ⟨h1, h2, -, -⟩ := placeOrd_ctr (τ := τ) s
      ⟨Kind.tiny k (chooseType τ.ttypes τ.talpha (s.nT k)),
        τ.T (chooseType τ.ttypes τ.talpha (s.nT k)), [x], s.time⟩
    refine ⟨?_, ?_, QL_placeOrd h.ql _⟩
    · show QS τ (placeOrd τ s _).nS
      rw [h1]; exact h.qs
    · show QT τ (Function.update (placeOrd τ s _).nT k _)
      rw [h2]; exact QT_inc hτ h.qt k

/-- **The quota invariants are preserved by every v4 transition.** -/
theorem qinv_step {s : State} (h : QInv τ s) (x : Item) : QInv τ (step τ s x) := by
  have hd : QInv τ (dispatch τ s x) := by
    unfold dispatch
    split_ifs with h1 h2 h3
    · exact qinv_stepHuge h x
    · exact qinv_stepLarge hτ h _ x
    · obtain ⟨-, hjM, -, -⟩ := hτ.cls_spec h2 (not_lt.1 h1)
      exact qinv_stepSmall hτ h (not_le.1 h3) hjM x
    · exact qinv_stepTiny hτ h _ x
  exact hd.of_ctr rfl rfl rfl rfl

end Rules

lemma qinv_init (τ : Table) : QInv τ State.init := by
  refine ⟨?_, ?_, ?_⟩
  · intro j _ _ i hi
    simp only [State.init, Nat.cast_zero, Finset.sum_const_zero, mul_zero, zero_add]
    norm_num
  · intro k i hi
    simp only [State.init, Nat.cast_zero, Finset.sum_const_zero, mul_zero, zero_add]
    norm_num
  · intro j; simp [State.init]

/-- **Quota invariants of the v4 run** after every prefix of every input. -/
theorem v4_quota (τ : Table) (hτ : τ.WF) (I : List Item) : QInv τ ((v4 τ hτ).run I) := by
  induction I using List.reverseRecOn with
  | nil => exact qinv_init τ
  | append_singleton I x ih =>
    rw [OnlineAlg.run_append_single]
    exact qinv_step hτ ih x

/-- The large-class quota bounds `dn - 2 ≤ P ≤ dn` and `a n ≤ S ≤ a n + 2` (`S = n - P`)
for every large class after every prefix. -/
theorem v4_large_quota (τ : Table) (hτ : τ.WF) (I : List Item) (j : ℕ) :
    let s := (v4 τ hτ).run I
    τ.d j * s.nL j - 2 ≤ s.pL j ∧ (s.pL j : ℝ) ≤ τ.d j * s.nL j ∧
      (1 - τ.d j) * s.nL j ≤ (s.nL j : ℝ) - s.pL j ∧
      (s.nL j : ℝ) - s.pL j ≤ (1 - τ.d j) * s.nL j + 2 := by
  intro s
  obtain ⟨h1, h2⟩ := (v4_quota τ hτ I).ql j
  have hP : (s.pL j : ℝ) ≤ τ.d j * s.nL j :=
    le_trans (by exact_mod_cast h1) (Nat.floor_le (mul_nonneg (hτ.d_pos j).le (Nat.cast_nonneg _)))
  refine ⟨by linarith, hP, by linarith, by linarith⟩

/-- The ordinary-pool deviation bound `e_i ≤ 1` (small classes) after every prefix. -/
theorem v4_small_dev (τ : Table) (hτ : τ.WF) (I : List Item) (j : ℕ) (hjL : τ.L < j)
    (hjM : j ≤ τ.M) : ∀ i ∈ τ.stypes j,
      (((v4 τ hτ).run I).nS j i : ℝ) - τ.salpha j i * ∑ k ∈ τ.stypes j, (((v4 τ hτ).run I).nS j k : ℝ)
        ≤ 1 := by
  intro i hi
  have := (v4_quota τ hτ I).qs j hjL hjM i hi
  linarith

/-- The ordinary-pool deviation bound `e_i ≤ 1` (tiny bands) after every prefix. -/
theorem v4_tiny_dev (τ : Table) (hτ : τ.WF) (I : List Item) (k : ℕ) : ∀ i ∈ τ.ttypes,
    (((v4 τ hτ).run I).nT k i : ℝ) - τ.talpha i * ∑ l ∈ τ.ttypes, (((v4 τ hτ).run I).nT k l : ℝ)
      ≤ 1 := by
  intro i hi
  have := (v4_quota τ hτ I).qt k i hi
  linarith

end C94
