module

public import C94.Census

/-!
# C94 — a branch-by-branch description of one v4 transition

`StepD τ s x s'` records, for each of the branches of the v4 rules, the primitive operation
that produced `s'` together with the facts the rule checked before choosing it (no declared
pair, quota equality or shortfall, maximality of the promoted singleton, absence of an open
container, ...).  `stepD_dispatch` proves that every transition `dispatch τ s x` is described
by `StepD`; all trace-level invariants of the accounting are then proved by case analysis on
`StepD` instead of on the rules themselves.
-/

@[expose] public section

namespace C94

open Classical

/-- `x` is an item of large class `j`. -/
def LargeX (τ : Table) (j : ℕ) (x : Item) : Prop :=
  2 ≤ j ∧ j ≤ τ.L ∧ τ.b j < x.size ∧ x.size ≤ τ.ub j

/-- `x` is an item of small class `j`. -/
def SmallX (τ : Table) (j : ℕ) (x : Item) : Prop :=
  τ.L < j ∧ j ≤ τ.M ∧ τ.b j < x.size ∧ x.size ≤ τ.ub j ∧ 2 ≤ j

/-- `x` is an item of tiny band `k`. -/
def TinyX (τ : Table) (k : ℕ) (x : Item) : Prop :=
  1 ≤ k ∧ k ≤ τ.nb ∧ τ.bandLo k < x.size ∧ x.size ≤ τ.bandHi k

/-- No declared pair of class `j` is present. -/
def NoDecl (s : State) (j : ℕ) : Prop := ∀ e ∈ s.slots, e.2.2.kind ≠ Kind.pair j true

/-- The containers created on an arrival. -/
def hugeC (s : State) (x : Item) : Cont := ⟨Kind.huge, x.size, [x], s.time⟩
def pairC (τ : Table) (s : State) (j : ℕ) (x : Item) : Cont :=
  ⟨Kind.pair j true, x.size + τ.ub j, [x], s.time⟩
noncomputable def smallI (τ : Table) (s : State) (j : ℕ) : ℕ :=
  chooseType (τ.stypes j) (τ.salpha j) (s.nS j)
noncomputable def smallC (τ : Table) (s : State) (j : ℕ) (x : Item) : Cont :=
  ⟨Kind.small j (smallI τ s j), (smallI τ s j : ℝ) * τ.ub j, [x], s.time⟩
noncomputable def tinyI (τ : Table) (s : State) (k : ℕ) : ℕ :=
  chooseType τ.ttypes τ.talpha (s.nT k)
noncomputable def tinyC (τ : Table) (s : State) (k : ℕ) (x : Item) : Cont :=
  ⟨Kind.tiny k (tinyI τ s k), τ.T (tinyI τ s k), [x], s.time⟩

@[simp] lemma hugeC_kind (s : State) (x : Item) : (hugeC s x).kind = Kind.huge := rfl
@[simp] lemma hugeC_items (s : State) (x : Item) : (hugeC s x).items = [x] := rfl
@[simp] lemma hugeC_res (s : State) (x : Item) : (hugeC s x).res = x.size := rfl
@[simp] lemma pairC_kind (τ : Table) (s : State) (j : ℕ) (x : Item) :
    (pairC τ s j x).kind = Kind.pair j true := rfl
@[simp] lemma pairC_items (τ : Table) (s : State) (j : ℕ) (x : Item) :
    (pairC τ s j x).items = [x] := rfl
@[simp] lemma pairC_res (τ : Table) (s : State) (j : ℕ) (x : Item) :
    (pairC τ s j x).res = x.size + τ.ub j := rfl
@[simp] lemma smallC_kind (τ : Table) (s : State) (j : ℕ) (x : Item) :
    (smallC τ s j x).kind = Kind.small j (smallI τ s j) := rfl
@[simp] lemma smallC_items (τ : Table) (s : State) (j : ℕ) (x : Item) :
    (smallC τ s j x).items = [x] := rfl
@[simp] lemma smallC_res (τ : Table) (s : State) (j : ℕ) (x : Item) :
    (smallC τ s j x).res = (smallI τ s j : ℝ) * τ.ub j := rfl
@[simp] lemma tinyC_kind (τ : Table) (s : State) (k : ℕ) (x : Item) :
    (tinyC τ s k x).kind = Kind.tiny k (tinyI τ s k) := rfl
@[simp] lemma tinyC_items (τ : Table) (s : State) (k : ℕ) (x : Item) :
    (tinyC τ s k x).items = [x] := rfl
@[simp] lemma tinyC_res (τ : Table) (s : State) (k : ℕ) (x : Item) :
    (tinyC τ s k x).res = τ.T (tinyI τ s k) := rfl

/-- Description of `placeOrd τ s c`. -/
inductive PlaceD (τ : Table) (s : State) (c : Cont) : State → Prop
  | join (B : Bin) (hB : B ∈ s.bins) (hl : B.partner = none) : PlaceD τ s c (s.join B c)
  | promote (B : Bin) (j : ℕ) (hB : B ∈ s.bins) (hl : B.partner = none)
      (hk : B.main.kind = Kind.single j true) (hlt : s.pL j < ⌊τ.d j * s.nL j⌋₊)
      (hmax : ∀ B' ∈ s.bins, B'.partner = none → B'.main.kind = Kind.single j true →
        B'.main.res ≤ B.main.res) :
      PlaceD τ s c ((s.promoteJoin τ B j c).incP j)
  | opn : PlaceD τ s c (s.openBin c)

/-- Description of one transition `dispatch τ s x`. -/
inductive StepD (τ : Table) (s : State) (x : Item) : State → Prop
  | hugeJoin (B : Bin) (hB : B ∈ s.bins) (hl : B.partner = none) (hx : 1 / 2 < x.size) :
      StepD τ s x (s.join B (hugeC s x))
  | hugeOpen (hx : 1 / 2 < x.size) : StepD τ s x (s.openBin (hugeC s x))
  | complete (j : ℕ) (e : Bin × Slot × Cont) (he : e ∈ s.slots)
      (hk : e.2.2.kind = Kind.pair j true) (hj : LargeX τ j x) :
      StepD τ s x (s.addAt e.1 e.2.1 x (fun _ => Kind.pair j false))
  | singleJoin (j : ℕ) (B : Bin) (hB : B ∈ s.bins) (hl : B.partner = none) (hq : NoDecl s j)
      (hP : s.pL j = ⌊τ.d j * s.nL j⌋₊) (hj : LargeX τ j x) :
      StepD τ s x ((s.join B ⟨Kind.single j false, x.size, [x], s.time⟩).incN j)
  | singleOpen (j : ℕ) (hq : NoDecl s j) (hP : s.pL j = ⌊τ.d j * s.nL j⌋₊) (hj : LargeX τ j x) :
      StepD τ s x ((s.openBin ⟨Kind.single j true, x.size, [x], s.time⟩).incN j)
  | pairJoin (j : ℕ) (B : Bin) (hB : B ∈ s.bins) (hl : B.partner = none) (hq : NoDecl s j)
      (hP : s.pL j ≠ ⌊τ.d j * s.nL j⌋₊) (hj : LargeX τ j x) :
      StepD τ s x (((s.join B (pairC τ s j x)).incN j).incP j)
  | inplace (j : ℕ) (B : Bin) (hB : B ∈ s.bins) (hl : B.partner = none)
      (hk : B.main.kind = Kind.single j true)
      (hmax : ∀ B' ∈ s.bins, B'.partner = none → B'.main.kind = Kind.single j true →
        B'.main.res ≤ B.main.res)
      (hq : NoDecl s j) (hP : s.pL j ≠ ⌊τ.d j * s.nL j⌋₊) (hj : LargeX τ j x) :
      StepD τ s x ((s.inplace B j (x.size + τ.ub j) x).incP j)
  | pairOpen (j : ℕ) (hq : NoDecl s j) (hP : s.pL j ≠ ⌊τ.d j * s.nL j⌋₊)
      (hnt : ∀ B ∈ s.bins, B.partner = none → B.main.kind ≠ Kind.single j true)
      (hj : LargeX τ j x) :
      StepD τ s x (((s.openBin (pairC τ s j x)).incN j).incP j)
  | smallAdd (j : ℕ) (e : Bin × Slot × Cont) (he : e ∈ s.slots) (i : ℕ)
      (hk : e.2.2.kind = Kind.small j i) (hlen : e.2.2.items.length < i) (hj : SmallX τ j x) :
      StepD τ s x (s.addAt e.1 e.2.1 x id)
  | smallNew (j : ℕ)
      (hnone : ∀ e ∈ s.slots, ¬ ∃ i, e.2.2.kind = Kind.small j i ∧ e.2.2.items.length < i)
      (hj : SmallX τ j x) (s₁ : State) (hp : PlaceD τ s (smallC τ s j x) s₁) :
      StepD τ s x (s₁.incS j (smallI τ s j))
  | tinyAdd (k : ℕ) (e : Bin × Slot × Cont) (he : e ∈ s.slots) (i : ℕ)
      (hk : e.2.2.kind = Kind.tiny k i) (hopen : tinyOpen τ k i e.2.2) (hx : TinyX τ k x) :
      StepD τ s x (s.addAt e.1 e.2.1 x id)
  | tinyNew (k : ℕ)
      (hnone : ∀ e ∈ s.slots, ¬ ∃ i, e.2.2.kind = Kind.tiny k i ∧ tinyOpen τ k i e.2.2)
      (hx : TinyX τ k x) (s₁ : State) (hp : PlaceD τ s (tinyC τ s k x) s₁) :
      StepD τ s x (s₁.incT k (tinyI τ s k))

/-! ## Every transition is described -/

theorem placeD_placeOrd (τ : Table) (s : State) (c : Cont) : PlaceD τ s c (placeOrd τ s c) := by
  unfold placeOrd
  split_ifs with hp
  · unfold placePos
    split
    · rename_i B hB
      obtain ⟨hBm, hl, -, -⟩ := mem_fitLone.1 (List.mem_filter.1 (mem_of_head? hB)).1
      exact PlaceD.join B hBm hl
    · split
      · rename_i B hB
        obtain ⟨hBm, hl, -, -⟩ := mem_fitLone.1 (List.mem_filter.1 (mem_of_argmax hB)).1
        exact PlaceD.join B hBm hl
      · exact PlaceD.opn
  · unfold placeNeg
    split
    · rename_i B hB
      obtain ⟨hBm, hl, -, -⟩ := mem_fitLone.1 (mem_of_head? hB)
      exact PlaceD.join B hBm hl
    · split
      · rename_i B hB
        have hmem := List.mem_filter.1 (mem_of_argmax hB)
        obtain ⟨hl, j, hk, hlt, hfit⟩ := of_decide_eq_true hmem.2
        simp only [hk]
        refine PlaceD.promote B j hmem.1 hl hk hlt ?_
        intro B' hB' hl' hk'
        apply List.le_of_mem_argmax _ hB
        exact List.mem_filter.2 ⟨hB', decide_eq_true ⟨hl', j, hk', hlt, hfit⟩⟩
      · exact PlaceD.opn

lemma noDecl_of {s : State} {j : ℕ}
    (h : (s.slots.filter (fun e => decide (e.2.2.kind = Kind.pair j true))).argmax
      (fun e => e.2.2.stamp) = none) : NoDecl s j := by
  intro e he hk
  have : e ∈ s.slots.filter (fun e => decide (e.2.2.kind = Kind.pair j true)) :=
    List.mem_filter.2 ⟨he, decide_eq_true hk⟩
  rw [List.argmax_eq_none.1 h] at this; simp at this

theorem stepD_stepLarge (τ : Table) (s : State) {j : ℕ} {x : Item} (hj : LargeX τ j x) :
    StepD τ s x (stepLarge τ s j x) := by
  unfold stepLarge
  split
  · rename_i e he
    have hmem := List.mem_filter.1 (mem_of_argmax he)
    exact StepD.complete j e hmem.1 (of_decide_eq_true hmem.2) hj
  · rename_i hnone
    have hq := noDecl_of hnone
    split_ifs with hP
    · split
      · rename_i B hB
        obtain ⟨hBm, hl, -, -⟩ := mem_fitLone.1 (mem_of_argmax hB)
        exact StepD.singleJoin j B hBm hl hq hP hj
      · exact StepD.singleOpen j hq hP hj
    · split
      · rename_i B hB
        obtain ⟨hBm, hl, -, -⟩ := mem_fitLone.1 (mem_of_head? hB)
        exact StepD.pairJoin j B hBm hl hq hP hj
      · split
        · rename_i B hB
          have hmem := List.mem_filter.1 (mem_of_argmax hB)
          obtain ⟨hl, hk⟩ := of_decide_eq_true hmem.2
          refine StepD.inplace j B hmem.1 hl hk ?_ hq hP hj
          intro B' hB' hl' hk'
          apply List.le_of_mem_argmax _ hB
          exact List.mem_filter.2 ⟨hB', decide_eq_true ⟨hl', hk'⟩⟩
        · rename_i hnone2
          refine StepD.pairOpen j hq hP ?_ hj
          intro B hB hl hk
          have : B ∈ s.bins.filter (fun B => decide (B.partner = none ∧
              B.main.kind = Kind.single j true)) := List.mem_filter.2 ⟨hB, decide_eq_true ⟨hl, hk⟩⟩
          rw [List.argmax_eq_none.1 hnone2] at this; simp at this

theorem stepD_stepSmall (τ : Table) (s : State) {j : ℕ} {x : Item} (hj : SmallX τ j x) :
    StepD τ s x (stepSmall τ s j x) := by
  unfold stepSmall
  split
  · rename_i e he
    have hmem := List.mem_of_find?_eq_some he
    have hsome := List.find?_some he
    simp only [decide_eq_true_eq] at hsome
    obtain ⟨i, hk, hlen⟩ := hsome
    exact StepD.smallAdd j e hmem i hk hlen hj
  · rename_i hnone
    refine StepD.smallNew j ?_ hj _ (placeD_placeOrd τ s _)
    intro e he hex
    have := List.find?_eq_none.1 hnone e he
    simp only [decide_eq_true_eq] at this
    exact this hex

theorem stepD_stepTiny (τ : Table) (s : State) {k : ℕ} {x : Item} (hx : TinyX τ k x) :
    StepD τ s x (stepTiny τ s k x) := by
  unfold stepTiny
  split
  · rename_i e he
    have hmem := List.mem_of_find?_eq_some he
    have hsome := List.find?_some he
    simp only [decide_eq_true_eq] at hsome
    obtain ⟨i, hk, hopen⟩ := hsome
    exact StepD.tinyAdd k e hmem i hk hopen hx
  · rename_i hnone
    refine StepD.tinyNew k ?_ hx _ (placeD_placeOrd τ s _)
    intro e he hex
    have := List.find?_eq_none.1 hnone e he
    simp only [decide_eq_true_eq] at this
    exact this hex

theorem stepD_stepHuge (τ : Table) (s : State) {x : Item} (hx : 1 / 2 < x.size) :
    StepD τ s x (stepHuge s x) := by
  unfold stepHuge
  split
  · rename_i B hB
    obtain ⟨hBm, hl, -, -⟩ := mem_fitLone.1 (mem_of_argmax hB)
    exact StepD.hugeJoin B hBm hl hx
  · exact StepD.hugeOpen hx

/-- **Every v4 transition is described by `StepD`.** -/
theorem stepD_dispatch {τ : Table} (hτ : τ.WF) (s : State) (x : Item) :
    StepD τ s x (dispatch τ s x) := by
  unfold dispatch
  split_ifs with h1 h2 h3
  · exact stepD_stepHuge τ s h1
  · obtain ⟨hj2, -, hb, hu⟩ := hτ.cls_spec h2 (not_lt.1 h1)
    exact stepD_stepLarge τ s ⟨hj2, h3, hb, hu⟩
  · obtain ⟨hj2, hjM, hb, hu⟩ := hτ.cls_spec h2 (not_lt.1 h1)
    exact stepD_stepSmall τ s ⟨not_le.1 h3, hjM, hb, hu, hj2⟩
  · obtain ⟨hk1, hk, hl, hh⟩ := hτ.band_spec x.pos (not_lt.1 h2)
    exact stepD_stepTiny τ s ⟨hk1, hk, hl, hh⟩

@[simp] lemma step_views (τ : Table) (s : State) (x : Item) :
    (step τ s x).views = (dispatch τ s x).views := rfl
@[simp] lemma step_bins (τ : Table) (s : State) (x : Item) :
    (step τ s x).bins = (dispatch τ s x).bins := rfl
@[simp] lemma step_nS (τ : Table) (s : State) (x : Item) :
    (step τ s x).nS = (dispatch τ s x).nS := rfl
@[simp] lemma step_nT (τ : Table) (s : State) (x : Item) :
    (step τ s x).nT = (dispatch τ s x).nT := rfl
@[simp] lemma step_nL (τ : Table) (s : State) (x : Item) :
    (step τ s x).nL = (dispatch τ s x).nL := rfl
@[simp] lemma step_pL (τ : Table) (s : State) (x : Item) :
    (step τ s x).pL = (dispatch τ s x).pL := rfl

end C94
