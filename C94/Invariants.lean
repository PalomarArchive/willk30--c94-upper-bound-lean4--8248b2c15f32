module

public import C94.Trace

/-!
# C94 — counting and structural invariants of the concrete v4 machine

Proved by induction over the v4 transitions (via the branch description `StepD`):

* `VOK` (local, per container view):
  - every item of a large pair of class `j` lies in class `j`; the pair has an *anchor item*
    `a` among its items with reservation exactly `a + b_{j-1}`; a declared pair holds one item
    and a regular pair two;
  - every item of a small container of class `j` lies in class `j`, and the container is
    nonempty;
  - a regular (matched) singleton is never alone in its bin.
* `Cnt` (global census):
  - the quota counters equal the actual numbers of containers of each kind:
    `nS j i = #small(j,i)`, `nT k i = #tiny(k,i)`, `nL j = #large(j)`, `pL j = #pair(j)`;
  - every small class and every tiny band has at most one open container;
  - for every class `j`, the counters `(n, P, q, N)` = (containers, pairs, declared pairs,
    items) satisfy `LCInv (d j)`: `N + q = n + P`, `P ≤ ⌊dn⌋`, `dn - P ≤ 2`,
    `(1+d) n ≤ N + 2(1+d)`.
-/

@[expose] public section

namespace C94

open Classical

/-! ## Local invariant -/

/-- Extra per-container facts used by the accounting. -/
def ContX (τ : Table) (c : Cont) : Prop :=
  match c.kind with
  | Kind.pair j decl => (∀ y ∈ c.items, τ.b j < y.size ∧ y.size ≤ τ.ub j) ∧
      (∃ a ∈ c.items, c.res = a.size + τ.ub j) ∧ c.items.length = (if decl then 1 else 2)
  | Kind.small j _ => 2 ≤ j ∧ (∀ y ∈ c.items, τ.b j < y.size) ∧ c.items ≠ []
  | _ => True

/-- Per-view invariant: `ContX`, and a lone container is not a regular singleton. -/
def VOK (τ : Table) (v : Cont × Bool) : Prop :=
  ContX τ v.1 ∧ (v.2 = true → ∀ j, v.1.kind ≠ Kind.single j false)

lemma ContX.mkRegular {τ : Table} {c : Cont} (h : ContX τ c) : ContX τ c.mkRegular := by
  unfold ContX at h ⊢
  rw [Cont.mkRegular_kind, Cont.mkRegular_items, Cont.mkRegular_res]
  cases hk : c.kind <;> rw [hk] at h <;> simp_all [Kind.reg]

lemma vok_repl {τ : Table} {s s' : State} {o n : List (Cont × Bool)} (hR : Repl s s' o n)
    (hv : ∀ v ∈ s.views, VOK τ v) (hn : ∀ v ∈ n, VOK τ v) : ∀ v ∈ s'.views, VOK τ v := by
  intro v hv'
  rcases hR.mem' hv' with h | h
  · exact hn v h
  · exact hv v h

lemma views_of_slots {s : State} {e : Bin × Slot × Cont} (he : e ∈ s.slots) :
    ∃ l, (e.2.2, l) ∈ s.views := by
  obtain ⟨B, hB, he'⟩ := List.mem_flatMap.1 he
  unfold Bin.slotList at he'
  rcases List.mem_cons.1 he' with rfl | he'
  · exact ⟨_, main_view_mem hB⟩
  · cases hp : B.partner with
    | none => rw [hp] at he'; simp at he'
    | some p =>
      rw [hp] at he'; simp at he'; rw [he']
      exact ⟨false, mem_views.2 ⟨B, hB, by simp [Bin.views, hp]⟩⟩

lemma slots_of_views {s : State} {v : Cont × Bool} (hv : v ∈ s.views) :
    ∃ e ∈ s.slots, e.2.2 = v.1 := by
  obtain ⟨B, hB, hv⟩ := mem_views.1 hv
  unfold Bin.views at hv
  rcases List.mem_cons.1 hv with rfl | hv
  · exact ⟨(B, Slot.main, B.main), List.mem_flatMap.2 ⟨B, hB, by simp [Bin.slotList]⟩, rfl⟩
  · cases hp : B.partner with
    | none => rw [hp] at hv; simp at hv
    | some p =>
      rw [hp] at hv; simp at hv; rw [hv]
      exact ⟨(B, Slot.partner, p), List.mem_flatMap.2 ⟨B, hB, by simp [Bin.slotList, hp]⟩, rfl⟩

section VOKStep
variable {τ : Table}

lemma vok_join {s : State} (h : Inv τ s) (hv : ∀ v ∈ s.views, VOK τ v) {B : Bin}
    (hB : B ∈ s.bins) (hl : B.partner = none) {c : Cont} (hc : ContX τ c) :
    ∀ v ∈ (s.join B c).views, VOK τ v := by
  apply vok_repl (repl_join h hB hl c) hv
  have hm := (hv _ (main_view_mem hB)).1
  intro v hv'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
  rcases hv' with rfl | rfl
  · exact ⟨hm.mkRegular, fun h => by simp at h⟩
  · exact ⟨hc, fun h => by simp at h⟩

lemma vok_open {s : State} (hv : ∀ v ∈ s.views, VOK τ v) {c : Cont} (hc : ContX τ c)
    (hnr : ∀ j, c.kind ≠ Kind.single j false) : ∀ v ∈ (s.openBin c).views, VOK τ v := by
  apply vok_repl (repl_open s c) hv
  intro v hv'; simp at hv'; subst hv'; exact ⟨hc, fun _ => hnr⟩

lemma vok_promote {s : State} (h : Inv τ s) (hv : ∀ v ∈ s.views, VOK τ v) {B : Bin}
    (hB : B ∈ s.bins) (hl : B.partner = none) {j : ℕ} (hk : B.main.kind = Kind.single j true)
    {c : Cont} (hc : ContX τ c) : ∀ v ∈ (s.promoteJoin τ B j c).views, VOK τ v := by
  apply vok_repl (repl_promoteJoin h hB hl j c) hv
  have hok := views_contOK h (main_view_mem hB)
  simp only at hok
  unfold ContOK at hok; rw [hk] at hok
  obtain ⟨-, -, y, hy, hr, hyb, hyu⟩ := hok
  intro v hv'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
  rcases hv' with rfl | rfl
  · refine ⟨?_, fun h => by simp at h⟩
    unfold ContX; simp only [hy, List.mem_singleton, forall_eq, exists_eq_left, hr,
      List.length_singleton, ite_true]
    exact ⟨⟨hyb, hyu⟩, by trivial, by trivial⟩
  · exact ⟨hc, fun h => by simp at h⟩

lemma placeD_vok {s s₁ : State} (h : Inv τ s) (hv : ∀ v ∈ s.views, VOK τ v) {c : Cont}
    (hc : ContX τ c) (hnr : ∀ j, c.kind ≠ Kind.single j false) (hp : PlaceD τ s c s₁) :
    ∀ v ∈ s₁.views, VOK τ v := by
  cases hp with
  | join B hB hl => exact vok_join h hv hB hl hc
  | promote B j hB hl hk hlt hmax =>
    simp only [State.incP_views]; exact vok_promote h hv hB hl hk hc
  | opn => exact vok_open hv hc hnr

theorem vok_step {s s' : State} {x : Item} (h : Inv τ s) (hv : ∀ v ∈ s.views, VOK τ v)
    (hd : StepD τ s x s') : ∀ v ∈ s'.views, VOK τ v := by
  cases hd with
  | hugeJoin B hB hl hx => exact vok_join h hv hB hl (by simp [ContX, hugeC])
  | hugeOpen hx => exact vok_open hv (by simp [ContX, hugeC]) (by simp [hugeC])
  | complete j e he hk hj =>
    obtain ⟨l, hR⟩ := repl_addAt h he x (fun _ => Kind.pair j false)
    apply vok_repl hR hv
    obtain ⟨l', hl'⟩ := views_of_slots he
    have hX := (hv _ hl').1
    have hl : l = l' ∨ True := Or.inr trivial
    unfold ContX at hX; simp only [hk] at hX
    obtain ⟨hcls, ⟨a, ha, hres⟩, hlen⟩ := hX
    intro v hv'; simp at hv'; subst hv'
    refine ⟨?_, fun _ j' => by simp⟩
    unfold ContX
    simp only [Cont.add]
    refine ⟨?_, ⟨a, by simp [ha], hres⟩, by simp at hlen ⊢; omega⟩
    intro y hy; simp at hy
    rcases hy with hy | rfl
    · exact hcls y hy
    · exact ⟨hj.2.2.1, hj.2.2.2⟩
  | singleJoin j B hB hl hq hP hj => exact vok_join h hv hB hl (by simp [ContX])
  | singleOpen j hq hP hj => exact vok_open hv (by simp [ContX]) (by simp)
  | pairJoin j B hB hl hq hP hj =>
    simp only [State.incN_views, State.incP_views]
    apply vok_join h hv hB hl
    unfold ContX pairC; simp only [List.mem_singleton, forall_eq, exists_eq_left,
      List.length_singleton, ite_true]
    exact ⟨⟨hj.2.2.1, hj.2.2.2⟩, by trivial, by trivial⟩
  | inplace j B hB hl hk hmax hq hP hj =>
    simp only [State.incP_views]
    apply vok_repl (repl_inplace h hB hl j _ x) hv
    have hok := views_contOK h (main_view_mem hB)
    simp only at hok
    unfold ContOK at hok; rw [hk] at hok
    obtain ⟨-, -, y, hy, hr, hyb, hyu⟩ := hok
    intro v hv'; simp at hv'; subst hv'
    refine ⟨?_, fun _ j' => by simp⟩
    unfold ContX; simp only [hy]
    refine ⟨?_, ⟨x, by simp, rfl⟩, by simp⟩
    intro z hz; simp at hz
    rcases hz with rfl | rfl
    · exact ⟨hyb, hyu⟩
    · exact ⟨hj.2.2.1, hj.2.2.2⟩
  | pairOpen j hq hP hnt hj =>
    simp only [State.incN_views, State.incP_views]
    apply vok_open hv _ (by simp [pairC])
    unfold ContX pairC; simp only [List.mem_singleton, forall_eq, exists_eq_left,
      List.length_singleton, ite_true]
    exact ⟨⟨hj.2.2.1, hj.2.2.2⟩, by trivial, by trivial⟩
  | smallAdd j e he i hk hlen hj =>
    obtain ⟨l, hR⟩ := repl_addAt h he x id
    apply vok_repl hR hv
    obtain ⟨l', hl'⟩ := views_of_slots he
    have hX := (hv _ hl').1
    unfold ContX at hX; simp only [hk] at hX
    obtain ⟨hj2, hcls, -⟩ := hX
    intro v hv'; simp at hv'; subst hv'
    refine ⟨?_, fun _ j' => by simp [hk]⟩
    unfold ContX; simp only [Cont.add, hk]
    refine ⟨hj2, ?_, by simp⟩
    intro y hy; simp at hy
    rcases hy with hy | rfl
    · exact hcls y hy
    · exact hj.2.2.1
  | smallNew j hnone hj s₁ hp =>
    simp only [State.incS_views]
    refine placeD_vok h hv ?_ (by simp [smallC]) hp
    unfold ContX smallC; simp only [List.mem_singleton, forall_eq]
    exact ⟨hj.2.2.2.2, hj.2.2.1, by simp⟩
  | tinyAdd k e he i hk hopen hx =>
    obtain ⟨l, hR⟩ := repl_addAt h he x id
    apply vok_repl hR hv
    intro v hv'; simp at hv'; subst hv'
    refine ⟨?_, fun _ j' => by simp [hk]⟩
    unfold ContX; simp only [hk]
  | tinyNew k hnone hx s₁ hp =>
    simp only [State.incT_views]
    exact placeD_vok h hv (by simp [ContX, tinyC]) (by simp [tinyC]) hp

end VOKStep

end C94

/-! ## Census functions -/

namespace C94

open Classical

def cSm (j i : ℕ) (v : Cont × Bool) : ℕ := (v.1.kind.isSm j i).toNat
def cTi (k i : ℕ) (v : Cont × Bool) : ℕ := (v.1.kind.isTi k i).toNat
def cL (j : ℕ) (v : Cont × Bool) : ℕ := (v.1.kind.isL j).toNat
def cP (j : ℕ) (v : Cont × Bool) : ℕ := (v.1.kind.isP j).toNat
def cD (j : ℕ) (v : Cont × Bool) : ℕ := (v.1.kind.isD j).toNat
def cN (j : ℕ) (v : Cont × Bool) : ℕ := if v.1.kind.isL j = true then v.1.items.length else 0
noncomputable def cOS (j : ℕ) (v : Cont × Bool) : ℕ :=
  if v.1.kind.isSmJ j = true ∧ v.1.items.length < v.1.kind.typ then 1 else 0
noncomputable def cOT (τ : Table) (k : ℕ) (v : Cont × Bool) : ℕ :=
  if v.1.kind.isTiK k = true ∧ tinyOpen τ k v.1.kind.typ v.1 then 1 else 0

@[simp] lemma cSm_mk (j i : ℕ) (c : Cont) (b : Bool) : cSm j i (c, b) = (c.kind.isSm j i).toNat := rfl
@[simp] lemma cTi_mk (k i : ℕ) (c : Cont) (b : Bool) : cTi k i (c, b) = (c.kind.isTi k i).toNat := rfl
@[simp] lemma cL_mk (j : ℕ) (c : Cont) (b : Bool) : cL j (c, b) = (c.kind.isL j).toNat := rfl
@[simp] lemma cP_mk (j : ℕ) (c : Cont) (b : Bool) : cP j (c, b) = (c.kind.isP j).toNat := rfl
@[simp] lemma cD_mk (j : ℕ) (c : Cont) (b : Bool) : cD j (c, b) = (c.kind.isD j).toNat := rfl
@[simp] lemma cN_mk (j : ℕ) (c : Cont) (b : Bool) :
    cN j (c, b) = if c.kind.isL j = true then c.items.length else 0 := rfl
@[simp] lemma cOS_mk (j : ℕ) (c : Cont) (b : Bool) :
    cOS j (c, b) = if c.kind.isSmJ j = true ∧ c.items.length < c.kind.typ then 1 else 0 := rfl
@[simp] lemma cOT_mk (τ : Table) (k : ℕ) (c : Cont) (b : Bool) :
    cOT τ k (c, b) = if c.kind.isTiK k = true ∧ tinyOpen τ k c.kind.typ c then 1 else 0 := rfl

lemma toNat_beq (a b : ℕ) : (a == b).toNat = if a = b then 1 else 0 := by
  by_cases h : a = b <;> simp [h]

lemma tinyOpen_mkRegular (τ : Table) (k i : ℕ) (c : Cont) :
    tinyOpen τ k i c.mkRegular ↔ tinyOpen τ k i c := by
  unfold tinyOpen; rw [Cont.mkRegular_items]

/-! ## Counter bookkeeping of the primitive operations -/

section Prim
variable (τ : Table) (s : State)
@[simp] lemma modBin_nS (id : ℕ) (f : Bin → Bin) : (s.modBin id f).nS = s.nS := rfl
@[simp] lemma modBin_nT (id : ℕ) (f : Bin → Bin) : (s.modBin id f).nT = s.nT := rfl
@[simp] lemma modBin_nL (id : ℕ) (f : Bin → Bin) : (s.modBin id f).nL = s.nL := rfl
@[simp] lemma modBin_pL (id : ℕ) (f : Bin → Bin) : (s.modBin id f).pL = s.pL := rfl
@[simp] lemma modBin_time (id : ℕ) (f : Bin → Bin) : (s.modBin id f).time = s.time := rfl
@[simp] lemma openBin_nS (c : Cont) : (s.openBin c).nS = s.nS := rfl
@[simp] lemma openBin_nT (c : Cont) : (s.openBin c).nT = s.nT := rfl
@[simp] lemma openBin_nL (c : Cont) : (s.openBin c).nL = s.nL := rfl
@[simp] lemma openBin_pL (c : Cont) : (s.openBin c).pL = s.pL := rfl
@[simp] lemma join_nS (B : Bin) (c : Cont) : (s.join B c).nS = s.nS := rfl
@[simp] lemma join_nT (B : Bin) (c : Cont) : (s.join B c).nT = s.nT := rfl
@[simp] lemma join_nL (B : Bin) (c : Cont) : (s.join B c).nL = s.nL := rfl
@[simp] lemma join_pL (B : Bin) (c : Cont) : (s.join B c).pL = s.pL := rfl
@[simp] lemma promoteJoin_nS (B : Bin) (j : ℕ) (c : Cont) : (s.promoteJoin τ B j c).nS = s.nS := rfl
@[simp] lemma promoteJoin_nT (B : Bin) (j : ℕ) (c : Cont) : (s.promoteJoin τ B j c).nT = s.nT := rfl
@[simp] lemma promoteJoin_nL (B : Bin) (j : ℕ) (c : Cont) : (s.promoteJoin τ B j c).nL = s.nL := rfl
@[simp] lemma promoteJoin_pL (B : Bin) (j : ℕ) (c : Cont) : (s.promoteJoin τ B j c).pL = s.pL := rfl
@[simp] lemma inplace_nS (B : Bin) (j : ℕ) (V : ℝ) (x : Item) : (s.inplace B j V x).nS = s.nS := rfl
@[simp] lemma inplace_nT (B : Bin) (j : ℕ) (V : ℝ) (x : Item) : (s.inplace B j V x).nT = s.nT := rfl
@[simp] lemma inplace_nL (B : Bin) (j : ℕ) (V : ℝ) (x : Item) : (s.inplace B j V x).nL = s.nL := rfl
@[simp] lemma inplace_pL (B : Bin) (j : ℕ) (V : ℝ) (x : Item) : (s.inplace B j V x).pL = s.pL := rfl
@[simp] lemma addAt_nS (B : Bin) (sl : Slot) (x : Item) (k : Kind → Kind) :
    (s.addAt B sl x k).nS = s.nS := rfl
@[simp] lemma addAt_nT (B : Bin) (sl : Slot) (x : Item) (k : Kind → Kind) :
    (s.addAt B sl x k).nT = s.nT := rfl
@[simp] lemma addAt_nL (B : Bin) (sl : Slot) (x : Item) (k : Kind → Kind) :
    (s.addAt B sl x k).nL = s.nL := rfl
@[simp] lemma addAt_pL (B : Bin) (sl : Slot) (x : Item) (k : Kind → Kind) :
    (s.addAt B sl x k).pL = s.pL := rfl
@[simp] lemma incN_nS (j : ℕ) : (s.incN j).nS = s.nS := rfl
@[simp] lemma incN_nT (j : ℕ) : (s.incN j).nT = s.nT := rfl
@[simp] lemma incN_pL (j : ℕ) : (s.incN j).pL = s.pL := rfl
@[simp] lemma incN_nL (j : ℕ) : (s.incN j).nL = Function.update s.nL j (s.nL j + 1) := rfl
@[simp] lemma incP_nS (j : ℕ) : (s.incP j).nS = s.nS := rfl
@[simp] lemma incP_nT (j : ℕ) : (s.incP j).nT = s.nT := rfl
@[simp] lemma incP_nL (j : ℕ) : (s.incP j).nL = s.nL := rfl
@[simp] lemma incP_pL (j : ℕ) : (s.incP j).pL = Function.update s.pL j (s.pL j + 1) := rfl
@[simp] lemma incS_nT (j i : ℕ) : (s.incS j i).nT = s.nT := rfl
@[simp] lemma incS_nL (j i : ℕ) : (s.incS j i).nL = s.nL := rfl
@[simp] lemma incS_pL (j i : ℕ) : (s.incS j i).pL = s.pL := rfl
@[simp] lemma incS_nS (j i : ℕ) :
    (s.incS j i).nS = Function.update s.nS j (Function.update (s.nS j) i (s.nS j i + 1)) := rfl
@[simp] lemma incT_nS (k i : ℕ) : (s.incT k i).nS = s.nS := rfl
@[simp] lemma incT_nL (k i : ℕ) : (s.incT k i).nL = s.nL := rfl
@[simp] lemma incT_pL (k i : ℕ) : (s.incT k i).pL = s.pL := rfl
@[simp] lemma incT_nT (k i : ℕ) :
    (s.incT k i).nT = Function.update s.nT k (Function.update (s.nT k) i (s.nT k i + 1)) := rfl
@[simp] lemma incN_time (j : ℕ) : (s.incN j).time = s.time := rfl
@[simp] lemma incP_time (j : ℕ) : (s.incP j).time = s.time := rfl
end Prim

/-! ## Counters equal actual container counts -/

structure Ctr (s : State) : Prop where
  nS : ∀ j i, s.nS j i = cenN (cSm j i) s
  nT : ∀ k i, s.nT k i = cenN (cTi k i) s
  nL : ∀ j, s.nL j = cenN (cL j) s
  pL : ∀ j, s.pL j = cenN (cP j) s

lemma Ctr.of_repl {s s' : State} {o n : List (Cont × Bool)} (hc : Ctr s) (hR : Repl s s' o n)
    (hS : ∀ j i, s'.nS j i + (o.map (cSm j i)).sum = s.nS j i + (n.map (cSm j i)).sum)
    (hT : ∀ k i, s'.nT k i + (o.map (cTi k i)).sum = s.nT k i + (n.map (cTi k i)).sum)
    (hL : ∀ j, s'.nL j + (o.map (cL j)).sum = s.nL j + (n.map (cL j)).sum)
    (hP : ∀ j, s'.pL j + (o.map (cP j)).sum = s.pL j + (n.map (cP j)).sum) : Ctr s' := by
  refine ⟨fun j i => ?_, fun k i => ?_, fun j => ?_, fun j => ?_⟩
  · have := hR.cenN (cSm j i); have := hc.nS j i; have := hS j i; omega
  · have := hR.cenN (cTi k i); have := hc.nT k i; have := hT k i; omega
  · have := hR.cenN (cL j); have := hc.nL j; have := hL j; omega
  · have := hR.cenN (cP j); have := hc.pL j; have := hP j; omega

lemma ctr_init : Ctr State.init := by
  refine ⟨fun _ _ => ?_, fun _ _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
    simp [State.init, cenN, State.views]

/-- Simplification set for census bookkeeping on explicit view lists. -/
macro "cen_simp" : tactic => `(tactic| simp [Cont.mkRegular_kind, Cont.mkRegular_items,
  hugeC, pairC, smallC, tinyC, toNat_beq, Function.update_apply, Cont.add, tinyOpen_mkRegular])

macro "cen_close" : tactic => `(tactic| (cen_simp <;> (try split_ifs) <;> (try subst_vars) <;> omega))

theorem ctr_placeD {τ : Table} {s s₁ : State} {c : Cont} (h : Inv τ s) (hc : Ctr s)
    (hp : PlaceD τ s c s₁) (hL : ∀ j, c.kind.isL j = false) :
    s₁.nS = s.nS ∧ s₁.nT = s.nT ∧
    (∀ j i, cenN (cSm j i) s₁ = cenN (cSm j i) s + (c.kind.isSm j i).toNat) ∧
    (∀ k i, cenN (cTi k i) s₁ = cenN (cTi k i) s + (c.kind.isTi k i).toNat) ∧
    (∀ j, s₁.nL j = cenN (cL j) s₁) ∧ (∀ j, s₁.pL j = cenN (cP j) s₁) := by
  have hP' : ∀ j, c.kind.isP j = false := by
    intro j; have := hL j; cases hk : c.kind <;> simp_all
  cases hp with
  | join B hB hl =>
    have hR := repl_join h hB hl c
    refine ⟨rfl, rfl, fun j i => ?_, fun k i => ?_, fun j => ?_, fun j => ?_⟩
    · have := hR.cenN (cSm j i); simp [Cont.mkRegular_kind] at this; omega
    · have := hR.cenN (cTi k i); simp [Cont.mkRegular_kind] at this; omega
    · have := hR.cenN (cL j); have := hc.nL j; simp [Cont.mkRegular_kind, hL] at *; omega
    · have := hR.cenN (cP j); have := hc.pL j; simp [Cont.mkRegular_kind, hP'] at *; omega
  | promote B j₀ hB hl hk hlt hmax =>
    have hR := repl_promoteJoin h hB hl j₀ c
    refine ⟨rfl, rfl, fun j i => ?_, fun k i => ?_, fun j => ?_, fun j => ?_⟩ <;>
      simp only [cenN_incP, incP_pL, incP_nL, promoteJoin_nL, promoteJoin_pL]
    · have := hR.cenN (cSm j i); simp [hk] at this; omega
    · have := hR.cenN (cTi k i); simp [hk] at this; omega
    · have := hR.cenN (cL j); have := hc.nL j; simp [hk, hL] at *; omega
    · have h1 := hR.cenN (cP j); have h2 := hc.pL j
      simp [hk, hP', toNat_beq] at h1
      rw [Function.update_apply]
      by_cases hj : j = j₀
      · subst hj; simp at h1 ⊢; omega
      · simp [hj, Ne.symm hj] at h1 ⊢; omega
  | opn =>
    have hR := repl_open s c
    refine ⟨rfl, rfl, fun j i => ?_, fun k i => ?_, fun j => ?_, fun j => ?_⟩
    · have := hR.cenN (cSm j i); simp at this; omega
    · have := hR.cenN (cTi k i); simp at this; omega
    · have := hR.cenN (cL j); have := hc.nL j; simp [hL] at *; omega
    · have := hR.cenN (cP j); have := hc.pL j; simp [hP'] at *; omega

lemma upd2_eq (f : ℕ → ℕ → ℕ) (j i j' i' : ℕ) :
    Function.update f j (Function.update (f j) i (f j i + 1)) j' i' =
      f j' i' + (j == j' && i == i').toNat := by
  by_cases ha : j' = j
  · subst ha; by_cases hb : i' = i
    · subst hb; simp
    · simp [hb, Ne.symm hb]
  · simp [ha, Ne.symm ha]

theorem ctr_step {τ : Table} {s s' : State} {x : Item} (h : Inv τ s) (hc : Ctr s)
    (hd : StepD τ s x s') : Ctr s' := by
  cases hd with
  | hugeJoin B hB hl hx =>
    exact hc.of_repl (repl_join h hB hl _) (fun j i => by cen_close) (fun k i => by cen_close)
      (fun j => by cen_close) (fun j => by cen_close)
  | hugeOpen hx =>
    exact hc.of_repl (repl_open s _) (fun j i => by cen_close) (fun k i => by cen_close)
      (fun j => by cen_close) (fun j => by cen_close)
  | complete j e he hk hj =>
    obtain ⟨l, hR⟩ := repl_addAt h he x (fun _ => Kind.pair j false)
    exact hc.of_repl hR (fun j i => by simp [hk]) (fun k i => by simp [hk])
      (fun j' => by simp [hk]) (fun j' => by simp [hk])
  | singleJoin j B hB hl hq hP hj =>
    exact hc.of_repl ((repl_join h hB hl _).of_views rfl rfl) (fun j i => by cen_close)
      (fun k i => by cen_close) (fun j' => by cen_close) (fun j' => by cen_close)
  | singleOpen j hq hP hj =>
    exact hc.of_repl ((repl_open s _).of_views rfl rfl) (fun j i => by cen_close)
      (fun k i => by cen_close) (fun j' => by cen_close) (fun j' => by cen_close)
  | pairJoin j B hB hl hq hP hj =>
    exact hc.of_repl ((repl_join h hB hl _).of_views rfl rfl) (fun j i => by cen_close)
      (fun k i => by cen_close) (fun j' => by cen_close) (fun j' => by cen_close)
  | inplace j B hB hl hk hmax hq hP hj =>
    exact hc.of_repl ((repl_inplace h hB hl j _ x).of_views rfl rfl)
      (fun j i => by simp [hk]) (fun k i => by simp [hk])
      (fun j' => by simp [hk]) (fun j' => by
        simp [hk, toNat_beq, Function.update_apply]; split_ifs <;> subst_vars <;> omega)
  | pairOpen j hq hP hnt hj =>
    exact hc.of_repl ((repl_open s _).of_views rfl rfl) (fun j i => by cen_close)
      (fun k i => by cen_close) (fun j' => by cen_close) (fun j' => by cen_close)
  | smallAdd j e he i hk hlen hj =>
    obtain ⟨l, hR⟩ := repl_addAt h he x id
    exact hc.of_repl hR (fun j i => by simp [hk]) (fun k i => by simp [hk])
      (fun j' => by simp [hk]) (fun j' => by simp [hk])
  | smallNew j hnone hj s₁ hp =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ctr_placeD h hc hp (by simp [smallC])
    refine ⟨fun j' i' => ?_, fun k' i' => ?_, fun j' => h5 j', fun j' => h6 j'⟩
    · simp only [cenN_incS, incS_nS, h3, h1]; rw [upd2_eq, hc.nS j' i']; rfl
    · simp only [cenN_incS, incS_nT, h4, h2, hc.nT]; simp [smallC]
  | tinyAdd k e he i hk hopen hx =>
    obtain ⟨l, hR⟩ := repl_addAt h he x id
    exact hc.of_repl hR (fun j i => by simp [hk]) (fun k i => by simp [hk])
      (fun j' => by simp [hk]) (fun j' => by simp [hk])
  | tinyNew k hnone hx s₁ hp =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ctr_placeD h hc hp (by simp [tinyC])
    refine ⟨fun j' i' => ?_, fun k' i' => ?_, fun j' => h5 j', fun j' => h6 j'⟩
    · simp only [cenN_incT, incT_nS, h3, h1, hc.nS]; simp [tinyC]
    · simp only [cenN_incT, incT_nT, h4, h2]; rw [upd2_eq, hc.nT k' i']; rfl

/-! ## At most one open container per small class and per tiny band -/

lemma cenN_le_of_mem {φ : Cont × Bool → ℕ} {s : State} {v : Cont × Bool} (hv : v ∈ s.views) :
    φ v ≤ cenN φ s := List.le_sum_of_mem (List.mem_map_of_mem hv)

lemma cenN_eq_zero {φ : Cont × Bool → ℕ} {s : State} (h : ∀ v ∈ s.views, φ v = 0) :
    cenN φ s = 0 := by
  unfold cenN; apply List.sum_eq_zero
  intro a ha; obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha; exact h v hv

/-- Census of an ordinary placement for functions vanishing on large containers. -/
theorem placeD_cen {τ : Table} {s s₁ : State} {c : Cont} (h : Inv τ s) (hp : PlaceD τ s c s₁)
    (φ : Cont × Bool → ℕ) (hreg : ∀ c b b', φ (c.mkRegular, b) = φ (c, b'))
    (hlone : ∀ c b b', φ (c, b) = φ (c, b'))
    (hlarge : ∀ c b j, c.kind.isL j = true → φ (c, b) = 0) :
    cenN φ s₁ = cenN φ s + φ (c, true) := by
  cases hp with
  | join B hB hl =>
    have := (repl_join h hB hl c).cenN φ
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
    rw [hreg _ false true, hlone c false true] at this; omega
  | promote B j₀ hB hl hk hlt hmax =>
    have := (repl_promoteJoin h hB hl j₀ c).cenN φ
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
    rw [hlarge B.main true j₀ (by simp [hk]), hlarge _ false j₀ (by simp), hlone c false true] at this
    simp only [cenN_incP]; omega
  | opn =>
    have := (repl_open s c).cenN φ
    simp at this; omega

lemma ite_le_ite' {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then 1 else 0 : ℕ) ≤ if q then 1 else 0 := by
  split_ifs with h1 h2 <;> simp_all

structure Opn (τ : Table) (s : State) : Prop where
  oS : ∀ j, cenN (cOS j) s ≤ 1
  oT : ∀ k, cenN (cOT τ k) s ≤ 1

lemma Opn.of_repl {τ : Table} {s s' : State} {o n : List (Cont × Bool)} (hc : Opn τ s)
    (hR : Repl s s' o n) (hS : ∀ j, (n.map (cOS j)).sum ≤ (o.map (cOS j)).sum)
    (hT : ∀ k, (n.map (cOT τ k)).sum ≤ (o.map (cOT τ k)).sum) : Opn τ s' := by
  refine ⟨fun j => ?_, fun k => ?_⟩
  · have := hR.cenN (cOS j); have := hc.oS j; have := hS j; omega
  · have := hR.cenN (cOT τ k); have := hc.oT k; have := hT k; omega

lemma opn_init (τ : Table) : Opn τ State.init :=
  ⟨fun _ => by simp [State.init, cenN, State.views], fun _ => by simp [State.init, cenN, State.views]⟩

lemma cOS_reg (j : ℕ) (c : Cont) (b b' : Bool) : cOS j (c.mkRegular, b) = cOS j (c, b') := by
  simp [Cont.mkRegular_kind, Cont.mkRegular_items]
lemma cOT_reg (τ : Table) (k : ℕ) (c : Cont) (b b' : Bool) :
    cOT τ k (c.mkRegular, b) = cOT τ k (c, b') := by
  simp [Cont.mkRegular_kind, tinyOpen_mkRegular]
lemma cOS_large (j : ℕ) (c : Cont) (b : Bool) (j' : ℕ) (h : c.kind.isL j' = true) :
    cOS j (c, b) = 0 := by
  cases hk : c.kind <;> simp_all
lemma cOT_large (τ : Table) (k : ℕ) (c : Cont) (b : Bool) (j' : ℕ) (h : c.kind.isL j' = true) :
    cOT τ k (c, b) = 0 := by
  cases hk : c.kind <;> simp_all

macro "opn_close" : tactic => `(tactic| (simp [Cont.mkRegular_kind, Cont.mkRegular_items,
  tinyOpen_mkRegular, hugeC, pairC]))

theorem opn_step {τ : Table} {s s' : State} {x : Item} (h : Inv τ s) (hc : Opn τ s)
    (hd : StepD τ s x s') : Opn τ s' := by
  cases hd with
  | hugeJoin B hB hl hx =>
    exact hc.of_repl (repl_join h hB hl _) (fun j => by opn_close) (fun k => by opn_close)
  | hugeOpen hx => exact hc.of_repl (repl_open s _) (fun j => by opn_close) (fun k => by opn_close)
  | complete j e he hk hj =>
    obtain ⟨l, hR⟩ := repl_addAt h he x (fun _ => Kind.pair j false)
    exact hc.of_repl hR (fun j => by simp [hk]) (fun k => by simp [hk])
  | singleJoin j B hB hl hq hP hj =>
    exact hc.of_repl ((repl_join h hB hl _).of_views rfl rfl) (fun j => by opn_close)
      (fun k => by opn_close)
  | singleOpen j hq hP hj =>
    exact hc.of_repl ((repl_open s _).of_views rfl rfl) (fun j => by opn_close)
      (fun k => by opn_close)
  | pairJoin j B hB hl hq hP hj =>
    exact hc.of_repl ((repl_join h hB hl _).of_views rfl rfl) (fun j => by opn_close)
      (fun k => by opn_close)
  | inplace j B hB hl hk hmax hq hP hj =>
    exact hc.of_repl ((repl_inplace h hB hl j _ x).of_views rfl rfl)
      (fun j => by simp [hk]) (fun k => by simp [hk])
  | pairOpen j hq hP hnt hj =>
    exact hc.of_repl ((repl_open s _).of_views rfl rfl) (fun j => by opn_close)
      (fun k => by opn_close)
  | smallAdd j e he i hk hlen hj =>
    obtain ⟨l, hR⟩ := repl_addAt h he x id
    refine hc.of_repl hR (fun j' => ?_) (fun k => by simp [hk])
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cOS_mk, Cont.add,
      id, hk, Kind.isSmJ_small, Kind.typ_small]
    apply ite_le_ite'
    rintro ⟨h1, h2⟩; exact ⟨h1, by simp at h2; omega⟩
  | smallNew j hnone hj s₁ hp =>
    have h0 : cenN (cOS j) s = 0 := by
      apply cenN_eq_zero
      rintro ⟨c, b⟩ hv
      obtain ⟨e, he, hev⟩ := slots_of_views hv
      have := hnone e he
      simp only at hev; subst hev
      cases hk : e.2.2.kind <;> simp_all
    refine ⟨fun j' => ?_, fun k => ?_⟩
    · simp only [cenN_incS]
      rw [placeD_cen h hp _ (cOS_reg j') (fun c b b' => rfl) (cOS_large j')]
      by_cases hj' : j' = j
      · subst hj'; rw [h0]; simp only [cOS_mk]; split_ifs <;> omega
      · have := hc.oS j'; simp [smallC, Ne.symm hj']; omega
    · simp only [cenN_incS]
      rw [placeD_cen h hp _ (cOT_reg τ k) (fun c b b' => rfl) (cOT_large τ k)]
      have := hc.oT k; simp [smallC]; omega
  | tinyAdd k e he i hk hopen hx =>
    obtain ⟨l, hR⟩ := repl_addAt h he x id
    refine hc.of_repl hR (fun j => by simp [hk]) (fun k' => ?_)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cOT_mk, Cont.add,
      id, hk, Kind.isTiK_tiny, Kind.typ_tiny]
    apply ite_le_ite'
    rintro ⟨h1, -⟩; exact ⟨h1, by simp at h1; subst h1; exact hopen⟩
  | tinyNew k hnone hx s₁ hp =>
    have h0 : cenN (cOT τ k) s = 0 := by
      apply cenN_eq_zero
      rintro ⟨c, b⟩ hv
      obtain ⟨e, he, hev⟩ := slots_of_views hv
      have := hnone e he
      simp only at hev; subst hev
      cases hk : e.2.2.kind <;> simp_all
    refine ⟨fun j => ?_, fun k' => ?_⟩
    · simp only [cenN_incT]
      rw [placeD_cen h hp _ (cOS_reg j) (fun c b b' => rfl) (cOS_large j)]
      have := hc.oS j; simp [tinyC]; omega
    · simp only [cenN_incT]
      rw [placeD_cen h hp _ (cOT_reg τ k') (fun c b b' => rfl) (cOT_large τ k')]
      by_cases hk' : k' = k
      · subst hk'; rw [h0]; simp only [cOT_mk]; split_ifs <;> omega
      · have := hc.oT k'; simp [tinyC, Ne.symm hk']; omega

/-! ## Large-class counters `(n, P, q, N)` follow `LCStep` -/

/-- Counters of large class `j`: containers, pairs (quota counters), declared pairs and items
(actual census). -/
def lcOf (s : State) (j : ℕ) : LC := ⟨s.nL j, s.pL j, cenN (cD j) s, cenN (cN j) s⟩

lemma lc_eq {a b c d a' b' c' d' : ℕ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    (⟨a, b, c, d⟩ : LC) = ⟨a', b', c', d'⟩ := by subst_vars; rfl

lemma lcstep_cast {d : ℝ} {a b c : LC} (h : LCStep d a c) (e : b = c) : LCStep d a b := e ▸ h

lemma lc_idle {d : ℝ} {s s' : State} {o n : List (Cont × Bool)} (hR : Repl s s' o n) {j : ℕ}
    (h1 : s'.nL j = s.nL j) (h2 : s'.pL j = s.pL j)
    (hD : (n.map (cD j)).sum = (o.map (cD j)).sum) (hN : (n.map (cN j)).sum = (o.map (cN j)).sum) :
    LCStep d (lcOf s j) (lcOf s' j) := by
  apply lcstep_cast (LCStep.idle _)
  have := hR.cenN (cD j); have := hR.cenN (cN j)
  exact lc_eq h1 h2 (by omega) (by omega)

lemma noDecl_cen {s : State} {j : ℕ} (hq : NoDecl s j) : cenN (cD j) s = 0 := by
  apply cenN_eq_zero
  rintro ⟨c, b⟩ hv
  obtain ⟨e, he, hev⟩ := slots_of_views hv
  have := hq e he
  simp only at hev; subst hev
  cases hk : e.2.2.kind <;> simp_all

macro "lc_close" : tactic => `(tactic| (simp [Cont.mkRegular_kind, Cont.mkRegular_items,
  Cont.add]))

theorem lc_placeD {τ : Table} {s s₁ : State} {c : Cont} (h : Inv τ s) (hp : PlaceD τ s c s₁)
    (hc : ∀ j, c.kind.isL j = false) : ∀ j, LCStep (τ.d j) (lcOf s j) (lcOf s₁ j) := by
  have hD : ∀ j, c.kind.isD j = false := by
    intro j; have := hc j; cases hk : c.kind <;> simp_all
  intro j'
  cases hp with
  | join B hB hl =>
    exact lc_idle (repl_join h hB hl c) rfl rfl (by simp [Cont.mkRegular_kind, hD])
      (by simp [Cont.mkRegular_kind, Cont.mkRegular_items, hc])
  | promote B j₀ hB hl hk hlt hmax =>
    have hR := repl_promoteJoin h hB hl j₀ c
    by_cases hj : j' = j₀
    · subst hj
      apply lcstep_cast (LCStep.promote _ hlt)
      have e1 := hR.cenN (cD j'); have e2 := hR.cenN (cN j')
      simp [hk, hD, hc] at e1 e2
      simp only [lcOf, cenN_incP]
      exact lc_eq rfl (by simp) (by omega) (by omega)
    · apply lc_idle (hR.of_views (t := s) (t' := (s.promoteJoin τ B j₀ c).incP j₀) rfl rfl) rfl
        (by simp [hj])
        (by simp [hk, hD, Ne.symm hj]) (by simp [hk, hc, Ne.symm hj])
  | opn =>
    exact lc_idle (repl_open s c) rfl rfl (by simp [hD]) (by simp [hc])

theorem lc_step {τ : Table} {s s' : State} {x : Item} (h : Inv τ s)
    (hlc : ∀ j, LCInv (τ.d j) (lcOf s j)) (hd : StepD τ s x s') :
    ∀ j, LCStep (τ.d j) (lcOf s j) (lcOf s' j) := by
  intro j'
  cases hd with
  | hugeJoin B hB hl hx =>
    exact lc_idle (repl_join h hB hl _) rfl rfl (by lc_close) (by lc_close)
  | hugeOpen hx => exact lc_idle (repl_open s _) rfl rfl (by lc_close) (by lc_close)
  | complete j e he hk hj =>
    obtain ⟨l, hR⟩ := repl_addAt h he x (fun _ => Kind.pair j false)
    by_cases hj' : j' = j
    · subst hj'
      obtain ⟨l', hl'⟩ := views_of_slots he
      have hq : 0 < (lcOf s j').q := by
        have := cenN_le_of_mem (φ := cD j') hl'
        simp [hk] at this; exact this
      apply lcstep_cast (LCStep.complete _ hq)
      have e1 := hR.cenN (cD j'); have e2 := hR.cenN (cN j')
      simp [hk, Cont.add] at e1 e2
      simp only [lcOf]
      exact lc_eq rfl rfl (by omega) (by omega)
    · exact lc_idle hR rfl rfl (by simp [hk, toNat_beq, Ne.symm hj']) (by simp [hk, Cont.add, Ne.symm hj'])
  | singleJoin j B hB hl hq hP hj =>
    have hR := (repl_join h hB hl ⟨Kind.single j false, x.size, [x], s.time⟩).of_views
      (t := s) (t' := (s.join B _).incN j) rfl rfl
    by_cases hj' : j' = j
    · subst hj'
      apply lcstep_cast (LCStep.single _ (noDecl_cen hq) hP)
      have e1 := hR.cenN (cD j'); have e2 := hR.cenN (cN j')
      simp [Cont.mkRegular_kind, Cont.mkRegular_items] at e1 e2
      simp only [lcOf, cenN_incN]
      exact lc_eq (by simp) rfl (by omega) (by omega)
    · exact lc_idle hR (by simp [hj']) rfl (by lc_close)
        (by simp [Cont.mkRegular_kind, Cont.mkRegular_items, Ne.symm hj'])
  | singleOpen j hq hP hj =>
    have hR := (repl_open s ⟨Kind.single j true, x.size, [x], s.time⟩).of_views
      (t := s) (t' := (s.openBin _).incN j) rfl rfl
    by_cases hj' : j' = j
    · subst hj'
      apply lcstep_cast (LCStep.single _ (noDecl_cen hq) hP)
      have e1 := hR.cenN (cD j'); have e2 := hR.cenN (cN j')
      simp at e1 e2
      simp only [lcOf, cenN_incN]
      exact lc_eq (by simp) rfl (by omega) (by omega)
    · exact lc_idle hR (by simp [hj']) rfl (by simp)
        (by simp [Ne.symm hj'])
  | pairJoin j B hB hl hq hP hj =>
    have hR := (repl_join h hB hl (pairC τ s j x)).of_views
      (t := s) (t' := ((s.join B _).incN j).incP j) rfl rfl
    by_cases hj' : j' = j
    · subst hj'
      have hlt : (lcOf s j').P < ⌊τ.d j' * (lcOf s j').n⌋₊ := lt_of_le_of_ne (hlc j').lower hP
      apply lcstep_cast (LCStep.newPair _ (noDecl_cen hq) hlt)
      have e1 := hR.cenN (cD j'); have e2 := hR.cenN (cN j')
      simp [Cont.mkRegular_kind, Cont.mkRegular_items] at e1 e2
      simp only [lcOf, cenN_incN, cenN_incP]
      exact lc_eq (by simp) (by simp) (by omega) (by omega)
    · exact lc_idle hR (by simp [hj'])
        (by simp [hj'])
        (by simp [Cont.mkRegular_kind, Ne.symm hj'])
        (by simp [Cont.mkRegular_kind, Cont.mkRegular_items, Ne.symm hj'])
  | inplace j B hB hl hk hmax hq hP hj =>
    have hR := (repl_inplace h hB hl j (x.size + τ.ub j) x).of_views
      (t := s) (t' := (s.inplace B j _ x).incP j) rfl rfl
    by_cases hj' : j' = j
    · subst hj'
      have hlt : (lcOf s j').P < ⌊τ.d j' * (lcOf s j').n⌋₊ := lt_of_le_of_ne (hlc j').lower hP
      apply lcstep_cast (LCStep.inplace _ (noDecl_cen hq) hlt)
      have e1 := hR.cenN (cD j'); have e2 := hR.cenN (cN j')
      simp [hk] at e1 e2
      simp only [lcOf, cenN_incP]
      exact lc_eq rfl (by simp) (by omega) (by omega)
    · exact lc_idle hR rfl (by simp [hj']) (by simp [hk])
        (by simp [hk, Ne.symm hj'])
  | pairOpen j hq hP hnt hj =>
    have hR := (repl_open s (pairC τ s j x)).of_views
      (t := s) (t' := ((s.openBin _).incN j).incP j) rfl rfl
    by_cases hj' : j' = j
    · subst hj'
      have hlt : (lcOf s j').P < ⌊τ.d j' * (lcOf s j').n⌋₊ := lt_of_le_of_ne (hlc j').lower hP
      apply lcstep_cast (LCStep.newPair _ (noDecl_cen hq) hlt)
      have e1 := hR.cenN (cD j'); have e2 := hR.cenN (cN j')
      simp at e1 e2
      simp only [lcOf, cenN_incN, cenN_incP]
      exact lc_eq (by simp) (by simp) (by omega) (by omega)
    · exact lc_idle hR (by simp [hj'])
        (by simp [hj'])
        (by simp [Ne.symm hj']) (by simp [Ne.symm hj'])
  | smallAdd j e he i hk hlen hj =>
    obtain ⟨l, hR⟩ := repl_addAt h he x id
    exact lc_idle hR rfl rfl (by simp [hk]) (by simp [hk])
  | smallNew j hnone hj s₁ hp => exact lc_placeD h hp (by simp) j'
  | tinyAdd k e he i hk hopen hx =>
    obtain ⟨l, hR⟩ := repl_addAt h he x id
    exact lc_idle hR rfl rfl (by simp [hk]) (by simp [hk])
  | tinyNew k hnone hx s₁ hp => exact lc_placeD h hp (by simp) j'

end C94

/-! ## The combined accounting invariant on every run -/

namespace C94

open Classical

/-- All trace-level invariants used by the accounting. -/
structure AInv (τ : Table) (s : State) : Prop where
  vok : ∀ v ∈ s.views, VOK τ v
  ctr : Ctr s
  opn : Opn τ s
  lc : ∀ j, LCInv (τ.d j) (lcOf s j)

lemma ainv_init (τ : Table) (hτ : τ.WF) : AInv τ State.init :=
  ⟨by simp [State.init, State.views], ctr_init, opn_init τ, fun j => by
    have := LCInv.zero (hτ.d_pos j).le
    simpa [lcOf, State.init, cenN, State.views] using this⟩

theorem ainv_step {τ : Table} (hτ : τ.WF) {s : State} (h : Inv τ s) (ha : AInv τ s) (x : Item) :
    AInv τ (step τ s x) := by
  have hd := stepD_dispatch hτ s x
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using vok_step h ha.vok hd
  · have := ctr_step h ha.ctr hd; exact ⟨this.nS, this.nT, this.nL, this.pL⟩
  · have := opn_step h ha.opn hd; exact ⟨this.oS, this.oT⟩
  · intro j
    exact (ha.lc j).step (hτ.d_pos j) (hτ.d_le j) (lc_step h ha.lc hd j)

/-- **The accounting invariants hold after every prefix of every input.** -/
theorem v4_ainv (τ : Table) (hτ : τ.WF) (I : List Item) : AInv τ ((v4 τ hτ).run I) := by
  induction I using List.reverseRecOn with
  | nil => exact ainv_init τ hτ
  | append_singleton I x ih =>
    rw [OnlineAlg.run_append_single]
    exact ainv_step hτ ((v4 τ hτ).inv_run I) ih x

end C94
