module

public import C94.QuotaMachine

/-!
# C94 — container census of a machine state

A *view* of a container is the pair `(container, lone?)`, where `lone?` records whether its
bin holds no other container.  `State.views s` lists the views of all containers of `s`
(main and partner slots of every bin, in bin order).  Every counting statement of the
accounting is a sum over `State.views` of a function of the view (`cenN`, `cen`).

Each primitive operation of the v4 machine changes the view list in one of two ways:
* `openBin c` appends `(c, true)`;
* `modBin B f` replaces the segment `B.views` by `(f B).views`.

`views_replace` turns this into an exact bookkeeping identity for every census function.
-/

@[expose] public section

namespace C94

open Classical

/-! ## Kind predicates (Boolean, kernel-friendly) -/

namespace Kind

/-- Matching a temporary singleton makes it regular. -/
def reg : Kind → Kind
  | single j _ => single j false
  | k => k

/-- Large class `j` (singleton or pair). -/
def isL (j : ℕ) : Kind → Bool
  | single j' _ => j' == j
  | pair j' _ => j' == j
  | _ => false

/-- Pair of class `j`. -/
def isP (j : ℕ) : Kind → Bool
  | pair j' _ => j' == j
  | _ => false

/-- Declared pair of class `j`. -/
def isD (j : ℕ) : Kind → Bool
  | pair j' b => j' == j && b
  | _ => false

/-- Singleton of class `j`. -/
def isS (j : ℕ) : Kind → Bool
  | single j' _ => j' == j
  | _ => false

/-- Temporary singleton of class `j`. -/
def isT (j : ℕ) : Kind → Bool
  | single j' b => j' == j && b
  | _ => false

/-- Small container of class `j`, type `i`. -/
def isSm (j i : ℕ) : Kind → Bool
  | small j' i' => j' == j && i' == i
  | _ => false

/-- Small container of class `j` (any type). -/
def isSmJ (j : ℕ) : Kind → Bool
  | small j' _ => j' == j
  | _ => false

/-- Tiny container of band `k`, type `i`. -/
def isTi (k i : ℕ) : Kind → Bool
  | tiny k' i' => k' == k && i' == i
  | _ => false

/-- Tiny container of band `k` (any type). -/
def isTiK (k : ℕ) : Kind → Bool
  | tiny k' _ => k' == k
  | _ => false

/-- Huge container. -/
def isH : Kind → Bool
  | huge => true
  | _ => false

/-- Type index of a small or tiny container. -/
def typ : Kind → ℕ
  | small _ i => i
  | tiny _ i => i
  | _ => 0

@[simp] lemma isL_huge (j : ℕ) : isL j huge = false := rfl
@[simp] lemma isL_single (j j' : ℕ) (b : Bool) : isL j (single j' b) = (j' == j) := rfl
@[simp] lemma isL_pair (j j' : ℕ) (b : Bool) : isL j (pair j' b) = (j' == j) := rfl
@[simp] lemma isL_small (j j' i : ℕ) : isL j (small j' i) = false := rfl
@[simp] lemma isL_tiny (j k i : ℕ) : isL j (tiny k i) = false := rfl
@[simp] lemma isP_huge (j : ℕ) : isP j huge = false := rfl
@[simp] lemma isP_single (j j' : ℕ) (b : Bool) : isP j (single j' b) = false := rfl
@[simp] lemma isP_pair (j j' : ℕ) (b : Bool) : isP j (pair j' b) = (j' == j) := rfl
@[simp] lemma isP_small (j j' i : ℕ) : isP j (small j' i) = false := rfl
@[simp] lemma isP_tiny (j k i : ℕ) : isP j (tiny k i) = false := rfl
@[simp] lemma isD_huge (j : ℕ) : isD j huge = false := rfl
@[simp] lemma isD_single (j j' : ℕ) (b : Bool) : isD j (single j' b) = false := rfl
@[simp] lemma isD_pair (j j' : ℕ) (b : Bool) : isD j (pair j' b) = (j' == j && b) := rfl
@[simp] lemma isD_small (j j' i : ℕ) : isD j (small j' i) = false := rfl
@[simp] lemma isD_tiny (j k i : ℕ) : isD j (tiny k i) = false := rfl
@[simp] lemma isS_huge (j : ℕ) : isS j huge = false := rfl
@[simp] lemma isS_single (j j' : ℕ) (b : Bool) : isS j (single j' b) = (j' == j) := rfl
@[simp] lemma isS_pair (j j' : ℕ) (b : Bool) : isS j (pair j' b) = false := rfl
@[simp] lemma isS_small (j j' i : ℕ) : isS j (small j' i) = false := rfl
@[simp] lemma isS_tiny (j k i : ℕ) : isS j (tiny k i) = false := rfl
@[simp] lemma isT_huge (j : ℕ) : isT j huge = false := rfl
@[simp] lemma isT_single (j j' : ℕ) (b : Bool) : isT j (single j' b) = (j' == j && b) := rfl
@[simp] lemma isT_pair (j j' : ℕ) (b : Bool) : isT j (pair j' b) = false := rfl
@[simp] lemma isT_small (j j' i : ℕ) : isT j (small j' i) = false := rfl
@[simp] lemma isT_tiny (j k i : ℕ) : isT j (tiny k i) = false := rfl
@[simp] lemma isSm_huge (j i : ℕ) : isSm j i huge = false := rfl
@[simp] lemma isSm_single (j i j' : ℕ) (b : Bool) : isSm j i (single j' b) = false := rfl
@[simp] lemma isSm_pair (j i j' : ℕ) (b : Bool) : isSm j i (pair j' b) = false := rfl
@[simp] lemma isSm_small (j i j' i' : ℕ) : isSm j i (small j' i') = (j' == j && i' == i) := rfl
@[simp] lemma isSm_tiny (j i k i' : ℕ) : isSm j i (tiny k i') = false := rfl
@[simp] lemma isSmJ_huge (j : ℕ) : isSmJ j huge = false := rfl
@[simp] lemma isSmJ_single (j j' : ℕ) (b : Bool) : isSmJ j (single j' b) = false := rfl
@[simp] lemma isSmJ_pair (j j' : ℕ) (b : Bool) : isSmJ j (pair j' b) = false := rfl
@[simp] lemma isSmJ_small (j j' i : ℕ) : isSmJ j (small j' i) = (j' == j) := rfl
@[simp] lemma isSmJ_tiny (j k i : ℕ) : isSmJ j (tiny k i) = false := rfl
@[simp] lemma isTi_huge (k i : ℕ) : isTi k i huge = false := rfl
@[simp] lemma isTi_single (k i j' : ℕ) (b : Bool) : isTi k i (single j' b) = false := rfl
@[simp] lemma isTi_pair (k i j' : ℕ) (b : Bool) : isTi k i (pair j' b) = false := rfl
@[simp] lemma isTi_small (k i j' i' : ℕ) : isTi k i (small j' i') = false := rfl
@[simp] lemma isTi_tiny (k i k' i' : ℕ) : isTi k i (tiny k' i') = (k' == k && i' == i) := rfl
@[simp] lemma isTiK_huge (k : ℕ) : isTiK k huge = false := rfl
@[simp] lemma isTiK_single (k j' : ℕ) (b : Bool) : isTiK k (single j' b) = false := rfl
@[simp] lemma isTiK_pair (k j' : ℕ) (b : Bool) : isTiK k (pair j' b) = false := rfl
@[simp] lemma isTiK_small (k j' i : ℕ) : isTiK k (small j' i) = false := rfl
@[simp] lemma isTiK_tiny (k k' i : ℕ) : isTiK k (tiny k' i) = (k' == k) := rfl
@[simp] lemma isH_huge : isH huge = true := rfl
@[simp] lemma isH_single (j' : ℕ) (b : Bool) : isH (single j' b) = false := rfl
@[simp] lemma isH_pair (j' : ℕ) (b : Bool) : isH (pair j' b) = false := rfl
@[simp] lemma isH_small (j' i : ℕ) : isH (small j' i) = false := rfl
@[simp] lemma isH_tiny (k i : ℕ) : isH (tiny k i) = false := rfl
@[simp] lemma typ_small (j i : ℕ) : typ (small j i) = i := rfl
@[simp] lemma typ_tiny (k i : ℕ) : typ (tiny k i) = i := rfl
@[simp] lemma typ_huge : typ huge = 0 := rfl
@[simp] lemma typ_single (j : ℕ) (b : Bool) : typ (single j b) = 0 := rfl
@[simp] lemma typ_pair (j : ℕ) (b : Bool) : typ (pair j b) = 0 := rfl

@[simp] lemma reg_huge : reg huge = huge := rfl
@[simp] lemma reg_single (j : ℕ) (b : Bool) : reg (single j b) = single j false := rfl
@[simp] lemma reg_pair (j : ℕ) (b : Bool) : reg (pair j b) = pair j b := rfl
@[simp] lemma reg_small (j i : ℕ) : reg (small j i) = small j i := rfl
@[simp] lemma reg_tiny (k i : ℕ) : reg (tiny k i) = tiny k i := rfl

@[simp] lemma isL_reg (j : ℕ) (k : Kind) : isL j (reg k) = isL j k := by cases k <;> rfl
@[simp] lemma isP_reg (j : ℕ) (k : Kind) : isP j (reg k) = isP j k := by cases k <;> rfl
@[simp] lemma isD_reg (j : ℕ) (k : Kind) : isD j (reg k) = isD j k := by cases k <;> rfl
@[simp] lemma isS_reg (j : ℕ) (k : Kind) : isS j (reg k) = isS j k := by cases k <;> rfl
@[simp] lemma isT_reg (j : ℕ) (k : Kind) : isT j (reg k) = false := by
  cases k <;> simp [reg, isT]
@[simp] lemma isSm_reg (j i : ℕ) (k : Kind) : isSm j i (reg k) = isSm j i k := by cases k <;> rfl
@[simp] lemma isSmJ_reg (j : ℕ) (k : Kind) : isSmJ j (reg k) = isSmJ j k := by cases k <;> rfl
@[simp] lemma isTi_reg (k i : ℕ) (kd : Kind) : isTi k i (reg kd) = isTi k i kd := by
  cases kd <;> rfl
@[simp] lemma isTiK_reg (k : ℕ) (kd : Kind) : isTiK k (reg kd) = isTiK k kd := by cases kd <;> rfl
@[simp] lemma isH_reg (k : Kind) : isH (reg k) = isH k := by cases k <;> rfl
@[simp] lemma typ_reg (k : Kind) : typ (reg k) = typ k := by cases k <;> rfl

end Kind

lemma Cont.mkRegular_kind (c : Cont) : c.mkRegular.kind = c.kind.reg := by
  unfold Cont.mkRegular Kind.reg; split <;> simp_all

lemma Cont.mkRegular_stamp (c : Cont) : c.mkRegular.stamp = c.stamp := by
  unfold Cont.mkRegular; split <;> rfl

/-! ## Views -/

/-- Views of the containers of one bin. -/
def Bin.views (B : Bin) : List (Cont × Bool) :=
  (B.main, B.partner.isNone) :: B.partner.toList.map (fun p => (p, false))

/-- Views of all containers of a state. -/
def State.views (s : State) : List (Cont × Bool) := s.bins.flatMap Bin.views

/-- `ℕ`-valued census. -/
def cenN (φ : Cont × Bool → ℕ) (s : State) : ℕ := (s.views.map φ).sum

/-- `ℝ`-valued census. -/
noncomputable def cen (φ : Cont × Bool → ℝ) (s : State) : ℝ := (s.views.map φ).sum

lemma cenN_cast (φ : Cont × Bool → ℕ) (s : State) :
    (cenN φ s : ℝ) = cen (fun v => (φ v : ℝ)) s := by
  unfold cenN cen; rw [Nat.cast_list_sum, List.map_map]; rfl

@[simp] lemma State.incN_views (s : State) (j : ℕ) : (s.incN j).views = s.views := rfl
@[simp] lemma State.incP_views (s : State) (j : ℕ) : (s.incP j).views = s.views := rfl
@[simp] lemma State.incS_views (s : State) (j i : ℕ) : (s.incS j i).views = s.views := rfl
@[simp] lemma State.incT_views (s : State) (k i : ℕ) : (s.incT k i).views = s.views := rfl

@[simp] lemma cenN_incN (φ : Cont × Bool → ℕ) (s : State) (j : ℕ) : cenN φ (s.incN j) = cenN φ s := rfl
@[simp] lemma cenN_incP (φ : Cont × Bool → ℕ) (s : State) (j : ℕ) : cenN φ (s.incP j) = cenN φ s := rfl
@[simp] lemma cenN_incS (φ : Cont × Bool → ℕ) (s : State) (j i : ℕ) :
    cenN φ (s.incS j i) = cenN φ s := rfl
@[simp] lemma cenN_incT (φ : Cont × Bool → ℕ) (s : State) (k i : ℕ) :
    cenN φ (s.incT k i) = cenN φ s := rfl
@[simp] lemma cen_incN (φ : Cont × Bool → ℝ) (s : State) (j : ℕ) : cen φ (s.incN j) = cen φ s := rfl
@[simp] lemma cen_incP (φ : Cont × Bool → ℝ) (s : State) (j : ℕ) : cen φ (s.incP j) = cen φ s := rfl
@[simp] lemma cen_incS (φ : Cont × Bool → ℝ) (s : State) (j i : ℕ) :
    cen φ (s.incS j i) = cen φ s := rfl
@[simp] lemma cen_incT (φ : Cont × Bool → ℝ) (s : State) (k i : ℕ) :
    cen φ (s.incT k i) = cen φ s := rfl
@[simp] lemma cenN_step (τ : Table) (φ : Cont × Bool → ℕ) (s : State) (x : Item) :
    cenN φ (step τ s x) = cenN φ (dispatch τ s x) := rfl
@[simp] lemma cen_step (τ : Table) (φ : Cont × Bool → ℝ) (s : State) (x : Item) :
    cen φ (step τ s x) = cen φ (dispatch τ s x) := rfl

lemma lone_views {B : Bin} (h : B.partner = none) : B.views = [(B.main, true)] := by
  simp [Bin.views, h]

lemma views_openBin (s : State) (c : Cont) : (s.openBin c).views = s.views ++ [(c, true)] := by
  simp [State.openBin, State.views, Bin.views, List.flatMap_append]

/-- The view list of `modBin` replaces the segment of the modified bin. -/
lemma views_modBin {τ : Table} {s : State} (h : Inv τ s) {B : Bin} (hB : B ∈ s.bins)
    (f : Bin → Bin) :
    ∃ pre post, s.views = pre ++ B.views ++ post ∧
      (s.modBin B.id f).views = pre ++ (f B).views ++ post := by
  obtain ⟨preB, postB, hsplit, hmod, -⟩ := split_of_mem h.nodup hB f
  refine ⟨preB.flatMap Bin.views, postB.flatMap Bin.views, ?_, ?_⟩
  · unfold State.views; rw [hsplit]; simp [List.flatMap_append]
  · unfold State.views; rw [hmod]; simp [List.flatMap_append]

/-- Two states whose views differ by replacing the segment `o` by `n`. -/
def Repl (s s' : State) (o n : List (Cont × Bool)) : Prop :=
  ∃ pre post, s.views = pre ++ o ++ post ∧ s'.views = pre ++ n ++ post

lemma Repl.cenN {s s' : State} {o n : List (Cont × Bool)} (h : Repl s s' o n)
    (φ : Cont × Bool → ℕ) : cenN φ s' + (o.map φ).sum = cenN φ s + (n.map φ).sum := by
  obtain ⟨pre, post, h1, h2⟩ := h
  unfold C94.cenN; rw [h1, h2]; simp only [List.map_append, List.sum_append]; omega

lemma Repl.cen {s s' : State} {o n : List (Cont × Bool)} (h : Repl s s' o n)
    (φ : Cont × Bool → ℝ) : cen φ s' = cen φ s - (o.map φ).sum + (n.map φ).sum := by
  obtain ⟨pre, post, h1, h2⟩ := h
  unfold C94.cen; rw [h1, h2]; simp only [List.map_append, List.sum_append]; ring

/-- Membership in the new view list. -/
lemma Repl.mem' {s s' : State} {o n : List (Cont × Bool)} (h : Repl s s' o n) {v : Cont × Bool}
    (hv : v ∈ s'.views) : v ∈ n ∨ v ∈ s.views := by
  obtain ⟨pre, post, h1, h2⟩ := h
  rw [h2] at hv; rw [h1]
  simp only [List.mem_append] at hv ⊢
  tauto

lemma Repl.of_views {s s' t t' : State} {o n : List (Cont × Bool)} (h : Repl s s' o n)
    (h1 : t.views = s.views) (h2 : t'.views = s'.views) : Repl t t' o n := by
  obtain ⟨pre, post, e1, e2⟩ := h; exact ⟨pre, post, h1 ▸ e1, h2 ▸ e2⟩

lemma repl_open (s : State) (c : Cont) : Repl s (s.openBin c) [] [(c, true)] :=
  ⟨s.views, [], by simp, by simp [views_openBin]⟩

lemma repl_mod {τ : Table} {s : State} (h : Inv τ s) {B : Bin} (hB : B ∈ s.bins)
    (f : Bin → Bin) : Repl s (s.modBin B.id f) B.views (f B).views := by
  obtain ⟨pre, post, h1, h2⟩ := views_modBin h hB f
  exact ⟨pre, post, h1, h2⟩

lemma repl_join {τ : Table} {s : State} (h : Inv τ s) {B : Bin} (hB : B ∈ s.bins)
    (hl : B.partner = none) (c : Cont) :
    Repl s (s.join B c) [(B.main, true)] [(B.main.mkRegular, false), (c, false)] := by
  have := repl_mod h hB (fun B' => { B' with main := B'.main.mkRegular, partner := some c })
  rw [lone_views hl] at this
  simpa [Bin.views, State.join] using this

lemma repl_promoteJoin {τ : Table} {s : State} (h : Inv τ s) {B : Bin} (hB : B ∈ s.bins)
    (hl : B.partner = none) (j : ℕ) (c : Cont) :
    Repl s (s.promoteJoin τ B j c) [(B.main, true)]
      [({ B.main with kind := Kind.pair j true, res := B.main.res + τ.ub j, stamp := s.time },
        false), (c, false)] := by
  have := repl_mod h hB (fun B' => { B' with
    main := { B'.main with kind := Kind.pair j true, res := B'.main.res + τ.ub j, stamp := s.time },
    partner := some c })
  rw [lone_views hl] at this
  simpa [Bin.views, State.promoteJoin] using this

lemma repl_inplace {τ : Table} {s : State} (h : Inv τ s) {B : Bin} (hB : B ∈ s.bins)
    (hl : B.partner = none) (j : ℕ) (V : ℝ) (x : Item) :
    Repl s (s.inplace B j V x) [(B.main, true)]
      [(⟨Kind.pair j false, V, B.main.items ++ [x], s.time⟩, true)] := by
  have := repl_mod h hB (fun B' => { B' with
    main := ⟨Kind.pair j false, V, B'.main.items ++ [x], s.time⟩ })
  rw [lone_views hl] at this
  simpa [Bin.views, hl, State.inplace] using this

/-- Updating one slot of a bin replaces one view. -/
lemma upd_views (B : Bin) (sl : Slot) (c : Cont) (hc : (B, sl, c) ∈ B.slotList)
    (g : Cont → Cont) :
    ∃ pre post l, B.views = pre ++ [(c, l)] ++ post ∧ (B.upd sl g).views = pre ++ [(g c, l)] ++ post := by
  unfold Bin.slotList at hc
  rcases List.mem_cons.1 hc with h | h
  · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl, rfl⟩ := h
    refine ⟨[], B.partner.toList.map (fun p => (p, false)), B.partner.isNone, ?_, ?_⟩ <;>
      simp [Bin.views, Bin.upd]
  · cases hp : B.partner with
    | none => rw [hp] at h; simp at h
    | some p =>
      rw [hp] at h; simp at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨[(B.main, false)], [], false, ?_, ?_⟩ <;> simp [Bin.views, Bin.upd, hp]

lemma repl_addAt {τ : Table} {s : State} (h : Inv τ s) {e : Bin × Slot × Cont}
    (he : e ∈ s.slots) (x : Item) (k : Kind → Kind) :
    ∃ l, Repl s (s.addAt e.1 e.2.1 x k) [(e.2.2, l)]
      [({ e.2.2.add x with kind := k e.2.2.kind }, l)] := by
  obtain ⟨B, hB, he'⟩ := List.mem_flatMap.1 he
  have he0 : (B, e.2.1, e.2.2) ∈ B.slotList ∧ e.1 = B := by
    unfold Bin.slotList at he' ⊢
    rcases List.mem_cons.1 he' with h' | h'
    · rw [h']; simp
    · cases hp : B.partner with
      | none => rw [hp] at h'; simp at h'
      | some p => rw [hp] at h'; simp at h'; rw [h']; simp
  have hB1 := he0.2
  have he'' : (e.1, e.2.1, e.2.2) ∈ e.1.slotList := by rw [hB1]; exact he0.1
  obtain ⟨pre, post, l, h1, h2⟩ := upd_views e.1 e.2.1 e.2.2 he''
    (fun c => { c.add x with kind := k c.kind })
  obtain ⟨P, Q, e1, e2⟩ := views_modBin h (hB1 ▸ hB : e.1 ∈ s.bins)
    (fun B' => B'.upd e.2.1 (fun c => { c.add x with kind := k c.kind }))
  refine ⟨l, P ++ pre, post ++ Q, ?_, ?_⟩
  · rw [e1, h1]; simp
  · unfold State.addAt; rw [e2, h2]; simp

/-! ## Facts about views from the physical invariant -/

lemma mem_views {s : State} {v : Cont × Bool} :
    v ∈ s.views ↔ ∃ B ∈ s.bins, v ∈ B.views := by
  unfold State.views; exact List.mem_flatMap

lemma views_contOK {τ : Table} {s : State} (h : Inv τ s) {v : Cont × Bool} (hv : v ∈ s.views) :
    ContOK τ v.1 := by
  obtain ⟨B, hB, hv⟩ := mem_views.1 hv
  obtain ⟨hm, -, hp⟩ := h.ok B hB
  unfold Bin.views at hv
  rcases List.mem_cons.1 hv with rfl | hv
  · exact hm
  · cases hpB : B.partner with
    | none => rw [hpB] at hv; simp at hv
    | some p => rw [hpB] at hv; simp at hv; rw [hv]; exact (hp p hpB).1

/-- A temporary singleton is the main container of a lone bin. -/
lemma views_temp {τ : Table} {s : State} (h : Inv τ s) {v : Cont × Bool} (hv : v ∈ s.views)
    (ht : v.1.isTemp) : ∃ B ∈ s.bins, B.partner = none ∧ B.main = v.1 ∧ v.2 = true := by
  obtain ⟨B, hB, hv⟩ := mem_views.1 hv
  obtain ⟨-, -, hp⟩ := h.ok B hB
  unfold Bin.views at hv
  rcases List.mem_cons.1 hv with rfl | hv
  · cases hpB : B.partner with
    | none => exact ⟨B, hB, hpB, rfl, by simp⟩
    | some p => exact absurd ht (hp p hpB).2.2.2.2
  · cases hpB : B.partner with
    | none => rw [hpB] at hv; simp at hv
    | some p =>
      rw [hpB] at hv; simp at hv; rw [hv] at ht; exact absurd ht (hp p hpB).2.2.2.1

lemma isTemp_iff (c : Cont) : c.isTemp ↔ ∃ j, c.kind.isT j = true := by
  unfold Cont.isTemp
  constructor
  · rintro ⟨j, hj⟩; exact ⟨j, by rw [hj]; simp [Kind.isT]⟩
  · rintro ⟨j, hj⟩
    cases hk : c.kind <;> rw [hk] at hj <;> simp [Kind.isT] at hj
    exact ⟨_, by rw [hj.2]⟩

/-- A lone bin's main container, as a view. -/
lemma main_view_mem {s : State} {B : Bin} (hB : B ∈ s.bins) :
    (B.main, B.partner.isNone) ∈ s.views :=
  mem_views.2 ⟨B, hB, by simp [Bin.views]⟩

end C94
