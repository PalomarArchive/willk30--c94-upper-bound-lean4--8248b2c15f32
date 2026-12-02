module

public import C94.Defs

/-!
# C94 — the v4 online algorithm as an explicit state machine (PROOF.md § "Algorithm")

The algorithm is parametrized by a certificate table `τ : Table`:

* boundaries `1 = b 0 > b 1 = 1/2 > ⋯ > b M = H`; class `j` is `(b j, b (j-1)]`;
  classes `2 ≤ j ≤ L` are *large* (lower endpoint `≥ 1/3`), classes `L < j ≤ M` are *small*;
  items above `1/2` are *huge*; items in `(0, H]` are *tiny*;
* small types `stypes j` (cardinalities) with shares `salpha j`; a small container of type `i`
  reserves `i · b_{j-1}` and accepts exactly `i` items;
* large-class pair share `d j = α_2`;
* tiny bands `(c k, c (k-1)]`, `c 0 = H > c 1 > ⋯ > c nb = 0`, each with its own pool; tiny
  types `ttypes` with reserves `T i` and shares `talpha`; closure after exactly
  `k_i = ⌊T_i/h⌋` items when `l k_i > T_i - h` (count mode), otherwise as soon as the load
  exceeds `T_i - h` (volume mode).

Bins hold a `main` container and at most one `partner`.  A container with reservation `> 1/2`
is positive, otherwise negative.  Every decision below uses only the current state and the
arriving item.  "First" = earliest bin (bins are kept in creation order); "largest" = largest
reservation with ties to the earliest bin (`List.argmax`).
-/

@[expose] public section

namespace C94

open Classical

/-- The certificate table parameters of the v4 algorithm. -/
structure Table where
  M : ℕ
  b : ℕ → ℝ
  L : ℕ
  stypes : ℕ → Finset ℕ
  salpha : ℕ → ℕ → ℝ
  d : ℕ → ℝ
  nb : ℕ
  c : ℕ → ℝ
  ttypes : Finset ℕ
  T : ℕ → ℝ
  talpha : ℕ → ℝ

/-- Structural well-formedness of a table (the finite rational checks that the algorithm's
physical feasibility needs). -/
structure Table.WF (τ : Table) : Prop where
  b0 : τ.b 0 = 1
  b1 : τ.b 1 = 1 / 2
  banti : ∀ j < τ.M, τ.b (j + 1) < τ.b j
  M_ge : 1 ≤ τ.M
  bM_pos : 0 < τ.b τ.M
  L_le : τ.L ≤ τ.M
  large_lo : ∀ j, 2 ≤ j → j ≤ τ.L → 1 / 3 ≤ τ.b j
  stypes_ne : ∀ j, τ.L < j → j ≤ τ.M → (τ.stypes j).Nonempty
  stypes_ok : ∀ j, τ.L < j → j ≤ τ.M → ∀ i ∈ τ.stypes j, 1 ≤ i ∧ (i : ℝ) * τ.b (j - 1) ≤ 1
  salpha_nonneg : ∀ j i, 0 ≤ τ.salpha j i
  salpha_sum : ∀ j, τ.L < j → j ≤ τ.M → ∑ i ∈ τ.stypes j, τ.salpha j i = 1
  d_pos : ∀ j, 0 < τ.d j
  d_le : ∀ j, τ.d j ≤ 1
  nb_ge : 1 ≤ τ.nb
  c0 : τ.c 0 = τ.b τ.M
  canti : ∀ k < τ.nb, τ.c (k + 1) < τ.c k
  cnb : τ.c τ.nb = 0
  ttypes_ne : τ.ttypes.Nonempty
  T_ok : ∀ i ∈ τ.ttypes, τ.b τ.M ≤ τ.T i ∧ τ.T i ≤ 1
  talpha_nonneg : ∀ i, 0 ≤ τ.talpha i
  talpha_sum : ∑ i ∈ τ.ttypes, τ.talpha i = 1

namespace Table
variable (τ : Table)

/-- Upper endpoint of class `j`. -/
def ub (j : ℕ) : ℝ := τ.b (j - 1)
/-- Band `k` is `(bandLo k, bandHi k]`. -/
def bandLo (k : ℕ) : ℝ := τ.c k
def bandHi (k : ℕ) : ℝ := τ.c (k - 1)

/-- Class index of a size `s ∈ (H, 1/2]`: the least `j` with `b j < s`. -/
noncomputable def cls (s : ℝ) : ℕ := if h : ∃ j, τ.b j < s then Nat.find h else 0
/-- Band index of a tiny size: the least `k` with `c k < s`. -/
noncomputable def band (s : ℝ) : ℕ := if h : ∃ k, τ.c k < s then Nat.find h else 0
/-- `k_i = ⌊T_i / h⌋` for band `k`. -/
noncomputable def tinyK (k i : ℕ) : ℕ := ⌊τ.T i / τ.bandHi k⌋₊
/-- Count-based closure is used iff `l k_i > T_i - h`. -/
def countMode (k i : ℕ) : Prop := τ.T i - τ.bandHi k < τ.bandLo k * τ.tinyK k i

end Table

/-! ## Containers, bins, states -/

inductive Kind
  | huge
  | single (j : ℕ) (temp : Bool)
  | pair (j : ℕ) (declared : Bool)
  | small (j i : ℕ)
  | tiny (k i : ℕ)
  deriving DecidableEq

structure Cont where
  kind : Kind
  res : ℝ
  items : List Item
  stamp : ℕ

/-- A temporary (unmatched) large singleton. -/
def Cont.isTemp (c : Cont) : Prop := ∃ j, c.kind = Kind.single j true

/-- Matching a temporary singleton makes it regular; other containers are unchanged. -/
def Cont.mkRegular (c : Cont) : Cont :=
  match c.kind with
  | Kind.single j _ => { c with kind := Kind.single j false }
  | _ => c

/-- Add an item to a container (reservation unchanged). -/
def Cont.add (c : Cont) (x : Item) : Cont := { c with items := c.items ++ [x] }

structure Bin where
  id : ℕ
  main : Cont
  partner : Option Cont

def Bin.conts (B : Bin) : List Cont := B.main :: B.partner.toList
def Bin.items (B : Bin) : List Item := B.main.items ++ B.partner.elim [] Cont.items
/-- A lone bin contains exactly one container. -/
def Bin.lone (B : Bin) : Prop := B.partner = none

inductive Slot
  | main
  | partner
  deriving DecidableEq

def Bin.upd (B : Bin) : Slot → (Cont → Cont) → Bin
  | Slot.main, f => { B with main := f B.main }
  | Slot.partner, f => { B with partner := B.partner.map f }

def Bin.slotList (B : Bin) : List (Bin × Slot × Cont) :=
  (B, Slot.main, B.main) :: B.partner.elim [] (fun p => [(B, Slot.partner, p)])

/-- Algorithm state: bins in creation order, a clock, and the pool counters used by the quota
rules (`nS j i`, `nT k i`: containers of each type created in a small class / tiny band;
`nL j`, `pL j`: containers and pairs of large class `j`). -/
structure State where
  bins : List Bin
  time : ℕ
  nS : ℕ → ℕ → ℕ
  nT : ℕ → ℕ → ℕ
  nL : ℕ → ℕ
  pL : ℕ → ℕ

namespace State

def init : State := ⟨[], 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0⟩

def slots (s : State) : List (Bin × Slot × Cont) := s.bins.flatMap Bin.slotList

/-- Replace the bin with identifier `id` by `f` of it. -/
def modBin (s : State) (id : ℕ) (f : Bin → Bin) : State :=
  { s with bins := s.bins.map (fun B => if B.id = id then f B else B) }

/-- Open a new bin holding the container `c`. -/
def openBin (s : State) (c : Cont) : State :=
  { s with bins := s.bins ++ [⟨s.time, c, none⟩] }

/-- A new container `c` joins the lone bin `B` (matching a temporary singleton makes it
regular). -/
def join (s : State) (B : Bin) (c : Cont) : State :=
  s.modBin B.id (fun B' => { B' with main := B'.main.mkRegular, partner := some c })

/-- A negative arrival promotes the temporary singleton of class `j` in `B` to a declared pair
reserving `singleton size + b_{j-1}` and combines with it. -/
def promoteJoin (τ : Table) (s : State) (B : Bin) (j : ℕ) (c : Cont) : State :=
  s.modBin B.id (fun B' => { B' with
    main := { B'.main with kind := Kind.pair j true, res := B'.main.res + τ.ub j, stamp := s.time },
    partner := some c })

/-- A large arrival `x` of class `j` joins the temporary singleton in `B`, forming a regular
pair in place with the calculated reservation `V`. -/
def inplace (s : State) (B : Bin) (j : ℕ) (V : ℝ) (x : Item) : State :=
  s.modBin B.id (fun B' => { B' with
    main := ⟨Kind.pair j false, V, B'.main.items ++ [x], s.time⟩ })

/-- Add the item to the container in slot `sl` of `B`, also applying a kind update. -/
def addAt (s : State) (B : Bin) (sl : Slot) (x : Item) (k : Kind → Kind) : State :=
  s.modBin B.id (fun B' => B'.upd sl (fun c => { c.add x with kind := k c.kind }))

def incS (s : State) (j i : ℕ) : State :=
  { s with nS := Function.update s.nS j (Function.update (s.nS j) i (s.nS j i + 1)) }
def incT (s : State) (k i : ℕ) : State :=
  { s with nT := Function.update s.nT k (Function.update (s.nT k) i (s.nT k i + 1)) }
def incN (s : State) (j : ℕ) : State := { s with nL := Function.update s.nL j (s.nL j + 1) }
def incP (s : State) (j : ℕ) : State := { s with pL := Function.update s.pL j (s.pL j + 1) }

end State

/-! ## Searches -/

/-- Lone bins fitting a reservation `r` with main container of the given sign. -/
noncomputable def fitLone (s : State) (pos : Bool) (r : ℝ) : List Bin :=
  s.bins.filter (fun B => decide (B.partner = none ∧ (1 / 2 < B.main.res ↔ pos = true) ∧
    B.main.res + r ≤ 1))

/-- Quota selection: the least type of positive share with `n_i ≤ α_i n`. -/
noncomputable def chooseType (S : Finset ℕ) (α : ℕ → ℝ) (n : ℕ → ℕ) : ℕ :=
  if h : (S.filter (fun i => 0 < α i ∧ (n i : ℝ) ≤ α i * ∑ k ∈ S, (n k : ℝ))).Nonempty then
    (S.filter (fun i => 0 < α i ∧ (n i : ℝ) ≤ α i * ∑ k ∈ S, (n k : ℝ))).min' h
  else if h' : S.Nonempty then S.min' h' else 1

/-! ## The transition rules -/

section Rules
variable (τ : Table)

/-- Rule 2: a new negative container from a small or tiny pool. -/
noncomputable def placeNeg (s : State) (c : Cont) : State :=
  match (fitLone s true c.res).head? with
  | some B => s.join B c
  | none =>
    match (s.bins.filter (fun B => decide (B.partner = none ∧ ∃ j, B.main.kind = Kind.single j true ∧
        s.pL j < ⌊τ.d j * s.nL j⌋₊ ∧ 2 * τ.ub j + c.res ≤ 1))).argmax (fun B => B.main.res) with
    | some B =>
      let j := match B.main.kind with | Kind.single j _ => j | _ => 0
      (s.promoteJoin τ B j c).incP j
    | none => s.openBin c

/-- Rule 3: a new positive container from a small or tiny pool. -/
noncomputable def placePos (s : State) (c : Cont) : State :=
  match ((fitLone s false c.res).filter (fun B => decide (¬ B.main.isTemp))).head? with
  | some B => s.join B c
  | none =>
    match ((fitLone s false c.res).filter (fun B => decide B.main.isTemp)).argmax
        (fun B => B.main.res) with
    | some B => s.join B c
    | none => s.openBin c

/-- Place a new ordinary (small or tiny) container according to its sign. -/
noncomputable def placeOrd (s : State) (c : Cont) : State :=
  if 1 / 2 < c.res then placePos s c else placeNeg τ s c

/-- Rule 1: a huge item joins the largest fitting lone negative or opens a bin. -/
noncomputable def stepHuge (s : State) (x : Item) : State :=
  match (fitLone s false x.size).argmax (fun B => B.main.res) with
  | some B => s.join B ⟨Kind.huge, x.size, [x], s.time⟩
  | none => s.openBin ⟨Kind.huge, x.size, [x], s.time⟩

/-- Rule 4: a large arrival of class `j`. -/
noncomputable def stepLarge (s : State) (j : ℕ) (x : Item) : State :=
  match (s.slots.filter (fun e => decide (e.2.2.kind = Kind.pair j true))).argmax
      (fun e => e.2.2.stamp) with
  | some e => s.addAt e.1 e.2.1 x (fun _ => Kind.pair j false)
  | none =>
    if s.pL j = ⌊τ.d j * s.nL j⌋₊ then
      match (fitLone s true x.size).argmax (fun B => B.main.res) with
      | some B => (s.join B ⟨Kind.single j false, x.size, [x], s.time⟩).incN j
      | none => (s.openBin ⟨Kind.single j true, x.size, [x], s.time⟩).incN j
    else
      match (fitLone s false (x.size + τ.ub j)).head? with
      | some B => ((s.join B ⟨Kind.pair j true, x.size + τ.ub j, [x], s.time⟩).incN j).incP j
      | none =>
        match (s.bins.filter (fun B => decide (B.partner = none ∧
            B.main.kind = Kind.single j true))).argmax (fun B => B.main.res) with
        | some B => (s.inplace B j (x.size + τ.ub j) x).incP j
        | none => ((s.openBin ⟨Kind.pair j true, x.size + τ.ub j, [x], s.time⟩).incN j).incP j

/-- An arrival of small class `j`: fill the open container of the class, or create one of the
quota type and place it. -/
noncomputable def stepSmall (s : State) (j : ℕ) (x : Item) : State :=
  match s.slots.find? (fun e => decide (∃ i, e.2.2.kind = Kind.small j i ∧
      e.2.2.items.length < i)) with
  | some e => s.addAt e.1 e.2.1 x id
  | none =>
    let i := chooseType (τ.stypes j) (τ.salpha j) (s.nS j)
    (placeOrd τ s ⟨Kind.small j i, i * τ.ub j, [x], s.time⟩).incS j i

/-- A tiny container is open (accepts further items). -/
def tinyOpen (k i : ℕ) (c : Cont) : Prop :=
  (τ.countMode k i ∧ c.items.length < τ.tinyK k i) ∨
  (¬ τ.countMode k i ∧ load c.items ≤ τ.T i - τ.bandHi k)

/-- A tiny arrival in band `k`. -/
noncomputable def stepTiny (s : State) (k : ℕ) (x : Item) : State :=
  match s.slots.find? (fun e => decide (∃ i, e.2.2.kind = Kind.tiny k i ∧ tinyOpen τ k i e.2.2)) with
  | some e => s.addAt e.1 e.2.1 x id
  | none =>
    let i := chooseType τ.ttypes τ.talpha (s.nT k)
    (placeOrd τ s ⟨Kind.tiny k i, τ.T i, [x], s.time⟩).incT k i

/-- Dispatch on the item category. -/
noncomputable def dispatch (s : State) (x : Item) : State :=
  if 1 / 2 < x.size then stepHuge s x
  else if τ.b τ.M < x.size then
    (if τ.cls x.size ≤ τ.L then stepLarge τ s (τ.cls x.size) x else stepSmall τ s (τ.cls x.size) x)
  else stepTiny τ s (τ.band x.size) x

/-- **The v4 online step.** -/
noncomputable def step (s : State) (x : Item) : State :=
  { dispatch τ s x with time := s.time + 1 }

end Rules

/-- The packing (multiset of item lists) of a state. -/
def State.pack (s : State) : List (List Item) := s.bins.map Bin.items

end C94
