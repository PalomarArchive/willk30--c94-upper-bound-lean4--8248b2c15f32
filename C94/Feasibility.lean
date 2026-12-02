module

public import C94.Algorithm
public import C94.Charging

/-!
# C94 — physical feasibility of the v4 algorithm (PROOF.md § "Algorithm", last paragraph)

We prove, as an inductive invariant over every transition of `step τ`:

* every container satisfies its kind-specific load rule (`ContOK`), which implies
  `load ≤ reservation`: huge items and singletons reserve their exact size; a declared pair
  holds one item `x` and reserves at least `x + b_{j-1}`; a completed pair holds one known item
  plus one of size at most the class upper endpoint (or, in place, the arriving item plus the
  previous singleton); a small container of type `i` holds at most `i` items of size at most
  `b_{j-1}`; a count-mode tiny container holds at most `k_i = ⌊T_i/h⌋` items of size at most
  `h`; a volume-mode tiny container accepts only while its load is at most `T_i - h`;
* every bin holds one container, or one positive and one negative container whose
  reservations sum to at most one (`BinOK`);
* temporary singletons are always the only container of their bin;
* bin identifiers are distinct.

Consequently every bin has load at most one (`v4_feasible`), and each step adds the arriving
item to exactly one bin or opens one new bin (`NoReloc`), so `v4 τ hτ` is an `OnlineAlg`.
-/

@[expose] public section

namespace C94

open Classical

/-! ## Consequences of table well-formedness -/

namespace Table.WF
variable {τ : Table} (hτ : τ.WF)
include hτ

lemma b_anti_aux (i : ℕ) : ∀ n, i + n ≤ τ.M → τ.b (i + n) ≤ τ.b i := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have h1 := ih (by omega)
    have h2 := hτ.banti (i + n) (by omega)
    rw [← add_assoc]; linarith

lemma b_anti {i j : ℕ} (hij : i ≤ j) (hj : j ≤ τ.M) : τ.b j ≤ τ.b i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact hτ.b_anti_aux i n hj

lemma b_strict {i j : ℕ} (hij : i < j) (hj : j ≤ τ.M) : τ.b j < τ.b i := by
  have h1 := hτ.banti i (by omega)
  have h2 := hτ.b_anti (Nat.succ_le_of_lt hij) hj
  linarith

lemma b_pos {j : ℕ} (hj : j ≤ τ.M) : 0 < τ.b j :=
  lt_of_lt_of_le hτ.bM_pos (hτ.b_anti hj le_rfl)

lemma ub_le_half {j : ℕ} (hj2 : 2 ≤ j) (hj : j ≤ τ.M) : τ.ub j ≤ 1 / 2 := by
  unfold Table.ub; rw [← hτ.b1]; exact hτ.b_anti (by omega) (by omega)

lemma ub_pos {j : ℕ} (hj : j ≤ τ.M) : 0 < τ.ub j := hτ.b_pos (by omega)

lemma ub_gt_b {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ τ.M) : τ.b j < τ.ub j := by
  unfold Table.ub; exact hτ.b_strict (by omega) hj

lemma large_ub_gt {j : ℕ} (hj2 : 2 ≤ j) (hjL : j ≤ τ.L) : 1 / 3 < τ.ub j :=
  lt_of_le_of_lt (hτ.large_lo j hj2 hjL) (hτ.ub_gt_b (by omega) (le_trans hjL hτ.L_le))

/-- The class of a size `s ∈ (H, 1/2]`. -/
lemma cls_spec {s : ℝ} (hs : τ.b τ.M < s) (hs2 : s ≤ 1 / 2) :
    2 ≤ τ.cls s ∧ τ.cls s ≤ τ.M ∧ τ.b (τ.cls s) < s ∧ s ≤ τ.ub (τ.cls s) := by
  have hex : ∃ j, τ.b j < s := ⟨τ.M, hs⟩
  unfold Table.cls Table.ub
  rw [dite_eq_left hex]
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ τ.M := Nat.find_min' hex hs
  have h0 : Nat.find hex ≠ 0 := by
    intro h; rw [h, hτ.b0] at hspec; linarith
  have h1 : Nat.find hex ≠ 1 := by
    intro h; rw [h, hτ.b1] at hspec; linarith
  refine ⟨by omega, hle, hspec, ?_⟩
  have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
  exact not_lt.1 this

lemma c_anti_aux (i : ℕ) : ∀ n, i + n ≤ τ.nb → τ.c (i + n) ≤ τ.c i := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have h1 := ih (by omega)
    have h2 := hτ.canti (i + n) (by omega)
    rw [← add_assoc]; linarith

lemma c_anti {i j : ℕ} (hij : i ≤ j) (hj : j ≤ τ.nb) : τ.c j ≤ τ.c i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact hτ.c_anti_aux i n hj

lemma c_nonneg {k : ℕ} (hk : k ≤ τ.nb) : 0 ≤ τ.c k := by
  rw [← hτ.cnb]; exact hτ.c_anti hk le_rfl

/-- The band of a tiny size `s ∈ (0, H]`. -/
lemma band_spec {s : ℝ} (hs0 : 0 < s) (hs : s ≤ τ.b τ.M) :
    1 ≤ τ.band s ∧ τ.band s ≤ τ.nb ∧ τ.bandLo (τ.band s) < s ∧ s ≤ τ.bandHi (τ.band s) := by
  have hex : ∃ k, τ.c k < s := ⟨τ.nb, by rw [hτ.cnb]; exact hs0⟩
  unfold Table.band Table.bandLo Table.bandHi
  rw [dite_eq_left hex]
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ τ.nb := Nat.find_min' hex (by rw [hτ.cnb]; exact hs0)
  have h0 : Nat.find hex ≠ 0 := by
    intro h; rw [h, hτ.c0] at hspec; linarith
  refine ⟨by omega, hle, hspec, ?_⟩
  exact not_lt.1 (Nat.find_min hex (m := Nat.find hex - 1) (by omega))

lemma bandHi_pos {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ τ.nb) : 0 < τ.bandHi k := by
  unfold Table.bandHi
  have := hτ.canti (k - 1) (by omega)
  have h2 : k - 1 + 1 = k := by omega
  rw [h2] at this
  linarith [hτ.c_nonneg hk]

lemma bandHi_le_H {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ τ.nb) : τ.bandHi k ≤ τ.b τ.M := by
  unfold Table.bandHi; rw [← hτ.c0]; exact hτ.c_anti (by omega) (by omega)

end Table.WF

/-! ## Container and bin invariants -/

/-- Kind-specific physical invariant of a container. -/
def ContOK (τ : Table) (c : Cont) : Prop :=
  match c.kind with
  | Kind.huge => ∃ x, c.items = [x] ∧ c.res = x.size ∧ 1 / 2 < x.size
  | Kind.single j _ => 2 ≤ j ∧ j ≤ τ.L ∧
      ∃ x, c.items = [x] ∧ c.res = x.size ∧ τ.b j < x.size ∧ x.size ≤ τ.ub j
  | Kind.pair j decl => 2 ≤ j ∧ j ≤ τ.L ∧ 2 / 3 < c.res ∧ c.res ≤ 1 ∧
      (decl = true → ∃ x, c.items = [x] ∧ x.size + τ.ub j ≤ c.res) ∧
      (decl = false → load c.items ≤ c.res)
  | Kind.small j i => τ.L < j ∧ j ≤ τ.M ∧ i ∈ τ.stypes j ∧ c.res = i * τ.ub j ∧
      c.items.length ≤ i ∧ ∀ y ∈ c.items, y.size ≤ τ.ub j
  | Kind.tiny k i => 1 ≤ k ∧ k ≤ τ.nb ∧ i ∈ τ.ttypes ∧ c.res = τ.T i ∧
      (∀ y ∈ c.items, τ.bandLo k < y.size ∧ y.size ≤ τ.bandHi k) ∧
      (τ.countMode k i → c.items.length ≤ τ.tinyK k i) ∧
      (¬ τ.countMode k i → load c.items ≤ τ.T i)

/-- Every container's load is at most its reservation. -/
theorem ContOK.load_le {τ : Table} (hτ : τ.WF) {c : Cont} (h : ContOK τ c) :
    load c.items ≤ c.res := by
  unfold ContOK at h
  split at h
  · obtain ⟨x, hx, hr, -⟩ := h; rw [hx, hr]; simp
  · obtain ⟨-, -, x, hx, hr, -⟩ := h; rw [hx, hr]; simp
  · rename_i j decl _
    obtain ⟨-, hjL, -, -, hdecl, hreg⟩ := h
    cases decl with
    | true =>
      obtain ⟨x, hx, hle⟩ := hdecl rfl
      rw [hx]; simp
      have := hτ.ub_pos (j := j) (by have := hτ.L_le; omega)
      linarith
    | false => exact hreg rfl
  · rename_i j i _
    obtain ⟨-, hjM, -, hr, hlen, hy⟩ := h
    have h1 := load_le_card_mul hy
    have hub := (hτ.ub_pos hjM).le
    have : (c.items.length : ℝ) * τ.ub j ≤ i * τ.ub j :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hub
    rw [hr]; linarith
  · rename_i k i _
    obtain ⟨hk1, hk, hi, hr, hy, hcnt, hvol⟩ := h
    rw [hr]
    by_cases hm : τ.countMode k i
    · have hT := (hτ.T_ok i hi).1
      have hh := hτ.bandHi_pos hk1 hk
      have hHpos := hτ.bM_pos
      exact tiny_count_feasible hh (by linarith) (fun y hy' => (hy y hy').2) (hcnt hm)
    · exact hvol hm

/-- Invariant of a bin: physical container invariants, total reservation at most one with
opposite signs when paired, and temporary singletons only alone. -/
def BinOK (τ : Table) (B : Bin) : Prop :=
  ContOK τ B.main ∧ B.main.res ≤ 1 ∧
  ∀ p, B.partner = some p → ContOK τ p ∧ B.main.res + p.res ≤ 1 ∧
    (1 / 2 < B.main.res ↔ ¬ 1 / 2 < p.res) ∧ ¬ p.isTemp ∧ ¬ B.main.isTemp

lemma ContOK.res_nonneg {τ : Table} (hτ : τ.WF) {c : Cont} (h : ContOK τ c) : 0 ≤ c.res :=
  le_trans (load_nonneg _) (h.load_le hτ)

/-- **Physical feasibility of one bin.** -/
theorem BinOK.load_le {τ : Table} (hτ : τ.WF) {B : Bin} (h : BinOK τ B) : load B.items ≤ 1 := by
  obtain ⟨hm, hm1, hp⟩ := h
  unfold Bin.items
  cases hB : B.partner with
  | none => simp; exact le_trans (hm.load_le hτ) hm1
  | some p =>
    obtain ⟨hpok, hfit, -⟩ := hp p hB
    simp
    linarith [hm.load_le hτ, hpok.load_le hτ]

/-- The global invariant. -/
structure Inv (τ : Table) (s : State) : Prop where
  ok : ∀ B ∈ s.bins, BinOK τ B
  nodup : (s.bins.map Bin.id).Nodup
  lt : ∀ B ∈ s.bins, B.id < s.time

/-- The invariant after an operation, before the clock tick. -/
def InvLe (τ : Table) (s : State) (n : ℕ) : Prop :=
  (∀ B ∈ s.bins, BinOK τ B) ∧ (s.bins.map Bin.id).Nodup ∧ ∀ B ∈ s.bins, B.id ≤ n

/-- An operation from `s` producing `s'` is good for item `x`. -/
def Good (τ : Table) (s s' : State) (x : Item) : Prop :=
  InvLe τ s' s.time ∧ NoReloc s.pack s'.pack x

lemma Good.of_bins {τ : Table} {s s' s'' : State} {x : Item} (h : Good τ s s' x)
    (hb : s''.bins = s'.bins) : Good τ s s'' x := by
  unfold Good InvLe State.pack at *; rw [hb]; exact h

@[simp] lemma State.incN_bins (s : State) (j : ℕ) : (s.incN j).bins = s.bins := rfl
@[simp] lemma State.incP_bins (s : State) (j : ℕ) : (s.incP j).bins = s.bins := rfl
@[simp] lemma State.incS_bins (s : State) (j i : ℕ) : (s.incS j i).bins = s.bins := rfl
@[simp] lemma State.incT_bins (s : State) (k i : ℕ) : (s.incT k i).bins = s.bins := rfl

/-! ## Generic operations -/

lemma split_of_mem {s : State} (hnd : (s.bins.map Bin.id).Nodup) {B : Bin} (hB : B ∈ s.bins)
    (f : Bin → Bin) :
    ∃ pre post, s.bins = pre ++ B :: post ∧ (s.modBin B.id f).bins = pre ++ f B :: post ∧
      (∀ B' ∈ pre ++ post, B'.id ≠ B.id) := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hB
  have hne : ∀ B' ∈ pre ++ post, B'.id ≠ B.id := by
    intro B' hB' heq
    rw [hsplit, List.map_append, List.map_cons] at hnd
    rcases List.mem_append.1 hB' with h | h
    · have := (List.nodup_append.1 hnd).2.2 B'.id (List.mem_map_of_mem h) B.id (by simp)
      exact this heq
    · have := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
      exact this (heq ▸ List.mem_map_of_mem h)
  refine ⟨pre, post, hsplit, ?_, hne⟩
  unfold State.modBin
  simp only
  rw [hsplit, List.map_append, List.map_cons, ite_eq_left rfl]
  have hpre : pre.map (fun B' => if B'.id = B.id then f B' else B') = pre := by
    conv_rhs => rw [← List.map_id pre]
    exact List.map_congr_left (fun B' hB' => ite_eq_right (hne B' (List.mem_append_left _ hB')))
  have hpost : post.map (fun B' => if B'.id = B.id then f B' else B') = post := by
    conv_rhs => rw [← List.map_id post]
    exact List.map_congr_left (fun B' hB' => ite_eq_right (hne B' (List.mem_append_right _ hB')))
  rw [hpre, hpost]

/-- Modifying one bin, keeping its identifier, with the modified bin valid and holding its old
items plus `x`. -/
theorem good_mod {τ : Table} {s : State} {x : Item} (h : Inv τ s) {B : Bin} (hB : B ∈ s.bins)
    (f : Bin → Bin) (hid : (f B).id = B.id) (hok : BinOK τ (f B))
    (hitems : (f B).items.Perm (B.items ++ [x])) : Good τ s (s.modBin B.id f) x := by
  obtain ⟨pre, post, hsplit, hmod, hne⟩ := split_of_mem h.nodup hB f
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro B' hB'
    rw [hmod] at hB'
    rcases List.mem_append.1 hB' with h' | h'
    · exact h.ok B' (by rw [hsplit]; simp [h'])
    · rcases List.mem_cons.1 h' with rfl | h'
      · exact hok
      · exact h.ok B' (by rw [hsplit]; simp [h'])
  · rw [hmod]
    have := h.nodup
    rw [hsplit] at this
    simpa [hid] using this
  · intro B' hB'
    rw [hmod] at hB'
    rcases List.mem_append.1 hB' with h' | h'
    · exact (h.lt B' (by rw [hsplit]; simp [h'])).le
    · rcases List.mem_cons.1 h' with rfl | h'
      · rw [hid]; exact (h.lt B hB).le
      · exact (h.lt B' (by rw [hsplit]; simp [h'])).le
  · right
    refine ⟨pre.map Bin.items, B.items, post.map Bin.items, (f B).items, ?_, ?_, hitems⟩
    · unfold State.pack; rw [hsplit]; simp
    · unfold State.pack; rw [hmod]; simp

/-- Opening a new bin with a valid container holding exactly `x`. -/
theorem good_open {τ : Table} {s : State} {x : Item} (h : Inv τ s) {c : Cont}
    (hc : ContOK τ c) (hr : c.res ≤ 1) (hx : c.items = [x]) : Good τ s (s.openBin c) x := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro B hB
    unfold State.openBin at hB
    rcases List.mem_append.1 hB with h' | h'
    · exact h.ok B h'
    · simp at h'; subst h'
      exact ⟨hc, hr, fun p hp => by simp at hp⟩
  · unfold State.openBin
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine List.Nodup.append h.nodup (List.nodup_singleton _) ?_
    intro a ha hb
    simp at hb
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 ha
    have := h.lt B hB; omega
  · intro B hB
    unfold State.openBin at hB
    rcases List.mem_append.1 hB with h' | h'
    · exact (h.lt B h').le
    · simp at h'; subst h'; exact le_rfl
  · left
    unfold State.pack State.openBin
    simp [Bin.items, hx]

lemma Cont.mkRegular_res (c : Cont) : c.mkRegular.res = c.res := by
  unfold Cont.mkRegular; split <;> rfl
lemma Cont.mkRegular_items (c : Cont) : c.mkRegular.items = c.items := by
  unfold Cont.mkRegular; split <;> rfl
lemma Cont.mkRegular_notTemp (c : Cont) : ¬ c.mkRegular.isTemp := by
  unfold Cont.mkRegular Cont.isTemp
  split <;> simp_all
lemma ContOK.mkRegular {τ : Table} {c : Cont} (h : ContOK τ c) : ContOK τ c.mkRegular := by
  unfold Cont.mkRegular
  split
  · rename_i j t hk
    unfold ContOK at h ⊢; rw [hk] at h; exact h
  · exact h

/-- A new container `c` (holding exactly `x`) joins a lone bin `B`. -/
theorem good_join {τ : Table} {s : State} {x : Item} (h : Inv τ s) {B : Bin} (hB : B ∈ s.bins)
    (hlone : B.partner = none) {c : Cont} (hc : ContOK τ c) (hx : c.items = [x])
    (hfit : B.main.res + c.res ≤ 1) (hsign : 1 / 2 < B.main.res ↔ ¬ 1 / 2 < c.res)
    (hct : ¬ c.isTemp) : Good τ s (s.join B c) x := by
  obtain ⟨hm, hm1, -⟩ := h.ok B hB
  apply good_mod h hB _ rfl
  · refine ⟨hm.mkRegular, by rw [Cont.mkRegular_res]; exact hm1, ?_⟩
    intro p hp
    simp at hp; subst hp
    refine ⟨hc, by rw [Cont.mkRegular_res]; exact hfit, by rw [Cont.mkRegular_res]; exact hsign,
      hct, Cont.mkRegular_notTemp _⟩
  · simp [Bin.items, hlone, Cont.mkRegular_items, hx]

/-- A negative container `c` promotes the temporary singleton of class `j` in `B`. -/
theorem good_promoteJoin {τ : Table} (hτ : τ.WF) {s : State} {x : Item} (h : Inv τ s) {B : Bin}
    (hB : B ∈ s.bins) (hlone : B.partner = none) {j : ℕ} (hk : B.main.kind = Kind.single j true)
    {c : Cont} (hc : ContOK τ c) (hx : c.items = [x]) (hneg : ¬ 1 / 2 < c.res)
    (hfit : 2 * τ.ub j + c.res ≤ 1) (hct : ¬ c.isTemp) :
    Good τ s (s.promoteJoin τ B j c) x := by
  obtain ⟨hm, -, -⟩ := h.ok B hB
  unfold ContOK at hm; rw [hk] at hm
  obtain ⟨hj2, hjL, y, hy, hr, hyb, hyu⟩ := hm
  have hub := hτ.large_ub_gt hj2 hjL
  have hb3 := hτ.large_lo j hj2 hjL
  have hc0 := hc.res_nonneg hτ
  apply good_mod h hB _ rfl
  · refine ⟨?_, ?_, ?_⟩
    · unfold ContOK; simp only
      refine ⟨hj2, hjL, by rw [hr]; linarith, by rw [hr]; linarith, fun _ => ⟨y, hy, by rw [hr]⟩,
        fun h => by simp at h⟩
    · simp only; rw [hr]; linarith
    · intro p hp; simp at hp; subst hp
      refine ⟨hc, by simp only; rw [hr]; linarith, ?_, hct, ?_⟩
      · simp only; rw [hr]; constructor
        · intro _; exact hneg
        · intro _; linarith
      · simp [Cont.isTemp]
  · simp [Bin.items, hlone, hx]

/-- A large arrival forms a regular pair in place with a temporary singleton of its class. -/
theorem good_inplace {τ : Table} (hτ : τ.WF) {s : State} {x : Item} (h : Inv τ s) {B : Bin}
    (hB : B ∈ s.bins) (hlone : B.partner = none) {j : ℕ} (hk : B.main.kind = Kind.single j true)
    (hxb : τ.b j < x.size) (hxu : x.size ≤ τ.ub j) :
    Good τ s (s.inplace B j (x.size + τ.ub j) x) x := by
  obtain ⟨hm, -, -⟩ := h.ok B hB
  unfold ContOK at hm; rw [hk] at hm
  obtain ⟨hj2, hjL, y, hy, hr, hyb, hyu⟩ := hm
  have hub := hτ.large_ub_gt hj2 hjL
  have hb3 := hτ.large_lo j hj2 hjL
  have hhalf := hτ.ub_le_half hj2 (le_trans hjL hτ.L_le)
  apply good_mod h hB _ rfl
  · refine ⟨?_, ?_, ?_⟩
    · unfold ContOK; simp only
      refine ⟨hj2, hjL, by linarith, by linarith, fun h => by simp at h, fun _ => ?_⟩
      rw [hy]; simp; linarith
    · simp only; linarith
    · intro p hp; simp [hlone] at hp
  · simp [Bin.items, hlone]

/-- Adding the item to an existing container of a bin. -/
theorem good_addAt {τ : Table} {s : State} {x : Item} (h : Inv τ s) {e : Bin × Slot × Cont}
    (he : e ∈ s.slots) (k : Kind → Kind)
    (hok : ContOK τ { e.2.2.add x with kind := k e.2.2.kind })
    (hnt : ¬ ({ e.2.2.add x with kind := k e.2.2.kind } : Cont).isTemp) :
    Good τ s (s.addAt e.1 e.2.1 x k) x := by
  obtain ⟨B, hB, he'⟩ := List.mem_flatMap.1 he
  obtain ⟨hm, hm1, hp⟩ := h.ok B hB
  unfold Bin.slotList at he'
  rcases List.mem_cons.1 he' with rfl | he'
  · -- main slot
    change ContOK τ { B.main.add x with kind := k B.main.kind } at hok
    change ¬ ({ B.main.add x with kind := k B.main.kind } : Cont).isTemp at hnt
    show Good τ s (s.addAt B Slot.main x k) x
    apply good_mod h hB _ rfl
    · refine ⟨hok, by simpa [Cont.add, Bin.upd] using hm1, ?_⟩
      intro p hp'
      obtain ⟨h1, h2, h3, h4, -⟩ := hp p (by simpa [Bin.upd] using hp')
      exact ⟨h1, by simpa [Cont.add, Bin.upd] using h2, by simpa [Cont.add, Bin.upd] using h3, h4,
        hnt⟩
    · cases hB' : B.partner with
      | none => simp [Bin.upd, Bin.items, hB', Cont.add]
      | some p =>
        simp only [Bin.upd, Bin.items, hB', Cont.add, Option.elim, List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
  · -- partner slot
    cases hB' : B.partner with
    | none => rw [hB'] at he'; simp at he'
    | some p =>
      rw [hB'] at he'
      simp at he'; subst he'
      change ContOK τ { p.add x with kind := k p.kind } at hok
      change ¬ ({ p.add x with kind := k p.kind } : Cont).isTemp at hnt
      show Good τ s (s.addAt B Slot.partner x k) x
      obtain ⟨h1, h2, h3, h4, h5⟩ := hp p hB'
      apply good_mod h hB _ rfl
      · refine ⟨by simpa [Bin.upd] using hm, by simpa [Bin.upd] using hm1, ?_⟩
        intro p' hp'
        simp [Bin.upd, hB'] at hp'; subst hp'
        exact ⟨hok, by simpa [Cont.add, Bin.upd] using h2, by simpa [Cont.add, Bin.upd] using h3,
          hnt, by simpa [Bin.upd] using h5⟩
      · simp [Bin.upd, Bin.items, hB', Cont.add]

/-! ## Search lemmas -/

lemma mem_fitLone {s : State} {pos : Bool} {r : ℝ} {B : Bin} :
    B ∈ fitLone s pos r ↔ B ∈ s.bins ∧ B.partner = none ∧ (1 / 2 < B.main.res ↔ pos = true) ∧
      B.main.res + r ≤ 1 := by
  unfold fitLone; simp only [List.mem_filter, decide_eq_true_eq]

lemma pos_of_fit {a : ℝ} (h : 1 / 2 < a ↔ true = true) : 1 / 2 < a := h.2 rfl
lemma neg_of_fit {a : ℝ} (h : 1 / 2 < a ↔ false = true) : ¬ 1 / 2 < a :=
  fun ha => Bool.false_ne_true (h.1 ha)
lemma sign_pn {a b : ℝ} (ha : 1 / 2 < a) (hb : ¬ 1 / 2 < b) : (1 / 2 < a ↔ ¬ 1 / 2 < b) :=
  ⟨fun _ => hb, fun _ => ha⟩
lemma sign_np {a b : ℝ} (ha : ¬ 1 / 2 < a) (hb : 1 / 2 < b) : (1 / 2 < a ↔ ¬ 1 / 2 < b) :=
  ⟨fun h => absurd h ha, fun h => absurd hb h⟩

lemma mem_of_argmax {α β : Type*} [LinearOrder β] {f : α → β} {l : List α} {a : α}
    (h : l.argmax f = some a) : a ∈ l := List.argmax_mem h

lemma mem_of_head? {α : Type*} {l : List α} {a : α} (h : l.head? = some a) : a ∈ l :=
  List.mem_of_mem_head? h

lemma chooseType_mem {S : Finset ℕ} {α : ℕ → ℝ} {n : ℕ → ℕ} (hS : S.Nonempty) :
    chooseType S α n ∈ S := by
  unfold chooseType
  split_ifs with h1
  · exact (Finset.mem_filter.1 (Finset.min'_mem _ h1)).1
  · exact Finset.min'_mem _ hS

/-- With nonnegative shares summing to one, the chosen type satisfies the quota rule. -/
lemma chooseType_spec {S : Finset ℕ} {α : ℕ → ℝ} {n : ℕ → ℕ} (hα : ∀ i ∈ S, 0 ≤ α i)
    (hsum : ∑ i ∈ S, α i = 1) :
    0 < α (chooseType S α n) ∧
      (n (chooseType S α n) : ℝ) ≤ α (chooseType S α n) * ∑ k ∈ S, (n k : ℝ) := by
  obtain ⟨i, hi, hpos, hle⟩ := quota_exists S α hα hsum n
  have hne : (S.filter (fun i => 0 < α i ∧ (n i : ℝ) ≤ α i * ∑ k ∈ S, (n k : ℝ))).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨hi, hpos, hle⟩⟩
  unfold chooseType
  rw [dite_eq_left hne]
  exact (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2

/-! ## The rules preserve the invariant -/

section Rules
variable {τ : Table} (hτ : τ.WF)
include hτ

/-- An ordinary new container: valid, holding exactly `x`, reservation `≤ 1`, not temporary. -/
structure NewOrd (τ : Table) (c : Cont) (x : Item) : Prop where
  ok : ContOK τ c
  items : c.items = [x]
  le : c.res ≤ 1
  nt : ¬ c.isTemp

theorem good_placeNeg {s : State} {x : Item} (h : Inv τ s) {c : Cont} (hc : NewOrd τ c x)
    (hneg : ¬ 1 / 2 < c.res) : Good τ s (placeNeg τ s c) x := by
  unfold placeNeg
  split
  · rename_i B hB
    obtain ⟨hBm, hl, hs, hf⟩ := mem_fitLone.1 (mem_of_head? hB)
    exact good_join h hBm hl hc.ok hc.items hf (sign_pn (pos_of_fit hs) hneg) hc.nt
  · split
    · rename_i B hB
      have hmem := List.mem_filter.1 (mem_of_argmax hB)
      obtain ⟨hl, j, hk, -, hfit⟩ := of_decide_eq_true hmem.2
      apply Good.of_bins _ (State.incP_bins _ _)
      simp only [hk]
      exact good_promoteJoin hτ h hmem.1 hl hk hc.ok hc.items hneg hfit hc.nt
    · exact good_open h hc.ok hc.le hc.items

omit hτ in
theorem good_placePos {s : State} {x : Item} (h : Inv τ s) {c : Cont} (hc : NewOrd τ c x)
    (hpos : 1 / 2 < c.res) : Good τ s (placePos s c) x := by
  unfold placePos
  split
  · rename_i B hB
    have hmem := List.mem_filter.1 (mem_of_head? hB)
    obtain ⟨hBm, hl, hs, hf⟩ := mem_fitLone.1 hmem.1
    exact good_join h hBm hl hc.ok hc.items hf (sign_np (neg_of_fit hs) hpos) hc.nt
  · split
    · rename_i B hB
      have hmem := List.mem_filter.1 (mem_of_argmax hB)
      obtain ⟨hBm, hl, hs, hf⟩ := mem_fitLone.1 hmem.1
      exact good_join h hBm hl hc.ok hc.items hf (sign_np (neg_of_fit hs) hpos) hc.nt
    · exact good_open h hc.ok hc.le hc.items

theorem good_placeOrd {s : State} {x : Item} (h : Inv τ s) {c : Cont} (hc : NewOrd τ c x) :
    Good τ s (placeOrd τ s c) x := by
  unfold placeOrd
  split_ifs with hp
  · exact good_placePos h hc hp
  · exact good_placeNeg hτ h hc hp

omit hτ in
theorem good_stepHuge {s : State} {x : Item} (h : Inv τ s) (hx : 1 / 2 < x.size) :
    Good τ s (stepHuge s x) x := by
  have hc : ContOK τ ⟨Kind.huge, x.size, [x], s.time⟩ := ⟨x, rfl, rfl, hx⟩
  unfold stepHuge
  split
  · rename_i B hB
    obtain ⟨hBm, hl, hs, hf⟩ := mem_fitLone.1 (mem_of_argmax hB)
    exact good_join h hBm hl hc rfl hf (sign_np (neg_of_fit hs) hx) (by simp [Cont.isTemp])
  · exact good_open h hc x.le_one rfl

theorem good_stepLarge {s : State} {x : Item} (h : Inv τ s) {j : ℕ} (hj2 : 2 ≤ j)
    (hjL : j ≤ τ.L) (hxb : τ.b j < x.size) (hxu : x.size ≤ τ.ub j) :
    Good τ s (stepLarge τ s j x) x := by
  have hub := hτ.large_ub_gt hj2 hjL
  have hb3 := hτ.large_lo j hj2 hjL
  have hhalf := hτ.ub_le_half hj2 (le_trans hjL hτ.L_le)
  unfold stepLarge
  split
  · -- complete the most recently declared pair
    rename_i e he
    have hmem := List.mem_filter.1 (mem_of_argmax he)
    have hk : e.2.2.kind = Kind.pair j true := of_decide_eq_true hmem.2
    obtain ⟨B, hB, he'⟩ := List.mem_flatMap.1 hmem.1
    have hcok : ContOK τ e.2.2 := by
      obtain ⟨hm, -, hp⟩ := h.ok B hB
      unfold Bin.slotList at he'
      rcases List.mem_cons.1 he' with rfl | he'
      · exact hm
      · cases hB' : B.partner with
        | none => rw [hB'] at he'; simp at he'
        | some p => rw [hB'] at he'; simp at he'; subst he'; exact (hp p hB').1
    unfold ContOK at hcok; rw [hk] at hcok
    obtain ⟨-, -, h23, h1, hdecl, -⟩ := hcok
    obtain ⟨y, hy, hyle⟩ := hdecl rfl
    apply good_addAt h hmem.1
    · unfold ContOK; simp only [Cont.add]
      refine ⟨hj2, hjL, h23, h1, fun h => by simp at h, fun _ => ?_⟩
      rw [hy]; simp; linarith
    · simp [Cont.isTemp]
  · split_ifs with hP
    · split
      · rename_i B hB
        obtain ⟨hBm, hl, hs, hf⟩ := mem_fitLone.1 (mem_of_argmax hB)
        apply Good.of_bins _ (State.incN_bins _ _)
        exact good_join h hBm hl ⟨hj2, hjL, x, rfl, rfl, hxb, hxu⟩ rfl hf
          (sign_pn (pos_of_fit hs) (by simp only; linarith)) (by simp [Cont.isTemp])
      · apply Good.of_bins _ (State.incN_bins _ _)
        exact good_open h ⟨hj2, hjL, x, rfl, rfl, hxb, hxu⟩ (by simp; linarith) rfl
    · have hpair : ContOK τ ⟨Kind.pair j true, x.size + τ.ub j, [x], s.time⟩ :=
        ⟨hj2, hjL, by simp only; linarith, by simp only; linarith, fun _ => ⟨x, rfl, le_rfl⟩,
          fun h => by simp at h⟩
      split
      · rename_i B hB
        obtain ⟨hBm, hl, hs, hf⟩ := mem_fitLone.1 (mem_of_head? hB)
        exact Good.of_bins (good_join h hBm hl hpair rfl hf
          (sign_np (neg_of_fit hs) (by simp only; linarith)) (by simp [Cont.isTemp])) (by simp)
      · split
        · rename_i B hB
          have hmem := List.mem_filter.1 (mem_of_argmax hB)
          obtain ⟨hl, hk⟩ := of_decide_eq_true hmem.2
          apply Good.of_bins _ (State.incP_bins _ _)
          exact good_inplace hτ h hmem.1 hl hk hxb hxu
        · exact Good.of_bins (good_open h hpair (by simp; linarith) rfl) (by simp)

theorem good_stepSmall {s : State} {x : Item} (h : Inv τ s) {j : ℕ} (hjL : τ.L < j)
    (hjM : j ≤ τ.M) (hxu : x.size ≤ τ.ub j) : Good τ s (stepSmall τ s j x) x := by
  unfold stepSmall
  split
  · rename_i e he
    have hmem := List.mem_of_find?_eq_some he
    have hsome := List.find?_some he
    simp only [decide_eq_true_eq] at hsome
    obtain ⟨i, hk, hlen⟩ := hsome
    obtain ⟨B, hB, he'⟩ := List.mem_flatMap.1 hmem
    have hcok : ContOK τ e.2.2 := by
      obtain ⟨hm, -, hp⟩ := h.ok B hB
      unfold Bin.slotList at he'
      rcases List.mem_cons.1 he' with rfl | he'
      · exact hm
      · cases hB' : B.partner with
        | none => rw [hB'] at he'; simp at he'
        | some p => rw [hB'] at he'; simp at he'; subst he'; exact (hp p hB').1
    unfold ContOK at hcok; rw [hk] at hcok
    obtain ⟨h1, h2, h3, h4, -, h6⟩ := hcok
    apply good_addAt h hmem
    · unfold ContOK; simp only [Cont.add, id, hk]
      refine ⟨h1, h2, h3, h4, by simp; omega, ?_⟩
      intro y hy; simp at hy
      rcases hy with hy | rfl
      · exact h6 y hy
      · exact hxu
    · simp [Cont.isTemp, hk]
  · apply Good.of_bins _ (State.incS_bins _ _ _)
    have hmem := chooseType_mem (α := τ.salpha j) (n := s.nS j) (hτ.stypes_ne j hjL hjM)
    obtain ⟨hi1, hi⟩ := hτ.stypes_ok j hjL hjM _ hmem
    apply good_placeOrd hτ h
    exact ⟨⟨hjL, hjM, hmem, rfl, by simp; exact hi1, by simp; exact hxu⟩, rfl, hi,
      by simp [Cont.isTemp]⟩

theorem good_stepTiny {s : State} {x : Item} (h : Inv τ s) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ τ.nb) (hxl : τ.bandLo k < x.size) (hxh : x.size ≤ τ.bandHi k) :
    Good τ s (stepTiny τ s k x) x := by
  have hh := hτ.bandHi_pos hk1 hk
  have hhH := hτ.bandHi_le_H hk1 hk
  unfold stepTiny
  split
  · rename_i e he
    have hmem := List.mem_of_find?_eq_some he
    have hsome := List.find?_some he
    simp only [decide_eq_true_eq] at hsome
    obtain ⟨i, hkind, hopen⟩ := hsome
    obtain ⟨B, hB, he'⟩ := List.mem_flatMap.1 hmem
    have hcok : ContOK τ e.2.2 := by
      obtain ⟨hm, -, hp⟩ := h.ok B hB
      unfold Bin.slotList at he'
      rcases List.mem_cons.1 he' with rfl | he'
      · exact hm
      · cases hB' : B.partner with
        | none => rw [hB'] at he'; simp at he'
        | some p => rw [hB'] at he'; simp at he'; subst he'; exact (hp p hB').1
    unfold ContOK at hcok; rw [hkind] at hcok
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hcok
    apply good_addAt h hmem
    · unfold ContOK; simp only [Cont.add, id, hkind]
      refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩
      · intro y hy; simp at hy
        rcases hy with hy | rfl
        · exact h5 y hy
        · exact ⟨hxl, hxh⟩
      · intro hm
        rcases hopen with ⟨-, hlt⟩ | ⟨hnm, -⟩
        · simp; omega
        · exact absurd hm hnm
      · intro hm
        rcases hopen with ⟨hcm, -⟩ | ⟨-, hle⟩
        · exact absurd hcm hm
        · exact tiny_vol_feasible hle hxh
    · simp [Cont.isTemp, hkind]
  · apply Good.of_bins _ (State.incT_bins _ _ _)
    have hmem := chooseType_mem (α := τ.talpha) (n := s.nT k) hτ.ttypes_ne
    obtain ⟨hT1, hT2⟩ := hτ.T_ok _ hmem
    apply good_placeOrd hτ h
    refine ⟨⟨hk1, hk, hmem, rfl, ?_, ?_, ?_⟩, rfl, hT2, by simp [Cont.isTemp]⟩
    · intro y hy; simp at hy; subst hy; exact ⟨hxl, hxh⟩
    · intro _
      simp only [List.length_singleton]
      exact one_le_floor_div hh (by linarith)
    · intro _; simp; linarith

theorem good_dispatch {s : State} {x : Item} (h : Inv τ s) : Good τ s (dispatch τ s x) x := by
  unfold dispatch
  split_ifs with h1 h2 h3
  · exact good_stepHuge h h1
  · obtain ⟨hj2, hjM, hb, hu⟩ := hτ.cls_spec h2 (not_lt.1 h1)
    exact good_stepLarge hτ h hj2 h3 hb hu
  · obtain ⟨hj2, hjM, hb, hu⟩ := hτ.cls_spec h2 (not_lt.1 h1)
    exact good_stepSmall hτ h (not_le.1 h3) hjM hu
  · obtain ⟨hk1, hk, hl, hh⟩ := hτ.band_spec x.pos (not_lt.1 h2)
    exact good_stepTiny hτ h hk1 hk hl hh

/-- **One v4 step preserves the invariant and places the item without relocation.** -/
theorem step_good {s : State} {x : Item} (h : Inv τ s) :
    Inv τ (step τ s x) ∧ NoReloc s.pack (step τ s x).pack x := by
  obtain ⟨⟨hok, hnd, hle⟩, hnr⟩ := good_dispatch hτ (x := x) h
  refine ⟨⟨hok, hnd, fun B hB => Nat.lt_succ_of_le (hle B hB)⟩, hnr⟩

end Rules

lemma inv_init (τ : Table) : Inv τ State.init := ⟨by simp [State.init], by simp [State.init],
  by simp [State.init]⟩

/-- **The v4 algorithm as a deterministic online algorithm.** -/
noncomputable def v4 (τ : Table) (hτ : τ.WF) : OnlineAlg where
  σ := State
  init := State.init
  step := step τ
  pack := State.pack
  inv := Inv τ
  inv_init := inv_init τ
  inv_step := fun _ _ h => (step_good hτ h).1
  pack_init := rfl
  noReloc := fun _ _ h => (step_good hτ h).2

/-- **Physical feasibility (PROOF.md):** for every finite input, every bin of the v4 packing
has load at most one, and the packing is a permutation of the input. -/
theorem v4_feasible (τ : Table) (hτ : τ.WF) : (v4 τ hτ).Feasible := by
  intro I b hb
  have h : Inv τ ((v4 τ hτ).run I) := (v4 τ hτ).inv_run I
  change b ∈ State.pack ((v4 τ hτ).run I) at hb
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hb
  exact (h.ok B hB).load_le hτ

theorem v4_isPacking (τ : Table) (hτ : τ.WF) (I : List Item) :
    IsPacking I ((v4 τ hτ).packing I) :=
  (v4 τ hτ).isPacking (v4_feasible τ hτ) I

end C94
