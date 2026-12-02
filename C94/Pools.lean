module

public import C94.Weights

/-!
# C94 — pool-by-pool accounting on the concrete v4 state

For a reachable state (physical invariant `Inv`, accounting invariant `AInv`, quota
invariant `QInv`), threshold `t` and row parameters `rp`, with container charge
`ch v = charge(reservation)` and container weight `W v = Σ_{items} wt`:

* `pool_decomp` : every container belongs to exactly one pool (huge, large class `j ∈ [2,L]`,
  small class `j ∈ (L,M]`, tiny band `k ∈ [1,nb]`), so any census splits by pool;
* `huge_pool`   : a huge container's charge equals its item weight;
* `small_pool`  : small class `j` has `Σ ch - Σ W ≤ L_j` (`small_class_deficit`), using the
  machine facts `n_i = nS j i`, `e_i ≤ 1`, and at most one open container;
* `tiny_pool`   : tiny band `k` has `Σ ch - Σ W ≤ 3 |types|` (`tiny_band_deficit`), using the
  closed-load guarantees `> F_i` and at most one open container;
* `basic_pool`  : a large class not containing `t` and without the anchor rule has deficit
  `≤ 6` (endpoint charges, `basic_large_deficit`, `LCInv` on the machine);
* `anchor_pool` : the eligible anchor class has deficit `≤ 4 ≤ 6` (`anchor_small_charge`,
  distinct anchors, `anchor_cover`).
-/

@[expose] public section

namespace C94

open Classical Finset

/-! ## Generic list/finset sums -/

lemma list_sum_finset {α : Type*} (l : List α) (S : Finset ℕ) (f : ℕ → α → ℝ) :
    (l.map (fun v => ∑ i ∈ S, f i v)).sum = ∑ i ∈ S, (l.map (f i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

lemma list_sum_le {α : Type*} {l : List α} {f g : α → ℝ} (h : ∀ v ∈ l, f v ≤ g v) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih (fun v hv => h v (by simp [hv])))

lemma list_sum_congr {α : Type*} {l : List α} {f g : α → ℝ} (h : ∀ v ∈ l, f v = g v) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

lemma list_sum_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun v => f v + g v)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma list_sum_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun v => f v - g v)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma list_sum_mul {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map (fun v => c * f v)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma list_sum_nonneg {α : Type*} {l : List α} {f : α → ℝ} (h : ∀ v ∈ l, 0 ≤ f v) :
    0 ≤ (l.map f).sum := by
  have := list_sum_le (f := fun _ => (0 : ℝ)) (g := f) h
  simpa using this

lemma cenN_real (φ : Cont × Bool → ℕ) (s : State) :
    (cenN φ s : ℝ) = (s.views.map (fun v => (φ v : ℝ))).sum := by
  rw [cenN_cast]; rfl

/-- Weight of a container. -/
noncomputable def contW (τ : Table) (t : ℝ) (rp : RowParams) (c : Cont) : ℝ :=
  weightOf (wt τ t rp) c.items

/-- The total item weight of the input is the sum of the container weights of the final
state. -/
theorem weight_views (τ : Table) (hτ : τ.WF) (t : ℝ) (rp : RowParams) (I : List Item) :
    weightOf (wt τ t rp) I =
      (((v4 τ hτ).run I).views.map (fun v => contW τ t rp v.1)).sum := by
  have hperm := (v4 τ hτ).pack_perm I
  rw [← weightOf_perm _ hperm, weightOf_flatten]
  change ((State.pack ((v4 τ hτ).run I)).map (weightOf (wt τ t rp))).sum = _
  unfold State.pack State.views
  generalize ((v4 τ hτ).run I).bins = bins
  induction bins with
  | nil => simp
  | cons B bins ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih]
    congr 1
    unfold Bin.items Bin.views contW
    cases B.partner <;> simp [weightOf]

/-! ## Container facts at a reachable state -/

/-- A reachable state: all invariants. -/
structure Reach (τ : Table) (s : State) : Prop where
  inv : Inv τ s
  acc : AInv τ s
  quota : QInv τ s

lemma v4_reach (τ : Table) (hτ : τ.WF) (I : List Item) : Reach τ ((v4 τ hτ).run I) :=
  ⟨(v4 τ hτ).inv_run I, v4_ainv τ hτ I, v4_quota τ hτ I⟩

/-- Pointwise pool decomposition of a view function. -/
lemma pool_point {τ : Table} {s : State} (h : Reach τ s) (g : Cont × Bool → ℝ)
    {v : Cont × Bool} (hv : v ∈ s.views) :
    g v = (if v.1.kind.isH then g v else 0) +
      ∑ j ∈ Icc 2 τ.L, (if v.1.kind.isL j then g v else 0) +
      ∑ j ∈ Ioc τ.L τ.M, (if v.1.kind.isSmJ j then g v else 0) +
      ∑ k ∈ Icc 1 τ.nb, (if v.1.kind.isTiK k then g v else 0) := by
  have hok := views_contOK h.inv hv
  unfold ContOK at hok
  cases hk : v.1.kind with
  | huge => simp
  | single j b =>
    rw [hk] at hok; obtain ⟨hj2, hjL, -⟩ := hok
    simp only [Kind.isH_single, Kind.isL_single, Kind.isSmJ_single, Kind.isTiK_single, beq_iff_eq]
    simp [Finset.sum_ite_eq, hj2, hjL]
  | pair j b =>
    rw [hk] at hok; obtain ⟨hj2, hjL, -⟩ := hok
    simp only [Kind.isH_pair, Kind.isL_pair, Kind.isSmJ_pair, Kind.isTiK_pair, beq_iff_eq]
    simp [Finset.sum_ite_eq, hj2, hjL]
  | small j i =>
    rw [hk] at hok; obtain ⟨hjL, hjM, -⟩ := hok
    simp only [Kind.isH_small, Kind.isL_small, Kind.isSmJ_small, Kind.isTiK_small, beq_iff_eq]
    simp [Finset.sum_ite_eq, hjL, hjM]
  | tiny k i =>
    rw [hk] at hok; obtain ⟨hk1, hkn, -⟩ := hok
    simp only [Kind.isH_tiny, Kind.isL_tiny, Kind.isSmJ_tiny, Kind.isTiK_tiny, beq_iff_eq]
    simp [Finset.sum_ite_eq, hk1, hkn]

/-- **Pool decomposition** of any census. -/
theorem pool_decomp {τ : Table} {s : State} (h : Reach τ s) (g : Cont × Bool → ℝ) :
    (s.views.map g).sum = (s.views.map (fun v => if v.1.kind.isH then g v else 0)).sum +
      ∑ j ∈ Icc 2 τ.L, (s.views.map (fun v => if v.1.kind.isL j then g v else 0)).sum +
      ∑ j ∈ Ioc τ.L τ.M, (s.views.map (fun v => if v.1.kind.isSmJ j then g v else 0)).sum +
      ∑ k ∈ Icc 1 τ.nb, (s.views.map (fun v => if v.1.kind.isTiK k then g v else 0)).sum := by
  rw [list_sum_congr (fun v hv => pool_point h g hv)]
  rw [list_sum_add, list_sum_add, list_sum_add, list_sum_finset, list_sum_finset, list_sum_finset]

/-- Counting a type-indexed function over the views of a pool. -/
lemma type_sum {s : State} (S : Finset ℕ) (P : ℕ → Cont × Bool → ℕ) (f : Cont × Bool → ℝ)
    (c : ℕ → ℝ) (h : ∀ v ∈ s.views, f v = ∑ i ∈ S, (P i v : ℝ) * c i) :
    (s.views.map f).sum = ∑ i ∈ S, (cenN (P i) s : ℝ) * c i := by
  rw [list_sum_congr h, list_sum_finset]
  apply Finset.sum_congr rfl
  intro i _
  rw [cenN_real]
  induction s.views with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-! ## Huge containers -/

theorem huge_pool {τ : Table} {s : State} (h : Reach τ s) (t : ℝ) (rp : RowParams) :
    (s.views.map (fun v => if v.1.kind.isH then chargeOf t rp.w v.1.res - contW τ t rp v.1
      else 0)).sum = 0 := by
  rw [list_sum_congr (g := fun _ => (0 : ℝ))]; · simp
  intro v hv
  split_ifs with hH
  · have hok := views_contOK h.inv hv
    unfold ContOK at hok
    cases hk : v.1.kind <;> rw [hk] at hH hok <;> simp at hH
    obtain ⟨x, hx, hr, hx2⟩ := hok
    unfold contW; rw [hx, hr]
    simp [weightOf, Table.WF.wt_huge t rp hx2]
  · rfl

lemma weightOf_const {f : Item → ℝ} {l : List Item} {c : ℝ} (h : ∀ y ∈ l, f y = c) :
    weightOf f l = l.length * c := by
  induction l with
  | nil => simp [weightOf]
  | cons a l ih =>
    simp only [weightOf, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [h a (by simp)]
    have := ih (fun y hy => h y (by simp [hy])); unfold weightOf at this; rw [this]; ring

lemma weightOf_eq_sum {f g : Item → ℝ} {l : List Item} (h : ∀ y ∈ l, f y = g y) :
    weightOf f l = weightOf g l := by
  unfold weightOf; rw [List.map_congr_left h]

lemma ite_sub_ite (p : Prop) [Decidable p] (a b : ℝ) :
    (if p then a - b else 0) = (if p then a else 0) - (if p then b else 0) := by
  split_ifs <;> ring

/-! ## Small classes -/

theorem small_pool {τ : Table} (hτ : τ.WF) {s : State} (h : Reach τ s) (t : ℝ)
    (rp : RowParams) (hw0 : 0 ≤ rp.w) (hw1 : rp.w ≤ 1) {j : ℕ} (hjL : τ.L < j)
    (hjM : j ≤ τ.M) :
    (s.views.map (fun v => if v.1.kind.isSmJ j then chargeOf t rp.w v.1.res - contW τ t rp v.1
      else 0)).sum ≤ τ.Lsmall j := by
  set S := τ.stypes j
  have hS : S.Nonempty := hτ.stypes_ne j hjL hjM
  set n : ℕ → ℝ := fun i => (cenN (cSm j i) s : ℝ) with hn
  set r : ℕ → ℝ := τ.rS t rp.w j with hr
  set J : ℕ := S.max' hS
  -- container facts
  have hfact : ∀ v ∈ s.views, v.1.kind.isSmJ j = true → ∃ i ∈ S, v.1.kind = Kind.small j i ∧
      v.1.res = i * τ.ub j ∧ 1 ≤ v.1.items.length ∧ v.1.items.length ≤ i ∧
      (∀ y ∈ v.1.items, τ.b j < y.size ∧ y.size ≤ τ.ub j) ∧ 2 ≤ j := by
    intro v hv hj
    have hok := views_contOK h.inv hv
    have hX := (h.acc.vok v hv).1
    unfold ContOK at hok; unfold ContX at hX
    cases hk : v.1.kind <;> rw [hk] at hj hok hX <;> simp at hj
    rename_i j' i; subst hj
    obtain ⟨-, -, hi, hres, hlen, hy⟩ := hok
    obtain ⟨hj2, hy', hne⟩ := hX
    refine ⟨i, hi, rfl, hres, ?_, hlen, fun y hy0 => ⟨hy' y hy0, hy y hy0⟩, hj2⟩
    cases hl : v.1.items with
    | nil => exact absurd hl hne
    | cons a l => simp
  have hnone : ∀ v ∈ s.views, v.1.kind.isSmJ j = false → ∀ i, cSm j i v = 0 := by
    intro v hv hj i
    rcases v with ⟨c, b⟩
    cases hk : c.kind <;> simp_all
  -- charge
  have hch : (s.views.map (fun v => if v.1.kind.isSmJ j then chargeOf t rp.w v.1.res else 0)).sum =
      ∑ i ∈ S, n i * r i := by
    apply type_sum S (cSm j) _ r
    intro v hv
    by_cases hj : v.1.kind.isSmJ j = true
    · obtain ⟨i₀, hi₀, hk, hres, -⟩ := hfact v hv hj
      rw [ite_eq_left hj, hres]
      rcases v with ⟨c, b⟩
      simp only at hk ⊢
      simp only [cSm_mk, hk, Kind.isSm_small, beq_self_eq_true, Bool.true_and]
      rw [Finset.sum_eq_single i₀]
      · simp [r, Table.rS]
      · intro i _ hne; simp [Ne.symm hne]
      · intro hn; exact absurd hi₀ hn
    · rw [ite_eq_right hj]
      simp [hnone v hv (by simpa using hj)]
  -- weight
  set N : ℝ := (s.views.map (fun v => if v.1.kind.isSmJ j then (v.1.items.length : ℝ) else 0)).sum
  have hW : (s.views.map (fun v => if v.1.kind.isSmJ j then contW τ t rp v.1 else 0)).sum =
      τ.zS t rp.w j * N := by
    rw [← list_sum_mul]
    apply list_sum_congr
    intro v hv
    by_cases hj : v.1.kind.isSmJ j = true
    · obtain ⟨i₀, -, -, -, -, -, hy, hj2⟩ := hfact v hv hj
      rw [ite_eq_left hj, ite_eq_left hj]
      unfold contW
      rw [weightOf_const (c := τ.zS t rp.w j) (fun y hy0 =>
        hτ.wt_small t rp hj2 hjL hjM (hy y hy0).1 (hy y hy0).2)]
      ring
    · rw [ite_eq_right hj, ite_eq_right hj]; ring
  -- item count
  have hN : (∑ i ∈ S, (i : ℝ) * n i) - ((J : ℝ) - 1) ≤ N := by
    have htyp : (s.views.map (fun v => if v.1.kind.isSmJ j then (v.1.kind.typ : ℝ) else 0)).sum =
        ∑ i ∈ S, n i * i := by
      apply type_sum S (cSm j) _ (fun i => (i : ℝ))
      intro v hv
      by_cases hj : v.1.kind.isSmJ j = true
      · obtain ⟨i₀, hi₀, hk, -⟩ := hfact v hv hj
        rw [ite_eq_left hj]
        rcases v with ⟨c, b⟩
        simp only at hk ⊢
        simp only [cSm_mk, hk, Kind.isSm_small, beq_self_eq_true, Bool.true_and, Kind.typ_small]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hne; simp [Ne.symm hne]
        · intro hn; exact absurd hi₀ hn
      · rw [ite_eq_right hj]; simp [hnone v hv (by simpa using hj)]
    have hpt : ∀ v ∈ s.views, (if v.1.kind.isSmJ j then (v.1.kind.typ : ℝ) else 0) -
        ((J : ℝ) - 1) * (cOS j v : ℝ) ≤ (if v.1.kind.isSmJ j then (v.1.items.length : ℝ) else 0) := by
      intro v hv
      by_cases hj : v.1.kind.isSmJ j = true
      · obtain ⟨i₀, hi₀, hk, -, h1, h2, -, -⟩ := hfact v hv hj
        have hJ : i₀ ≤ J := S.le_max' i₀ hi₀
        rw [ite_eq_left hj, ite_eq_left hj]
        rcases v with ⟨c, b⟩
        simp only at hk h1 h2 ⊢
        simp only [cOS_mk, hk, Kind.isSmJ_small, beq_self_eq_true, Kind.typ_small, true_and]
        split_ifs with hlt
        · have : (i₀ : ℝ) ≤ J := by exact_mod_cast hJ
          have : (1 : ℝ) ≤ c.items.length := by exact_mod_cast h1
          push_cast; linarith
        · have : (i₀ : ℝ) ≤ c.items.length := by exact_mod_cast not_lt.1 hlt
          push_cast; linarith
      · rw [ite_eq_right hj, ite_eq_right hj]
        rcases v with ⟨c, b⟩
        simp only at hj ⊢
        simp [cOS_mk, hj]
    have hsum := list_sum_le hpt
    rw [list_sum_sub, htyp, list_sum_mul, ← cenN_real] at hsum
    have hO := h.acc.opn.oS j
    have hO' : (cenN (cOS j) s : ℝ) ≤ 1 := by exact_mod_cast hO
    have hJ1 : (1 : ℝ) ≤ J := by
      have := (hτ.stypes_ok j hjL hjM J (S.max'_mem hS)).1; exact_mod_cast this
    have : ∑ i ∈ S, (i : ℝ) * n i = ∑ i ∈ S, n i * i := Finset.sum_congr rfl (fun i _ => by ring)
    nlinarith
  -- quota deviations
  have he : ∀ i ∈ S, n i - τ.salpha j i * (∑ k ∈ S, n k) ≤ 1 := by
    intro i hi
    have := h.quota.qs j hjL hjM i hi
    simp only [n, ← h.acc.ctr.nS]; linarith
  have hdef := small_class_deficit S hS (τ.salpha j) r n N
    (fun i hi => (hτ.stypes_ok j hjL hjM i hi).1) (fun i _ => hτ.salpha_nonneg j i)
    (hτ.salpha_sum j hjL hjM) (fun i _ => chargeOf_nonneg hw0 hw1)
    (fun i _ => chargeOf_le_one hw0 hw1) he hN
  rw [list_sum_congr (fun v _ => ite_sub_ite _ _ _), list_sum_sub, hch, hW]
  unfold Table.Lsmall; rw [dite_eq_left hS]
  unfold Table.zS
  exact hdef

/-! ## Tiny bands -/

namespace Table.WF
variable {τ : Table} (hτ : τ.WF)
include hτ

lemma bandLo_lt {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ τ.nb) : τ.bandLo k < τ.bandHi k := by
  unfold Table.bandLo Table.bandHi
  have := hτ.canti (k - 1) (by omega)
  rwa [show k - 1 + 1 = k by omega] at this

lemma Fband_nonneg {k i : ℕ} (hk : k ≤ τ.nb) : 0 ≤ τ.Fband k i := by
  unfold Table.Fband
  exact le_trans (mul_nonneg (hτ.c_nonneg hk) (Nat.cast_nonneg _)) (le_max_right _ _)

lemma Fband_le_T {k i : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ τ.nb) (hi : i ∈ τ.ttypes) :
    τ.Fband k i ≤ τ.T i := by
  have hh := hτ.bandHi_pos hk1 hk
  have hl := hτ.bandLo_lt hk1 hk
  have hl0 : 0 ≤ τ.bandLo k := hτ.c_nonneg hk
  have hT0 : 0 ≤ τ.T i := le_trans hτ.bM_pos.le (hτ.T_ok i hi).1
  unfold Table.Fband Table.tinyK
  apply max_le (by linarith)
  have h1 := floor_div_mul_le hh hT0
  have h2 : τ.bandLo k * (⌊τ.T i / τ.bandHi k⌋₊ : ℝ) ≤ τ.bandHi k * ⌊τ.T i / τ.bandHi k⌋₊ :=
    mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg _)
  linarith

/-- A tiny container that no longer accepts items holds more than `F_i`. -/
lemma tiny_closed {c : Cont} {k i : ℕ} (hk : c.kind = Kind.tiny k i) (hok : ContOK τ c)
    (hcl : ¬ tinyOpen τ k i c) : τ.Fband k i < load c.items := by
  unfold ContOK at hok; rw [hk] at hok
  obtain ⟨hk1, hkn, hi, -, hy, hcnt, -⟩ := hok
  unfold tinyOpen at hcl
  push Not at hcl
  obtain ⟨h1, h2⟩ := hcl
  unfold Table.Fband
  by_cases hm : τ.countMode k i
  · have hlen : c.items.length = τ.tinyK k i := le_antisymm (hcnt hm) (h1 hm)
    have hh := hτ.bandHi_pos hk1 hkn
    have hk1' : 1 ≤ τ.tinyK k i := by
      unfold Table.tinyK
      exact one_le_floor_div hh (le_trans (hτ.bandHi_le_H hk1 hkn) (hτ.T_ok i hi).1)
    exact tiny_count_closed hk1' hlen (fun y hy0 => (hy y hy0).1) hm
  · exact tiny_vol_closed hm (h2 hm)

end Table.WF

theorem tiny_pool {τ : Table} (hτ : τ.WF) (hB : 1 / 2 ≤ τ.tinyB) {s : State} (h : Reach τ s)
    (t : ℝ) (rp : RowParams) (hw0 : 0 ≤ rp.w) (hw1 : rp.w ≤ 1) (hf : 1 ≤ rp.f) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ τ.nb) :
    (s.views.map (fun v => if v.1.kind.isTiK k then chargeOf t rp.w v.1.res - contW τ t rp v.1
      else 0)).sum ≤ 3 * τ.ttypes.card := by
  set S := τ.ttypes
  have hS : S.Nonempty := hτ.ttypes_ne
  set n : ℕ → ℝ := fun i => (cenN (cTi k i) s : ℝ) with hn
  set r : ℕ → ℝ := τ.rT t rp.w with hr
  set F : ℕ → ℝ := τ.Fband k with hF
  have hfact : ∀ v ∈ s.views, v.1.kind.isTiK k = true → ∃ i ∈ S, v.1.kind = Kind.tiny k i ∧
      v.1.res = τ.T i ∧ (∀ y ∈ v.1.items, y.size ≤ τ.bandHi k) := by
    intro v hv hj
    have hok := views_contOK h.inv hv
    unfold ContOK at hok
    cases hkd : v.1.kind <;> rw [hkd] at hj hok <;> simp at hj
    rename_i k' i; subst hj
    obtain ⟨-, -, hi, hres, hy, -⟩ := hok
    exact ⟨i, hi, rfl, hres, fun y hy0 => (hy y hy0).2⟩
  have hnone : ∀ v ∈ s.views, v.1.kind.isTiK k = false → ∀ i, cTi k i v = 0 := by
    intro v hv hj i
    rcases v with ⟨c, b⟩
    cases hkd : c.kind <;> simp_all
  -- generic type sum over this band
  have htype : ∀ g : ℕ → ℝ, (s.views.map (fun v => if v.1.kind.isTiK k then g v.1.kind.typ
      else 0)).sum = ∑ i ∈ S, n i * g i := by
    intro g
    apply type_sum S (cTi k) _ g
    intro v hv
    by_cases hj : v.1.kind.isTiK k = true
    · obtain ⟨i₀, hi₀, hkd, -⟩ := hfact v hv hj
      rw [ite_eq_left hj]
      rcases v with ⟨c, b⟩
      simp only at hkd ⊢
      simp only [cTi_mk, hkd, Kind.isTi_tiny, beq_self_eq_true, Bool.true_and, Kind.typ_tiny]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne; simp [Ne.symm hne]
      · intro hn; exact absurd hi₀ hn
    · rw [ite_eq_right hj]; simp [hnone v hv (by simpa using hj)]
  -- charge
  have hch : (s.views.map (fun v => if v.1.kind.isTiK k then chargeOf t rp.w v.1.res else 0)).sum =
      ∑ i ∈ S, n i * r i := by
    rw [← htype r]
    apply list_sum_congr
    intro v hv
    by_cases hj : v.1.kind.isTiK k = true
    · obtain ⟨i₀, -, hkd, hres, -⟩ := hfact v hv hj
      rw [ite_eq_left hj, ite_eq_left hj, hres, hkd]; simp [r, Table.rT]
    · rw [ite_eq_right hj, ite_eq_right hj]
  -- weight
  set Ld : ℝ := (s.views.map (fun v => if v.1.kind.isTiK k then load v.1.items else 0)).sum
  set D := τ.tinyD t rp.w
  have hW : (s.views.map (fun v => if v.1.kind.isTiK k then contW τ t rp v.1 else 0)).sum =
      rp.f * D * Ld := by
    rw [← list_sum_mul]
    apply list_sum_congr
    intro v hv
    by_cases hj : v.1.kind.isTiK k = true
    · obtain ⟨-, -, -, -, hy⟩ := hfact v hv hj
      rw [ite_eq_left hj, ite_eq_left hj]
      unfold contW
      rw [weightOf_eq_sum (g := fun y => rp.f * D * y.size)
        (fun y hy0 => hτ.wt_tiny t rp hk1 hk (hy y hy0))]
      unfold weightOf load
      rw [list_sum_mul]
    · rw [ite_eq_right hj, ite_eq_right hj]; ring
  -- closed loads
  have hload : (∑ i ∈ S, n i * F i) - 1 ≤ Ld := by
    have hpt : ∀ v ∈ s.views, (if v.1.kind.isTiK k then F v.1.kind.typ else 0) -
        (cOT τ k v : ℝ) ≤ (if v.1.kind.isTiK k then load v.1.items else 0) := by
      intro v hv
      by_cases hj : v.1.kind.isTiK k = true
      · obtain ⟨i₀, hi₀, hkd, -⟩ := hfact v hv hj
        rw [ite_eq_left hj, ite_eq_left hj]
        rcases v with ⟨c, b⟩
        simp only at hkd ⊢
        simp only [cOT_mk, hkd, Kind.isTiK_tiny, beq_self_eq_true, Kind.typ_tiny, true_and]
        split_ifs with hop
        · have := hτ.Fband_le_T hk1 hk hi₀ (k := k)
          have := (hτ.T_ok i₀ hi₀).2
          have := load_nonneg c.items
          push_cast; simp only [F]; linarith
        · have := hτ.tiny_closed hkd (views_contOK h.inv hv) hop
          simp only [F]; push_cast; linarith
      · rw [ite_eq_right hj, ite_eq_right hj]
        rcases v with ⟨c, b⟩
        simp only at hj ⊢
        simp [cOT_mk, hj]
    have hsum := list_sum_le hpt
    rw [list_sum_sub, htype F, ← cenN_real] at hsum
    have hO : (cenN (cOT τ k) s : ℝ) ≤ 1 := by exact_mod_cast h.acc.opn.oT k
    linarith
  have he : ∀ i ∈ S, n i - τ.talpha i * (∑ l ∈ S, n l) ≤ 1 := by
    intro i hi
    have := h.quota.qt k i hi
    simp only [n, ← h.acc.ctr.nT]; linarith
  have hr0 : ∀ i ∈ S, 0 ≤ r i := fun i _ => chargeOf_nonneg hw0 hw1
  have hr1 : ∀ i ∈ S, r i ≤ 1 := fun i _ => chargeOf_le_one hw0 hw1
  have hpool := pool_charge_bound S τ.talpha r n hr0 hr1 he
  have hLd0 : 0 ≤ Ld := list_sum_nonneg (fun v _ => by split_ifs; exact load_nonneg _; rfl)
  have hdef := tiny_band_deficit S hS τ.talpha r F n Ld (∑ i ∈ S, n i * r i) τ.tinyB D rp.f
    (fun i _ => hτ.talpha_nonneg i) hτ.talpha_sum hr0 (fun i _ => hτ.Fband_nonneg hk)
    (fun i hi => le_trans (hτ.Fband_le_T hk1 hk hi) (hτ.T_ok i hi).2)
    (Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)) he (Table.tinyB_le hk1 hk) (by linarith)
    rfl (Table.tinyD_le_two hτ hB hw0 hw1) hload hLd0 hpool hf
  rw [list_sum_congr (fun v _ => ite_sub_ite _ _ _), list_sum_sub, hch, hW]
  exact hdef

/-! ## Large classes -/

lemma chargeOf_neg {t w V : ℝ} (h : ¬ 1 / 2 < V) : chargeOf t w V = if V ≤ t then 1 - w else 1 := by
  unfold chargeOf; rw [ite_eq_right h]

lemma chargeOf_pos {t w V : ℝ} (h : 1 / 2 < V) : chargeOf t w V = if 1 - t ≤ V then 1 else w := by
  unfold chargeOf; rw [ite_eq_left h]

/-- Facts about a container of large class `j`. -/
lemma large_fact {τ : Table} {s : State} (h : Reach τ s) {v : Cont × Bool} (hv : v ∈ s.views)
    {j : ℕ} (hj : v.1.kind.isL j = true) :
    2 ≤ j ∧ j ≤ τ.L ∧ (∀ y ∈ v.1.items, τ.b j < y.size ∧ y.size ≤ τ.ub j) ∧
    ((∃ b, v.1.kind = Kind.single j b ∧ ∃ x, v.1.items = [x] ∧ v.1.res = x.size) ∨
     (∃ b, v.1.kind = Kind.pair j b ∧ (∃ a ∈ v.1.items, v.1.res = a.size + τ.ub j) ∧
        2 / 3 < v.1.res)) := by
  have hok := views_contOK h.inv hv
  have hX := (h.acc.vok v hv).1
  unfold ContOK at hok; unfold ContX at hX
  cases hk : v.1.kind <;> rw [hk] at hj hok hX <;> simp at hj
  · rename_i j' b; subst hj
    obtain ⟨hj2, hjL, x, hx, hr, hxb, hxu⟩ := hok
    refine ⟨hj2, hjL, ?_, Or.inl ⟨b, rfl, x, hx, hr⟩⟩
    rw [hx]; simp; exact ⟨hxb, hxu⟩
  · rename_i j' b; subst hj
    obtain ⟨hj2, hjL, h23, -⟩ := hok
    obtain ⟨hcls, hanc, -⟩ := hX
    exact ⟨hj2, hjL, hcls, Or.inr ⟨b, rfl, hanc, h23⟩⟩

lemma cL_split (j : ℕ) (v : Cont × Bool) : cL j v = cS j v + cP j v := by
  rcases v with ⟨c, b⟩; cases hk : c.kind <;> simp [hk]

lemma nL_split {τ : Table} {s : State} (h : Reach τ s) (j : ℕ) :
    (s.nL j : ℝ) = (cenN (cS j) s : ℝ) + (cenN (cP j) s : ℝ) := by
  rw [h.acc.ctr.nL j]
  have : cenN (cL j) s = cenN (cS j) s + cenN (cP j) s := by
    unfold cenN
    induction s.views with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, cL_split]; ring
  rw [this]; push_cast; ring

/-- Number of items above `g` in a list. -/
noncomputable def cntAbove (g : ℝ) (l : List Item) : ℕ := (l.filter (fun y => decide (g < y.size))).length

lemma weightOf_anchor {f : Item → ℝ} {l : List Item} {z β g : ℝ}
    (h : ∀ y ∈ l, f y = z + (if g < y.size then β else 0)) :
    weightOf f l = z * l.length + β * cntAbove g l := by
  induction l with
  | nil => simp [weightOf, cntAbove]
  | cons a l ih =>
    have ih' := ih (fun y hy => h y (by simp [hy]))
    unfold weightOf cntAbove at ih' ⊢
    rw [List.map_cons, List.sum_cons, ih', h a (by simp), List.filter_cons]
    by_cases hg : g < a.size
    · simp [hg]; ring
    · simp [hg]; ring

lemma cntAbove_pos {g : ℝ} {l : List Item} {y : Item} (hy : y ∈ l) (hg : g < y.size) :
    1 ≤ cntAbove g l := by
  unfold cntAbove
  exact List.length_pos_of_mem (List.mem_filter.2 ⟨hy, by simpa using hg⟩)

theorem basic_pool {τ : Table} (hτ : τ.WF) {s : State} (h : Reach τ s) (t : ℝ)
    (rp : RowParams) (hw0 : 0 ≤ rp.w) (hw1 : rp.w ≤ 1) {j : ℕ}
    (hnt : ¬ τ.IsThr t j) (hna : rp.anc ≠ some j) :
    (s.views.map (fun v => if v.1.kind.isL j then chargeOf t rp.w v.1.res - contW τ t rp v.1
      else 0)).sum ≤ 6 := by
  set r₁ := τ.r1 t rp.w j
  set r₂ := τ.r2 t rp.w j
  set S : ℝ := (cenN (cS j) s : ℝ)
  set P : ℝ := (cenN (cP j) s : ℝ)
  set N : ℝ := (cenN (cN j) s : ℝ)
  have hch : (s.views.map (fun v => if v.1.kind.isL j then chargeOf t rp.w v.1.res else 0)).sum ≤
      S * r₁ + P * r₂ := by
    have hpt : ∀ v ∈ s.views, (if v.1.kind.isL j then chargeOf t rp.w v.1.res else 0) ≤
        (cS j v : ℝ) * r₁ + (cP j v : ℝ) * r₂ := by
      intro v hv
      by_cases hj : v.1.kind.isL j = true
      · obtain ⟨hj2, hjL, hcls, hcase⟩ := large_fact h hv hj
        have hjM := le_trans hjL hτ.L_le
        have hub := hτ.ub_le_half hj2 hjM
        rw [ite_eq_left hj]
        rcases hcase with ⟨b, hk, x, hx, hr⟩ | ⟨b, hk, ⟨a, ha, hr⟩, h23⟩
        · rcases v with ⟨c, bb⟩
          simp only at hk hx hr ⊢
          simp only [cS_mk, cP_mk, hk, Kind.isS_single, Kind.isP_single, beq_self_eq_true]
          simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, one_mul,
            zero_mul, add_zero]
          obtain ⟨hxb, hxu⟩ := hcls x (by rw [hx]; simp)
          rw [hr]
          unfold Table.IsThr at hnt
          have hnt' : ¬ (τ.b j < t ∧ t ≤ τ.ub j) := fun h' => hnt ⟨hj2, hjL, h'⟩
          simp only [r₁, Table.r1]
          rw [chargeOf_neg (show ¬ 1 / 2 < x.size by linarith),
            chargeOf_neg (show ¬ 1 / 2 < τ.ub j by linarith)]
          by_cases ht : t ≤ τ.b j
          · rw [ite_eq_right (show ¬ x.size ≤ t by linarith), ite_eq_right (show ¬ τ.ub j ≤ t by linarith)]
          · have : τ.ub j < t := by
              by_contra hc; exact hnt' ⟨not_le.1 ht, not_lt.1 hc⟩
            rw [ite_eq_left (show x.size ≤ t by linarith), ite_eq_left (show τ.ub j ≤ t by linarith)]
        · rcases v with ⟨c, bb⟩
          simp only at hk ha hr h23 ⊢
          simp only [cS_mk, cP_mk, hk, Kind.isS_pair, Kind.isP_pair, beq_self_eq_true]
          simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, one_mul,
            zero_mul, zero_add]
          have := (hcls a ha).2
          exact chargeOf_mono_pos hw1 (by linarith) (by rw [hr]; linarith)
      · rw [ite_eq_right hj]
        rcases v with ⟨c, bb⟩
        simp only at hj
        have h1 : c.kind.isS j = false := by cases hk : c.kind <;> simp_all
        have h2 : c.kind.isP j = false := by cases hk : c.kind <;> simp_all
        simp [h1, h2]
    have := list_sum_le hpt
    rw [list_sum_add] at this
    simp only [S, P, cenN_real]
    have e1 : (s.views.map (fun v => (cS j v : ℝ) * r₁)).sum =
        (s.views.map (fun v => (cS j v : ℝ))).sum * r₁ := by
      rw [mul_comm, ← list_sum_mul]; exact list_sum_congr (fun _ _ => by ring)
    have e2 : (s.views.map (fun v => (cP j v : ℝ) * r₂)).sum =
        (s.views.map (fun v => (cP j v : ℝ))).sum * r₂ := by
      rw [mul_comm, ← list_sum_mul]; exact list_sum_congr (fun _ _ => by ring)
    linarith
  have hW : (s.views.map (fun v => if v.1.kind.isL j then contW τ t rp v.1 else 0)).sum =
      τ.zL t rp.w j * N := by
    simp only [N, cenN_real]
    rw [← list_sum_mul]
    apply list_sum_congr
    intro v hv
    by_cases hj : v.1.kind.isL j = true
    · obtain ⟨hj2, hjL, hcls, -⟩ := large_fact h hv hj
      rw [ite_eq_left hj]
      rcases v with ⟨c, bb⟩
      simp only at hj hcls ⊢
      simp only [cN_mk, ite_eq_left hj]
      unfold contW
      rw [weightOf_const (c := τ.zL t rp.w j) (fun y hy0 => by
        rw [hτ.wt_large t rp hj2 hjL (hcls y hy0).1 (hcls y hy0).2, ite_eq_right hnt, ite_eq_right hna])]
      ring
    · rw [ite_eq_right hj]
      rcases v with ⟨c, bb⟩
      simp only at hj
      simp [cN_mk, hj]
  have hlc := h.acc.lc j
  have hdef := basic_large_deficit (hτ.d_pos j) (hτ.d_le j) (chargeOf_nonneg hw0 hw1)
    (chargeOf_le_one hw0 hw1) (chargeOf_nonneg hw0 hw1) (chargeOf_le_one hw0 hw1) hlc
    (r₁ := r₁) (r₂ := r₂)
  have hn : ((lcOf s j).n : ℝ) = S + P := nL_split h j
  have hP : ((lcOf s j).P : ℝ) = P := by
    simp only [lcOf, P]; exact_mod_cast h.acc.ctr.pL j
  have hN : ((lcOf s j).N : ℝ) = N := rfl
  rw [hn, hP, hN] at hdef
  rw [list_sum_congr (fun v _ => ite_sub_ite _ _ _), list_sum_sub, hW]
  unfold Table.zL
  nlinarith

theorem anchor_pool {τ : Table} (hτ : τ.WF) {s : State} (h : Reach τ s) (t : ℝ)
    (rp : RowParams) (hv : RowValid τ t rp) (ht0 : 0 < t) {j : ℕ} (ha : rp.anc = some j) :
    (s.views.map (fun v => if v.1.kind.isL j then chargeOf t rp.w v.1.res - contW τ t rp v.1
      else 0)).sum ≤ 6 := by
  obtain ⟨hj2, hjL, hy3, -, hbg, hgh⟩ := hv.anc j ha
  have hjM := le_trans hjL hτ.L_le
  set g := τ.ancG rp.y j
  set β := τ.ancB rp.y rp.w j
  have hnt : ¬ τ.IsThr t j := by
    rintro ⟨-, -, hbt, -⟩
    have := hτ.large_lo j hj2 hjL
    have := hv.ty; linarith
  have hgb1 : g - τ.b j < 1 := by
    have := hτ.ub_pos hjM; have := hτ.b_pos hjM; have := hv.ty
    simp only [g, Table.ancG]; linarith
  obtain ⟨hβ0, hβ⟩ := anchor_beta_range hv.w1 (by linarith) hgb1
  set S : ℝ := (cenN (cS j) s : ℝ)
  set P : ℝ := (cenN (cP j) s : ℝ)
  set N : ℝ := (cenN (cN j) s : ℝ)
  set cost : Cont × Bool → ℝ := fun v =>
    if v.1.kind.isP j = true ∧ ∃ y ∈ v.1.items, g < y.size then 1 else 0
  set NH : ℝ := (s.views.map (fun v => if v.1.kind.isL j then (cntAbove g v.1.items : ℝ)
    else 0)).sum
  set K : ℝ := (s.views.map cost).sum
  have hch : (s.views.map (fun v => if v.1.kind.isL j then chargeOf t rp.w v.1.res else 0)).sum ≤
      S + rp.w * P + (1 - rp.w) * K := by
    have hpt : ∀ v ∈ s.views, (if v.1.kind.isL j then chargeOf t rp.w v.1.res else 0) ≤
        (cS j v : ℝ) + rp.w * (cP j v : ℝ) + (1 - rp.w) * cost v := by
      intro v hv'
      by_cases hj : v.1.kind.isL j = true
      · obtain ⟨-, -, hcls, hcase⟩ := large_fact h hv' hj
        rw [ite_eq_left hj]
        rcases hcase with ⟨b, hk, -⟩ | ⟨b, hk, ⟨a, ha', hr⟩, h23⟩
        · rcases v with ⟨c, bb⟩
          simp only at hk ⊢
          simp only [cS_mk, cP_mk, hk, Kind.isS_single, Kind.isP_single, beq_self_eq_true, cost]
          simp [chargeOf_le_one hv.w0 hv.w1]
        · rcases v with ⟨c, bb⟩
          simp only at hk ha' hr h23 ⊢
          simp only [cS_mk, cP_mk, hk, Kind.isS_pair, Kind.isP_pair, beq_self_eq_true, cost]
          simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, true_and,
            zero_add, mul_one]
          by_cases hag : a.size ≤ g
          · rw [hr, anchor_small_charge hv.ty hag (by linarith)]
            split_ifs <;> nlinarith [hv.w1]
          · rw [ite_eq_left ⟨a, ha', not_le.1 hag⟩]
            have := chargeOf_le_one (t := t) (V := c.res) hv.w0 hv.w1
            linarith
      · rw [ite_eq_right hj]
        rcases v with ⟨c, bb⟩
        simp only at hj
        have h1 : c.kind.isS j = false := by cases hk : c.kind <;> simp_all
        have h2 : c.kind.isP j = false := by cases hk : c.kind <;> simp_all
        simp [h1, h2, cost]
    have := list_sum_le hpt
    rw [list_sum_add, list_sum_add, list_sum_mul, list_sum_mul] at this
    simp only [S, P, cenN_real]
    exact this
  have hKP : K ≤ P := by
    simp only [K, P, cenN_real]
    apply list_sum_le
    intro v _
    rcases v with ⟨c, bb⟩
    simp only [cost, cP_mk]
    split_ifs with h1
    · simp [h1.1]
    · positivity
  have hKN : K ≤ NH := by
    apply list_sum_le
    intro v _
    rcases v with ⟨c, bb⟩
    simp only [cost]
    split_ifs with h1 h2
    · obtain ⟨-, y, hy, hgy⟩ := h1
      exact_mod_cast cntAbove_pos hy hgy
    · exfalso; apply h2; rcases hk : c.kind <;> simp_all
    · positivity
    · rfl
  have hW : (s.views.map (fun v => if v.1.kind.isL j then contW τ t rp v.1 else 0)).sum =
      τ.zA rp.y rp.w j * N + β * NH := by
    simp only [N, NH, cenN_real]
    rw [← list_sum_mul, ← list_sum_mul, ← list_sum_add]
    apply list_sum_congr
    intro v hv'
    by_cases hj : v.1.kind.isL j = true
    · obtain ⟨hj2, hjL, hcls, -⟩ := large_fact h hv' hj
      rw [ite_eq_left hj, ite_eq_left hj]
      rcases v with ⟨c, bb⟩
      simp only at hj hcls ⊢
      simp only [cN_mk, ite_eq_left hj]
      unfold contW
      rw [weightOf_anchor (z := τ.zA rp.y rp.w j) (β := β) (g := g) (fun y hy0 => by
        rw [hτ.wt_large t rp hj2 hjL (hcls y hy0).1 (hcls y hy0).2, ite_eq_right hnt, ite_eq_left ha])]
    · rw [ite_eq_right hj, ite_eq_right hj]
      rcases v with ⟨c, bb⟩
      simp only at hj
      simp [cN_mk, hj]
  have hlc := h.acc.lc j
  obtain ⟨-, hPlo, -, -, hnN, -⟩ := hlc.consequences (hτ.d_pos j) (hτ.d_le j)
  have hn : ((lcOf s j).n : ℝ) = S + P := nL_split h j
  have hP : ((lcOf s j).P : ℝ) = P := by
    simp only [lcOf, P]; exact_mod_cast h.acc.ctr.pL j
  have hN : ((lcOf s j).N : ℝ) = N := rfl
  rw [hn, hP] at hPlo; rw [hn, hN] at hnN
  have hcov := anchor_cover (S := S) (P := P) (n := S + P) (N := N) (NH := NH) (hτ.d_pos j)
    (hτ.d_le j) (by ring) hPlo hnN hβ0 hβ hv.w0
  have hmin : (1 - rp.w) * K ≤ (1 - rp.w) * min P NH :=
    mul_le_mul_of_nonneg_left (le_min hKP hKN) (by linarith [hv.w1])
  rw [list_sum_congr (fun v _ => ite_sub_ite _ _ _), list_sum_sub, hW]
  have e1 : τ.zA rp.y rp.w j = (1 - τ.d j * ((1 - rp.w) * (g - τ.b j))) / (1 + τ.d j) := rfl
  have e2 : β = (1 - rp.w) * (g - τ.b j) := rfl
  rw [e1, e2]
  linarith

end C94
