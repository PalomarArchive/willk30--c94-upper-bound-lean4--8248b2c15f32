module

public import C94.Pools

/-!
# C94 — the per-run accounting inequality `A(I) ≤ W(I) + C(τ)` for the v4 machine

This discharges the hypothesis `hacc` (G1) of the former master theorem.

* `bin_ineq` : every bin of the final state satisfies
  `1 + earn(threshold container) ≤ Σ (charges of other containers + weights of the
  threshold-class container) + [has a threshold-class container]`.  Lone bins have charge one
  by separation; paired bins have charges summing to one; a bin holds at most one large
  container; a temporary singleton is big (separation), a regular singleton is matched with a
  positive partner (charge `≥ w`), a matched pair has a negative partner (charge `≥ 1 - w`).
* `thr_bound` : the threshold class satisfies `n - 14 ≤ Φ`, from the suffix argument
  (`suffix_xz`) on the concrete trace, the quota invariants at both instants
  (`suffix_counts`), `q ≤ 4` (`LCInv`) and `threshold_potential`.
* `v4_accounting` : summing all bins, then regrouping the remaining charges by pool
  (`pool_decomp`, `huge_pool`, `basic_pool`, `anchor_pool`, `small_pool`, `tiny_pool`) gives
  `A(I) ≤ Σ_{x∈I} wt(x) + C(τ)` for every separating threshold and every valid row.
-/

@[expose] public section

namespace C94

open Classical Finset

/-! ## The threshold class -/

lemma isThr_unique {τ : Table} (hτ : τ.WF) {t : ℝ} {j j' : ℕ} (h : τ.IsThr t j)
    (h' : τ.IsThr t j') : j = j' := by
  obtain ⟨h2, hL, hb, hu⟩ := h
  obtain ⟨h2', hL', hb', hu'⟩ := h'
  have hM := le_trans hL hτ.L_le; have hM' := le_trans hL' hτ.L_le
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have : τ.b (j' - 1) ≤ τ.b j := hτ.b_anti (by omega) (by omega)
    unfold Table.ub at hu'; linarith
  · have : τ.b (j - 1) ≤ τ.b j' := hτ.b_anti (by omega) (by omega)
    unfold Table.ub at hu; linarith

/-- The large class containing `t` (or `0` if there is none). -/
noncomputable def thrK (τ : Table) (t : ℝ) : ℕ :=
  if h : ∃ j, τ.IsThr t j then Nat.find h else 0

lemma thrK_spec {τ : Table} {t : ℝ} (h : ∃ j, τ.IsThr t j) : τ.IsThr t (thrK τ t) := by
  unfold thrK; rw [dite_eq_left h]; exact Nat.find_spec h

lemma thrK_none {τ : Table} {t : ℝ} (h : ¬ ∃ j, τ.IsThr t j) : thrK τ t = 0 := by
  unfold thrK; rw [dite_eq_right h]

/-- The threshold-class earnings of a view. -/
noncomputable def earn (k : ℕ) (t : ℝ) (rp : RowParams) (v : Cont × Bool) : ℝ :=
  rp.v * (cT k v : ℝ) + (rp.u + rp.w) * ((cS k v : ℝ) - (cT k v : ℝ)) + 2 * rp.u * (cP k v : ℝ) -
    rp.u * (cD k v : ℝ) + min (rp.v - rp.u) (1 - rp.w) * (cG k t v : ℝ)

/-- What a view contributes on the right-hand side: the weight of a threshold-class
container, the charge of any other container. -/
noncomputable def rhs (τ : Table) (k : ℕ) (t : ℝ) (rp : RowParams) (v : Cont × Bool) : ℝ :=
  if v.1.kind.isL k then contW τ t rp v.1 else chargeOf t rp.w v.1.res

/-- Items of the threshold class weigh `u` (at most `t`) or `v` (above `t`). -/
lemma thr_weight {τ : Table} (hτ : τ.WF) {t : ℝ} {rp : RowParams} (huv : rp.u ≤ rp.v) {k : ℕ}
    (hk : τ.IsThr t k) (l : List Item) (hcls : ∀ y ∈ l, τ.b k < y.size ∧ y.size ≤ τ.ub k) :
    rp.u * l.length + (if ∃ y ∈ l, t < y.size then rp.v - rp.u else 0) ≤
      weightOf (wt τ t rp) l := by
  induction l with
  | nil => simp [weightOf]
  | cons a l ih =>
    have ih' := ih (fun y hy => hcls y (by simp [hy]))
    have ha := hcls a (by simp)
    have hwa := hτ.wt_large t rp hk.1 hk.2.1 ha.1 ha.2
    rw [ite_eq_left hk] at hwa
    unfold weightOf at ih' ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [hwa]
    by_cases hat : a.size ≤ t
    · rw [ite_eq_left hat]
      have : (∃ y ∈ a :: l, t < y.size) ↔ ∃ y ∈ l, t < y.size := by
        constructor
        · rintro ⟨y, hy, hty⟩
          rcases List.mem_cons.1 hy with rfl | hy
          · exact absurd hty (not_lt.2 hat)
          · exact ⟨y, hy, hty⟩
        · rintro ⟨y, hy, hty⟩; exact ⟨y, by simp [hy], hty⟩
      rw [if_congr this rfl rfl]
      linarith
    · rw [ite_eq_right hat, ite_eq_left ⟨a, by simp, not_le.1 hat⟩]
      have : 0 ≤ (if ∃ y ∈ l, t < y.size then rp.v - rp.u else 0) := by
        split_ifs <;> linarith
      linarith

/-- Facts on large containers' reservations. -/
lemma large_res {τ : Table} (hτ : τ.WF) {s : State} (h : Reach τ s) {v : Cont × Bool}
    (hv : v ∈ s.views) {j : ℕ} (hj : v.1.kind.isL j = true) :
    (v.1.kind.isS j = true ∧ 1 / 3 < v.1.res ∧ v.1.res ≤ 1 / 2) ∨
    (v.1.kind.isP j = true ∧ 2 / 3 < v.1.res) := by
  obtain ⟨hj2, hjL, hcls, hcase⟩ := large_fact h hv hj
  rcases hcase with ⟨b, hk, x, hx, hr⟩ | ⟨b, hk, -, h23⟩
  · left
    obtain ⟨hxb, hxu⟩ := hcls x (by rw [hx]; simp)
    have := hτ.large_lo j hj2 hjL
    have := hτ.ub_le_half hj2 (le_trans hjL hτ.L_le)
    refine ⟨by simp [hk], by rw [hr]; linarith, by rw [hr]; linarith⟩
  · exact Or.inr ⟨by simp [hk], h23⟩

lemma isL_of_isS {j : ℕ} {k : Kind} (h : k.isS j = true) : k.isL j = true := by
  cases k <;> simp_all
lemma isL_of_isP {j : ℕ} {k : Kind} (h : k.isP j = true) : k.isL j = true := by
  cases k <;> simp_all

lemma earn_zero {k : ℕ} {t : ℝ} {rp : RowParams} {v : Cont × Bool} (h : v.1.kind.isL k = false) :
    earn k t rp v = 0 := by
  rcases v with ⟨c, b⟩
  simp only at h
  have h1 : c.kind.isT k = false := by cases hk : c.kind <;> simp_all
  have h2 : c.kind.isS k = false := by cases hk : c.kind <;> simp_all
  have h3 : c.kind.isP k = false := by cases hk : c.kind <;> simp_all
  have h4 : c.kind.isD k = false := by cases hk : c.kind <;> simp_all
  simp [earn, h1, h2, h3, h4]

/-- The final threshold and row facts used per bin. -/
structure FinalOK (τ : Table) (s : State) (t : ℝ) (rp : RowParams) : Prop where
  reach : Reach τ s
  sep : ∀ B ∈ s.bins, B.partner = none →
    (1 / 2 < B.main.res → 1 - B.main.res < t) ∧ (¬ 1 / 2 < B.main.res → t < B.main.res)
  valid : RowValid τ t rp

/-- Lower bound on the earnings side for a threshold-class container. -/
lemma earn_le {τ : Table} (hτ : τ.WF) {s : State} {t : ℝ} {rp : RowParams}
    (hF : FinalOK τ s t rp) {k : ℕ} (hk : τ.IsThr t k) {v : Cont × Bool} (hv : v ∈ s.views)
    (hj : v.1.kind.isL k = true) (other : ℝ)
    (hpos : 1 / 2 < v.1.res → v.2 = false → 1 - rp.w ≤ other)
    (hneg : ¬ 1 / 2 < v.1.res → v.2 = false → rp.w ≤ other) (h0 : 0 ≤ other)
    (hlone : v.2 = true → other = 0)
    (hbig : v.1.kind.isT k = true → t < v.1.res) :
    earn k t rp v ≤ contW τ t rp v.1 + other := by
  have hval := hF.valid
  obtain ⟨hj2, hjL, hcls, hcase⟩ := large_fact hF.reach hv hj
  have hvok := hF.reach.acc.vok v hv
  set pp := min (rp.v - rp.u) (1 - rp.w)
  have hpp1 : pp ≤ rp.v - rp.u := min_le_left _ _
  have hpp2 : pp ≤ 1 - rp.w := min_le_right _ _
  have hpp0 : 0 ≤ pp := le_min (by linarith [hval.uv]) (by linarith [hval.w1])
  have hW := thr_weight hτ hval.uv hk v.1.items hcls
  rcases hcase with ⟨b, hk', x, hx, hr⟩ | ⟨b, hk', -, h23⟩
  · -- singleton
    obtain ⟨hxb, hxu⟩ := hcls x (by rw [hx]; simp)
    have hres : ¬ 1 / 2 < v.1.res := by
      have := hτ.ub_le_half hj2 (le_trans hjL hτ.L_le); rw [hr]; linarith
    rcases v with ⟨c, l⟩
    simp only at hk' hx hr hres hW hbig hpos hneg hlone ⊢
    unfold contW
    rw [hx] at hW ⊢
    cases b with
    | true =>
      have hbt := hbig (by simp [hk'])
      simp only [earn, cT_mk, cS_mk, cP_mk, cD_mk, cG_mk, hk', Kind.isT_single, Kind.isS_single,
        Kind.isP_single, Kind.isD_single, beq_self_eq_true, Bool.and_true]
      have hwx := hτ.wt_large t rp hj2 hjL hxb hxu
      rw [ite_eq_left hk, ite_eq_right (by rw [← hr]; linarith)] at hwx
      simp [weightOf, hwx]; linarith
    | false =>
      have hl : l = false := by
        by_contra hc; simp at hc
        exact hvok.2 hc k hk' |>.elim
      simp only [earn, cT_mk, cS_mk, cP_mk, cD_mk, cG_mk, hk', Kind.isT_single, Kind.isS_single,
        Kind.isP_single, Kind.isD_single, beq_self_eq_true, Bool.and_false]
      have := hneg hres hl
      simp at hW ⊢
      split_ifs at hW <;> linarith [hval.uv]
  · -- pair
    have hX := hvok.1
    rcases v with ⟨c, l⟩
    simp only at hk' h23 hW hpos hneg hlone hX ⊢
    unfold ContX at hX; rw [hk'] at hX
    obtain ⟨-, -, hlen⟩ := hX
    simp only [earn, cT_mk, cS_mk, cP_mk, cD_mk, cG_mk, hk', Kind.isT_pair, Kind.isS_pair,
      Kind.isP_pair, Kind.isD_pair, beq_self_eq_true, Bool.true_and]
    unfold contW
    rw [hlen] at hW
    have hu0 := hval.u0
    cases l with
    | true =>
      have := hlone rfl
      cases b <;> simp at hW ⊢ <;> split_ifs at hW ⊢ <;> simp_all <;> nlinarith
    | false =>
      have := hpos (by linarith) rfl
      cases b <;> simp at hW ⊢ <;> split_ifs at hW <;> nlinarith

/-! ## Per-bin inequality -/

lemma no_two_large {τ : Table} (hτ : τ.WF) {s : State} (h : Reach τ s) {B : Bin}
    (hB : B ∈ s.bins) {p : Cont} (hp : B.partner = some p) {j j' : ℕ}
    (hm : B.main.kind.isL j = true) (hp' : p.kind.isL j' = true) : False := by
  obtain ⟨-, -, hpp⟩ := h.inv.ok B hB
  obtain ⟨-, hfit, hsign, -⟩ := hpp p hp
  have hvm : (B.main, false) ∈ s.views := by
    have := main_view_mem hB; simpa [hp] using this
  have hvp : (p, false) ∈ s.views := mem_views.2 ⟨B, hB, by simp [Bin.views, hp]⟩
  have h1 := large_res hτ h hvm hm
  have h2 := large_res hτ h hvp hp'
  simp only at h1 h2
  rcases h1 with ⟨-, a1, a2⟩ | ⟨-, a1⟩ <;> rcases h2 with ⟨-, b1, b2⟩ | ⟨-, b1⟩
  · have : ¬ 1 / 2 < B.main.res := by linarith
    have : ¬ 1 / 2 < p.res := by linarith
    tauto
  · linarith
  · linarith
  · have : 1 / 2 < B.main.res := by linarith
    have : 1 / 2 < p.res := by linarith
    tauto

lemma charge_neg_ge {t w V : ℝ} (hw0 : 0 ≤ w) (h : ¬ 1 / 2 < V) : 1 - w ≤ chargeOf t w V := by
  rw [chargeOf_neg h]; split_ifs <;> linarith
lemma charge_pos_ge {t w V : ℝ} (hw1 : w ≤ 1) (h : 1 / 2 < V) : w ≤ chargeOf t w V := by
  rw [chargeOf_pos h]; split_ifs <;> linarith

/-- **Per-bin inequality** at the final state. -/
theorem bin_ineq {τ : Table} (hτ : τ.WF) {s : State} {t : ℝ} {rp : RowParams}
    (hF : FinalOK τ s t rp) {k : ℕ} (hk : τ.IsThr t k ∨ ∀ v ∈ s.views, v.1.kind.isL k = false)
    {B : Bin} (hB : B ∈ s.bins) :
    1 + (B.views.map (earn k t rp)).sum ≤
      (B.views.map (rhs τ k t rp)).sum + (B.views.map (fun v => (cL k v : ℝ))).sum := by
  have hval := hF.valid
  have hw0 := hval.w0; have hw1 := hval.w1
  obtain ⟨hmok, -, hpp⟩ := hF.reach.inv.ok B hB
  have hthr : ∀ v ∈ s.views, v.1.kind.isL k = true → τ.IsThr t k := by
    intro v hv hj
    rcases hk with hk | hk
    · exact hk
    · rw [hk v hv] at hj; exact absurd hj (by simp)
  cases hpB : B.partner with
  | none =>
    have hv : (B.main, true) ∈ s.views := by have := main_view_mem hB; simpa [hpB] using this
    obtain ⟨hsp, hsn⟩ := hF.sep B hB hpB
    simp only [Bin.views, hpB, Option.isNone_none, Option.toList_none, List.map_nil,
      List.map_cons, List.sum_cons, List.sum_nil, add_zero]
    by_cases hj : B.main.kind.isL k = true
    · have hk' := hthr _ hv hj
      have := earn_le hτ hF hk' hv hj 0 (fun _ h => absurd h (by simp))
        (fun _ h => absurd h (by simp)) le_rfl (fun _ => rfl) (fun ht => by
          have hne : ¬ 1 / 2 < B.main.res := by
            have := large_res hτ hF.reach hv hj
            rcases this with ⟨-, -, h2⟩ | ⟨h1, -⟩
            · simp only at h2; linarith
            · rcases hk2 : B.main.kind <;> simp_all
          exact hsn hne)
      simp only [rhs, cL_mk, hj, ite_true, Bool.toNat_true, Nat.cast_one] at this ⊢
      linarith
    · have hj' : B.main.kind.isL k = false := by simpa using hj
      rw [earn_zero (v := (B.main, true)) hj']
      simp only [rhs, cL_mk, hj', Bool.toNat_false, Nat.cast_zero]
      simp only [Bool.false_eq_true, ite_false]
      by_cases hpos : 1 / 2 < B.main.res
      · rw [chargeOf_lonePos hpos (hsp hpos)]
      · rw [chargeOf_loneNeg hpos (hsn hpos)]
  | some p =>
    obtain ⟨-, hfit, hsign, hpnt, hmnt⟩ := hpp p hpB
    have hvm : (B.main, false) ∈ s.views := by have := main_view_mem hB; simpa [hpB] using this
    have hvp : (p, false) ∈ s.views := mem_views.2 ⟨B, hB, by simp [Bin.views, hpB]⟩
    simp only [Bin.views, hpB, Option.isNone_some, Option.toList_some, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hch0 := fun V => chargeOf_nonneg (t := t) (V := V) hw0 hw1
    by_cases hjm : B.main.kind.isL k = true
    · have hjp : p.kind.isL k = false := by
        by_contra hc; exact no_two_large hτ hF.reach hB hpB hjm (by simpa using hc)
      have hk' := hthr _ hvm hjm
      have := earn_le hτ hF hk' hvm hjm (chargeOf t rp.w p.res)
        (fun hpos _ => charge_neg_ge hw0 (hsign.1 hpos))
        (fun hneg _ => charge_pos_ge hw1 (by by_contra hc; exact hneg (hsign.2 hc)))
        (hch0 _) (fun h => absurd h (by simp))
        (fun ht => absurd ((isTemp_iff _).2 ⟨k, ht⟩) hmnt)
      rw [earn_zero (v := (p, false)) hjp]
      simp only [rhs, cL_mk, hjm, hjp, ite_true, Bool.toNat_true, Bool.toNat_false, Nat.cast_one,
        Nat.cast_zero, Bool.false_eq_true, ite_false] at this ⊢
      linarith
    · have hjm' : B.main.kind.isL k = false := by simpa using hjm
      rw [earn_zero (v := (B.main, false)) hjm']
      by_cases hjp : p.kind.isL k = true
      · have hk' := hthr _ hvp hjp
        have := earn_le hτ hF hk' hvp hjp (chargeOf t rp.w B.main.res)
          (fun hpos _ => charge_neg_ge hw0 (fun hc => (hsign.1 hc) hpos))
          (fun hneg _ => charge_pos_ge hw1 (hsign.2 hneg))
          (hch0 _) (fun h => absurd h (by simp))
          (fun ht => absurd ((isTemp_iff _).2 ⟨k, ht⟩) hpnt)
        simp only [rhs, cL_mk, hjm', hjp, ite_true, Bool.toNat_true, Bool.toNat_false, Nat.cast_one,
          Nat.cast_zero, Bool.false_eq_true, ite_false] at this ⊢
        linarith
      · have hjp' : p.kind.isL k = false := by simpa using hjp
        rw [earn_zero (v := (p, false)) hjp']
        simp only [rhs, cL_mk, hjm', hjp', Bool.toNat_false, Nat.cast_zero, Bool.false_eq_true,
          ite_false]
        by_cases hpos : 1 / 2 < B.main.res
        · have := pair_charge_ge_one (t := t) hw0 hw1 hpos (hsign.1 hpos) hfit; linarith
        · have hpp' : 1 / 2 < p.res := by by_contra hc; exact hpos (hsign.2 hc)
          have := pair_charge_ge_one (t := t) hw0 hw1 hpp' hpos (by linarith); linarith

/-! ## The threshold class on the trace -/

lemma placeD_nL {τ : Table} {s s₁ : State} {c : Cont} (hp : PlaceD τ s c s₁) : s₁.nL = s.nL := by
  cases hp <;> rfl

lemma nL_le_step {τ : Table} (hτ : τ.WF) (s : State) (x : Item) (j : ℕ) :
    s.nL j ≤ (step τ s x).nL j := by
  have hd := stepD_dispatch hτ s x
  simp only [step_nL]
  generalize dispatch τ s x = s' at hd ⊢
  cases hd with
  | smallNew j' hnone hj s₁ hp => simp [placeD_nL hp]
  | tinyNew k' hnone hx s₁ hp => simp [placeD_nL hp]
  | _ =>
    first
    | (simp [Function.update_apply]; done)
    | (simp [Function.update_apply]; split_ifs <;> subst_vars <;> omega)

lemma nL_le_run (τ : Table) (hτ : τ.WF) (I : List Item) (i j : ℕ) :
    ((v4 τ hτ).run (I.take i)).nL j ≤ ((v4 τ hτ).run I).nL j := by
  have hsplit : (v4 τ hτ).run I = (I.drop i).foldl (step τ) ((v4 τ hτ).run (I.take i)) := by
    conv_lhs => rw [← List.take_append_drop i I]
    unfold OnlineAlg.run; rw [List.foldl_append]; rfl
  rw [hsplit]
  generalize ((v4 τ hτ).run (I.take i) : State) = s₀
  generalize I.drop i = L
  induction L generalizing s₀ with
  | nil => exact le_rfl
  | cons x L ih => exact le_trans (nL_le_step hτ s₀ x j) (ih _)

lemma earn_sum (k : ℕ) (t : ℝ) (rp : RowParams) (l : List (Cont × Bool)) :
    (l.map (earn k t rp)).sum =
      rp.v * (l.map (fun v => (cT k v : ℝ))).sum +
      (rp.u + rp.w) * ((l.map (fun v => (cS k v : ℝ))).sum - (l.map (fun v => (cT k v : ℝ))).sum) +
      2 * rp.u * (l.map (fun v => (cP k v : ℝ))).sum - rp.u * (l.map (fun v => (cD k v : ℝ))).sum +
      min (rp.v - rp.u) (1 - rp.w) * (l.map (fun v => (cG k t v : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, earn]; ring

lemma earn_sum_cen (k : ℕ) (t : ℝ) (rp : RowParams) (s : State) :
    (s.views.map (earn k t rp)).sum =
      rp.v * (cenN (cT k) s : ℝ) + (rp.u + rp.w) * ((cenN (cS k) s : ℝ) - (cenN (cT k) s : ℝ)) +
      2 * rp.u * (cenN (cP k) s : ℝ) - rp.u * (cenN (cD k) s : ℝ) +
      min (rp.v - rp.u) (1 - rp.w) * (cenN (cG k t) s : ℝ) := by
  simp only [cenN_real]; exact earn_sum k t rp s.views

lemma cenN_congr {φ ψ : Cont × Bool → ℕ} {s : State} (h : ∀ v ∈ s.views, φ v = ψ v) :
    cenN φ s = cenN ψ s := by
  unfold cenN; rw [List.map_congr_left h]

/-- **The threshold class: `Φ ≥ n - 14` on the concrete trace.** -/
theorem thr_bound (τ : Table) (hτ : τ.WF) (I : List Item) {t : ℝ} {rp : RowParams}
    (hF : FinalOK τ ((v4 τ hτ).run I) t rp) {k : ℕ} (hk : τ.IsThr t k) :
    (cenN (cL k) ((v4 τ hτ).run I) : ℝ) - 14 ≤
      (((v4 τ hτ).run I).views.map (earn k t rp)).sum := by
  set s : State := (v4 τ hτ).run I with hs
  have hval := hF.valid
  obtain ⟨i₀, hi₀, hnb, hxz⟩ := suffix_xz τ hτ I k t
  set s₀ : State := (v4 τ hτ).run (I.take i₀) with hs₀
  have hR₀ := v4_reach τ hτ (I.take i₀)
  have hR := hF.reach
  -- no big temporary singleton at s₀
  have hBT₀ : cenN (cBT k t) s₀ = 0 := by
    apply cenN_eq_zero
    rintro ⟨c, b⟩ hv
    simp only [cBT_mk]
    split_ifs with h1
    · exact absurd ⟨(c, b), hv, h1⟩ hnb
    · rfl
  -- every final temporary singleton is big
  have hBT : cenN (cBT k t) s = cenN (cT k) s := by
    apply cenN_congr
    rintro ⟨c, b⟩ hv
    simp only [cBT_mk, cT_mk]
    by_cases ht : c.kind.isT k = true
    · obtain ⟨B, hB, hl, hm, -⟩ := views_temp hR.inv hv ((isTemp_iff c).2 ⟨k, ht⟩)
      have hneg : ¬ 1 / 2 < c.res := by
        have hL : c.kind.isL k = true := by cases hk2 : c.kind <;> simp_all
        rcases large_res hτ hR hv hL with ⟨-, -, h2⟩ | ⟨h1, -⟩
        · simp only at h2; linarith
        · simp only at h1; cases hk2 : c.kind <;> simp_all
      have := (hF.sep B hB hl).2 (by rw [hm]; exact hneg)
      rw [hm] at this
      rw [ite_eq_left ⟨ht, this⟩, ht]; rfl
    · have ht' : c.kind.isT k = false := by simpa using ht
      rw [ite_eq_right (fun h => ht h.1), ht']; rfl
  -- counts
  set S : ℝ := (cenN (cS k) s : ℝ)
  set m : ℝ := (cenN (cT k) s : ℝ)
  set P : ℝ := (cenN (cP k) s : ℝ)
  set q : ℝ := (cenN (cD k) s : ℝ)
  set K : ℝ := (cenN (cG k t) s : ℝ)
  set S₀ : ℝ := (cenN (cS k) s₀ : ℝ)
  set P₀ : ℝ := (cenN (cP k) s₀ : ℝ)
  have hn : (s.nL k : ℝ) = S + P := nL_split hR k
  have hn₀ : (s₀.nL k : ℝ) = S₀ + P₀ := nL_split hR₀ k
  have hPc : (s.pL k : ℝ) = P := by simp only [P]; exact_mod_cast hR.acc.ctr.pL k
  have hPc₀ : (s₀.pL k : ℝ) = P₀ := by simp only [P₀]; exact_mod_cast hR₀.acc.ctr.pL k
  obtain ⟨hPlo, hPhi, -, -⟩ := v4_large_quota τ hτ I k
  obtain ⟨-, hPhi₀, -, -⟩ := v4_large_quota τ hτ (I.take i₀) k
  rw [hPc, hn] at hPlo hPhi
  rw [hPc₀, hn₀] at hPhi₀
  have hmono : (s₀.nL k : ℝ) ≤ s.nL k := by exact_mod_cast nL_le_run τ hτ I i₀ k
  rw [hn, hn₀] at hmono
  have hq4 : q ≤ 4 := by
    have := ((hR.acc.lc k).consequences (hτ.d_pos k) (hτ.d_le k)).2.2.2.2.2
    simp only [q]; exact_mod_cast this
  -- suffix inequalities
  obtain ⟨hX, hZ⟩ := hxz
  rw [← hs] at hX hZ
  rw [hBT, hBT₀] at hX
  have hX' : S₀ + m ≤ S := by
    simp only [S₀, m, S]; exact_mod_cast (by omega : cenN (cS k) s₀ + cenN (cT k) s ≤ cenN (cS k) s)
  have hZ' : P - P₀ ≤ K := by
    have : cenN (cP k) s ≤ cenN (cP k) s₀ + cenN (cG k t) s := by omega
    simp only [P, P₀, K]
    have h' : ((cenN (cP k) s : ℕ) : ℝ) ≤ (cenN (cP k) s₀ : ℝ) + (cenN (cG k t) s : ℝ) := by
      exact_mod_cast this
    linarith
  set d := τ.d k
  have hsc := suffix_counts (d := d) (n₀ := S₀ + P₀) (P₀ := P₀) (n := S + P) (P := P) hPhi₀ hPlo
  obtain ⟨hd1, hd2, hd3⟩ := hval.dual k hk
  rw [earn_sum_cen k t rp s]
  have hu0 := hval.u0
  have hpot := threshold_potential (u := rp.u) (v := rp.v) (w := rp.w) (d := d) (n := S + P)
    (P := P) (S := S) (m := m) (K := K) (z := (S + P) - (S₀ + P₀))
    (Φ := rp.v * m + (rp.u + rp.w) * (S - m) + 2 * rp.u * P - rp.u * q +
      min (rp.v - rp.u) (1 - rp.w) * K)
    hval.uv hval.v1 hval.w0 hval.w1 hd1 hd2 hd3 (by ring) hPlo hPhi (by linarith)
    (by have : (0 : ℝ) ≤ S₀ + P₀ := by positivity
        linarith) (by positivity) (by linarith [hsc.1]) (by positivity) (by linarith [hsc.2])
    (by nlinarith)
  have hcL : (cenN (cL k) s : ℝ) = S + P := by rw [← hR.acc.ctr.nL k]; exact hn
  rw [hcL]; linarith

/-! ## Assembly -/

lemma sum_bins_views (f : Cont × Bool → ℝ) (bins : List Bin) :
    ((bins.flatMap Bin.views).map f).sum = (bins.map (fun B => (B.views.map f).sum)).sum := by
  induction bins with
  | nil => simp
  | cons B bins ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons]

lemma isL_unique {j j' : ℕ} {k : Kind} (h : k.isL j = true) (h' : k.isL j' = true) : j = j' := by
  cases k <;> simp_all

lemma cost_eq (τ : Table) (hτ : τ.WF) (I : List Item) :
    ((v4 τ hτ).cost I : ℝ) = (((v4 τ hτ).run I).bins.length : ℝ) := by
  unfold OnlineAlg.cost OnlineAlg.packing; change ((State.pack _).length : ℝ) = _
  simp [State.pack]

/-- **Per-run accounting for the v4 machine (G1 discharged).**  For every well-formed table
with `B ≥ 1/2`, every finite input `I`, every threshold `t ∈ (0,1/2)` separating the final lone
bins, and every valid row `rp` at `t`:
`A(I) ≤ Σ_{x ∈ I} wt(x) + C(τ)`. -/
theorem v4_accounting (τ : Table) (hτ : τ.WF) (hB : 1 / 2 ≤ τ.tinyB) (I : List Item) (t : ℝ)
    (ht0 : 0 < t)
    (hsep : ∀ B ∈ ((v4 τ hτ).run I).bins, B.partner = none →
      (1 / 2 < B.main.res → 1 - B.main.res < t) ∧ (¬ 1 / 2 < B.main.res → t < B.main.res))
    (rp : RowParams) (hv : RowValid τ t rp) :
    ((v4 τ hτ).cost I : ℝ) ≤ weightOf (wt τ t rp) I + τ.Cconst := by
  set s : State := (v4 τ hτ).run I with hs
  have hR : Reach τ s := v4_reach τ hτ I
  have hF : FinalOK τ s t rp := ⟨hR, hsep, hv⟩
  set k := thrK τ t
  have hk : τ.IsThr t k ∨ ∀ v ∈ s.views, v.1.kind.isL k = false := by
    by_cases hex : ∃ j, τ.IsThr t j
    · exact Or.inl (thrK_spec hex)
    · right
      intro v hv' 
      have hk0 : k = 0 := thrK_none hex
      by_contra hc
      have := (large_fact hR hv' (by simpa using hc)).1
      omega
  -- sum of the per-bin inequalities
  have hbins := list_sum_le (l := s.bins) (fun B hB' => bin_ineq hτ hF hk hB')
  rw [list_sum_add, list_sum_add] at hbins
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] at hbins
  have e1 := sum_bins_views (earn k t rp) s.bins
  have e2 := sum_bins_views (rhs τ k t rp) s.bins
  have e3 := sum_bins_views (fun v => (cL k v : ℝ)) s.bins
  rw [← e1, ← e2, ← e3] at hbins
  change (s.bins.length : ℝ) + (s.views.map (earn k t rp)).sum ≤
    (s.views.map (rhs τ k t rp)).sum + (s.views.map (fun v => (cL k v : ℝ))).sum at hbins
  -- the threshold class
  have hthr : (s.views.map (fun v => (cL k v : ℝ))).sum - 14 ≤ (s.views.map (earn k t rp)).sum := by
    rcases hk with hk | hk
    · have := thr_bound τ hτ I hF hk
      have e : (cenN (cL k) s : ℝ) = (s.views.map (fun v => (cL k v : ℝ))).sum := cenN_real _ _
      rw [← e]; exact this
    · have h1 : (s.views.map (fun v => (cL k v : ℝ))).sum = 0 := by
        rw [list_sum_congr (g := fun _ => (0 : ℝ))]; · simp
        rintro ⟨c, b⟩ hv'; simp [cL_mk, hk _ hv']
      have h2 : (s.views.map (earn k t rp)).sum = 0 := by
        rw [list_sum_congr (g := fun _ => (0 : ℝ))]; · simp
        intro v hv'; exact earn_zero (hk v hv')
      linarith
  -- regroup the right-hand side
  set g : Cont × Bool → ℝ := fun v =>
    if v.1.kind.isL k then 0 else chargeOf t rp.w v.1.res - contW τ t rp v.1
  have hrhs : (s.views.map (rhs τ k t rp)).sum =
      (s.views.map (fun v => contW τ t rp v.1)).sum + (s.views.map g).sum := by
    rw [← list_sum_add]
    apply list_sum_congr
    intro v _
    simp only [rhs, g]; split_ifs <;> ring
  have hW := weight_views τ hτ t rp I
  rw [← hs] at hW
  have hg : (s.views.map g).sum ≤ τ.Cconst - 14 := by
    rw [pool_decomp hR g]
    -- huge pool
    have hH : (s.views.map (fun v => if v.1.kind.isH then g v else 0)).sum = 0 := by
      refine Eq.trans ?_ (huge_pool hR t rp)
      apply list_sum_congr
      rintro ⟨c, b⟩ _
      by_cases h1 : c.kind.isH = true
      · have h2 : c.kind.isL k = false := by cases hkd : c.kind <;> simp_all
        simp [g, h1, h2]
      · simp [h1]
    -- large classes
    have hL : ∀ j ∈ Icc 2 τ.L,
        (s.views.map (fun v => if v.1.kind.isL j then g v else 0)).sum ≤ 6 := by
      intro j hj
      by_cases hjk : j = k
      · subst hjk
        rw [list_sum_congr (g := fun _ => (0 : ℝ))]; · simp
        intro v _; simp only [g]; split_ifs <;> rfl
      · have hnt : ¬ τ.IsThr t j := by
          intro hj'
          rcases hk with hk | -
          · exact hjk (isThr_unique hτ hj' hk)
          · exact hjk (by
              have hex : ∃ j, τ.IsThr t j := ⟨j, hj'⟩
              exact isThr_unique hτ hj' (thrK_spec hex))
        have hcongr : (s.views.map (fun v => if v.1.kind.isL j then g v else 0)).sum =
            (s.views.map (fun v => if v.1.kind.isL j then chargeOf t rp.w v.1.res -
              contW τ t rp v.1 else 0)).sum := by
          apply list_sum_congr
          intro v _
          simp only [g]
          by_cases h1 : v.1.kind.isL j = true
          · have h2 : v.1.kind.isL k = false := by
              by_contra hc; exact hjk (isL_unique h1 (by simpa using hc))
            simp [h1, h2]
          · simp [h1]
        rw [hcongr]
        by_cases ha : rp.anc = some j
        · exact anchor_pool hτ hR t rp hv ht0 ha
        · exact basic_pool hτ hR t rp hv.w0 hv.w1 hnt ha
    -- small classes
    have hS : ∀ j ∈ Ioc τ.L τ.M,
        (s.views.map (fun v => if v.1.kind.isSmJ j then g v else 0)).sum ≤ τ.Lsmall j := by
      intro j hj
      obtain ⟨hjL, hjM⟩ := mem_Ioc.1 hj
      refine le_trans (le_of_eq ?_) (small_pool hτ hR t rp hv.w0 hv.w1 hjL hjM)
      apply list_sum_congr
      rintro ⟨c, b⟩ _
      by_cases h1 : c.kind.isSmJ j = true
      · have h2 : c.kind.isL k = false := by cases hkd : c.kind <;> simp_all
        simp [g, h1, h2]
      · simp [h1]
    -- tiny bands
    have hT : ∀ k' ∈ Icc 1 τ.nb,
        (s.views.map (fun v => if v.1.kind.isTiK k' then g v else 0)).sum ≤
          3 * τ.ttypes.card := by
      intro k' hk'
      obtain ⟨hk1, hkn⟩ := mem_Icc.1 hk'
      refine le_trans (le_of_eq ?_) (tiny_pool hτ hB hR t rp hv.w0 hv.w1 hv.f1 hk1 hkn)
      apply list_sum_congr
      rintro ⟨c, b⟩ _
      by_cases h1 : c.kind.isTiK k' = true
      · have h2 : c.kind.isL k = false := by cases hkd : c.kind <;> simp_all
        simp [g, h1, h2]
      · simp [h1]
    have hL' := Finset.sum_le_sum hL
    have hS' := Finset.sum_le_sum hS
    have hT' := Finset.sum_le_sum hT
    simp only [Finset.sum_const, nsmul_eq_mul] at hL' hT'
    rw [Nat.card_Icc, show τ.nb + 1 - 1 = τ.nb by omega] at hT'
    rw [hH]
    unfold Table.Cconst
    linarith
  rw [cost_eq τ hτ I, ← hs, hW]
  linarith

/-- Existence form: for every input and every finite endpoint set `E` there is a separating
threshold `t ∉ E` in `(0, 1/2)` such that every valid row at `t` covers the run. -/
theorem v4_accounting_exists (τ : Table) (hτ : τ.WF) (hB : 1 / 2 ≤ τ.tinyB) (I : List Item)
    (E : Finset ℝ) :
    ∃ t, t ∉ E ∧ 0 < t ∧ t < 1 / 2 ∧ ∀ rp, RowValid τ t rp →
      ((v4 τ hτ).cost I : ℝ) ≤ weightOf (wt τ t rp) I + τ.Cconst := by
  obtain ⟨t, htE, ht0, ht1, hsep⟩ := v4_threshold τ hτ I E
  exact ⟨t, htE, ht0, ht1, fun rp hv => v4_accounting τ hτ hB I t ht0 hsep rp hv⟩

end C94
