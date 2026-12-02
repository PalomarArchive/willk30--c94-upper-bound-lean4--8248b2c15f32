module

public import C94.Feasibility

/-!
# C94 — a separating threshold (PROOF.md § "A separating threshold")

* `sep_step` : on the concrete v4 machine, *every lone positive and every lone negative bin
  have total reservation strictly greater than one* is an inductive invariant: lone bins are
  created or re-signed only after the rules searched every compatible opposite-sign lone bin,
  and a matched container never becomes lone again.
* `exists_separating_threshold` : for any finite sets of lone-positive and lone-negative
  reservations that are pairwise separated, and any finite set `E` of endpoints to avoid,
  there is `t ∉ E` with `max(0, 1 - V) < t < min(1/2, W)`.
* `v4_threshold` : at termination of the v4 run on any input, such a `t` exists.
* `v4_cost_le_charge` : at termination, for every such `t` and every `w ∈ [0,1]`, the number
  of bins is at most the total container charge (lone containers have charge one; a paired
  bin's charges sum to at least one).
-/

@[expose] public section

namespace C94

open Classical

/-! ## Abstract threshold existence -/

lemma foldr_max_spec (l : List ℝ) (a : ℝ) :
    a ≤ l.foldr max a ∧ (∀ x ∈ l, x ≤ l.foldr max a) ∧ (l.foldr max a = a ∨ l.foldr max a ∈ l) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨le_trans h1 (le_max_right _ _), ⟨le_max_left _ _, fun x hx => le_trans (h2 x hx)
      (le_max_right _ _)⟩, ?_⟩
    rcases le_total y (l.foldr max a) with h | h
    · rw [max_eq_right h]; rcases h3 with h3 | h3
      · left; exact h3
      · right; right; exact h3
    · rw [max_eq_left h]; right; left; rfl

lemma foldr_min_spec (l : List ℝ) (a : ℝ) :
    l.foldr min a ≤ a ∧ (∀ x ∈ l, l.foldr min a ≤ x) ∧ (l.foldr min a = a ∨ l.foldr min a ∈ l) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨le_trans (min_le_right _ _) h1, ⟨min_le_left _ _, fun x hx => le_trans
      (min_le_right _ _) (h2 x hx)⟩, ?_⟩
    rcases le_total y (l.foldr min a) with h | h
    · rw [min_eq_left h]; right; left; rfl
    · rw [min_eq_right h]; rcases h3 with h3 | h3
      · left; exact h3
      · right; right; exact h3

/-- **Separating threshold.**  If every lone positive reservation `V ∈ (1/2, 1]` and every
lone negative reservation `W ∈ (0, 1/2]` satisfy `V + W > 1`, then for every finite set `E`
there is `t ∉ E` with `0 < t < 1/2`, `1 - V < t` for all `V` and `t < W` for all `W`
(also when one sign is absent). -/
theorem exists_separating_threshold (pos neg : List ℝ) (E : Finset ℝ)
    (hpos : ∀ V ∈ pos, 1 / 2 < V) (hneg : ∀ W ∈ neg, 0 < W)
    (hsep : ∀ V ∈ pos, ∀ W ∈ neg, 1 < V + W) :
    ∃ t, t ∉ E ∧ 0 < t ∧ t < 1 / 2 ∧ (∀ V ∈ pos, 1 - V < t) ∧ (∀ W ∈ neg, t < W) := by
  obtain ⟨hlo0, hlo, hlomem⟩ := foldr_max_spec (pos.map (fun V => 1 - V)) 0
  obtain ⟨hhi0, hhi, hhimem⟩ := foldr_min_spec neg (1 / 2)
  set lo := (pos.map (fun V => 1 - V)).foldr max 0
  set hi := neg.foldr min (1 / 2)
  have hlt : lo < hi := by
    rcases hlomem with h1 | h1 <;> rcases hhimem with h2 | h2
    · rw [h1, h2]; norm_num
    · rw [h1]; exact hneg _ h2
    · obtain ⟨V, hV, hVe⟩ := List.mem_map.1 h1
      rw [h2, ← hVe]; linarith [hpos V hV]
    · obtain ⟨V, hV, hVe⟩ := List.mem_map.1 h1
      rw [← hVe]; linarith [hsep V hV _ h2]
  obtain ⟨t, htI, htE⟩ := (Set.Ioo_infinite hlt).exists_notMem_finset E
  refine ⟨t, htE, lt_of_le_of_lt hlo0 htI.1, lt_of_lt_of_le htI.2 hhi0, ?_, ?_⟩
  · intro V hV
    exact lt_of_le_of_lt (hlo _ (List.mem_map_of_mem hV)) htI.1
  · intro W hW
    exact lt_of_lt_of_le htI.2 (hhi W hW)

/-! ## The separation invariant on the v4 machine -/

/-- Every lone positive and every lone negative bin have total reservation `> 1`. -/
def SepInv (s : State) : Prop :=
  ∀ B₁ ∈ s.bins, ∀ B₂ ∈ s.bins, B₁.partner = none → B₂.partner = none →
    1 / 2 < B₁.main.res → ¬ 1 / 2 < B₂.main.res → 1 < B₁.main.res + B₂.main.res

lemma SepInv.of_bins {s s' : State} (h : SepInv s) (hb : s'.bins = s.bins) : SepInv s' := by
  unfold SepInv at *; rw [hb]; exact h

lemma mem_modBin {τ : Table} {s : State} (h : Inv τ s) {B : Bin} (hB : B ∈ s.bins)
    (f : Bin → Bin) {B' : Bin} (hB' : B' ∈ (s.modBin B.id f).bins) :
    B' = f B ∨ (B' ∈ s.bins ∧ B'.id ≠ B.id) := by
  obtain ⟨pre, post, hsplit, hmod, hne⟩ := split_of_mem h.nodup hB f
  rw [hmod] at hB'
  rcases List.mem_append.1 hB' with h' | h'
  · exact Or.inr ⟨by rw [hsplit]; simp [h'], hne B' (List.mem_append_left _ h')⟩
  · rcases List.mem_cons.1 h' with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr ⟨by rw [hsplit]; simp [h'], hne B' (List.mem_append_right _ h')⟩

/-- Modifying one bin preserves separation if the new bin, when lone, is separated from every
other lone bin of opposite sign. -/
theorem sep_mod {τ : Table} {s : State} (h : Inv τ s) (hs : SepInv s) {B : Bin}
    (hB : B ∈ s.bins) (f : Bin → Bin)
    (hP : (f B).partner = none → 1 / 2 < (f B).main.res → ∀ B₂ ∈ s.bins, B₂.id ≠ B.id →
      B₂.partner = none → ¬ 1 / 2 < B₂.main.res → 1 < (f B).main.res + B₂.main.res)
    (hN : (f B).partner = none → ¬ 1 / 2 < (f B).main.res → ∀ B₁ ∈ s.bins, B₁.id ≠ B.id →
      B₁.partner = none → 1 / 2 < B₁.main.res → 1 < B₁.main.res + (f B).main.res) :
    SepInv (s.modBin B.id f) := by
  intro B₁ hB₁ B₂ hB₂ hl₁ hl₂ hp hn
  rcases mem_modBin h hB f hB₁ with rfl | ⟨hB₁', hne₁⟩ <;>
    rcases mem_modBin h hB f hB₂ with h2 | ⟨hB₂', hne₂⟩
  · rw [h2] at hn; exact absurd hp hn
  · exact hP hl₁ hp B₂ hB₂' hne₂ hl₂ hn
  · subst h2; exact hN hl₂ hn B₁ hB₁' hne₁ hl₁ hp
  · exact hs B₁ hB₁' B₂ hB₂' hl₁ hl₂ hp hn

/-- A modification that makes the bin non-lone preserves separation. -/
theorem sep_mod_nonlone {τ : Table} {s : State} (h : Inv τ s) (hs : SepInv s) {B : Bin}
    (hB : B ∈ s.bins) (f : Bin → Bin) (hnl : (f B).partner ≠ none) :
    SepInv (s.modBin B.id f) :=
  sep_mod h hs hB f (fun h' => absurd h' hnl) (fun h' => absurd h' hnl)

/-- A modification keeping loneness and the main reservation preserves separation. -/
theorem sep_mod_same {τ : Table} {s : State} (h : Inv τ s) (hs : SepInv s) {B : Bin}
    (hB : B ∈ s.bins) (f : Bin → Bin) (hl : (f B).partner = none → B.partner = none)
    (hr : (f B).main.res = B.main.res) : SepInv (s.modBin B.id f) := by
  apply sep_mod h hs hB f
  · intro hl' hp B₂ hB₂ _ hl₂ hn
    rw [hr] at hp ⊢; exact hs B hB B₂ hB₂ (hl hl') hl₂ hp hn
  · intro hl' hn B₁ hB₁ _ hl₁ hp
    rw [hr] at hn ⊢; exact hs B₁ hB₁ B hB hl₁ (hl hl') hp hn

/-- Opening a bin after every compatible opposite-sign lone bin was found not to fit. -/
theorem sep_open {s : State} (hs : SepInv s) {c : Cont}
    (hP : 1 / 2 < c.res → ∀ B₂ ∈ s.bins, B₂.partner = none → ¬ 1 / 2 < B₂.main.res →
      1 < c.res + B₂.main.res)
    (hN : ¬ 1 / 2 < c.res → ∀ B₁ ∈ s.bins, B₁.partner = none → 1 / 2 < B₁.main.res →
      1 < B₁.main.res + c.res) : SepInv (s.openBin c) := by
  intro B₁ hB₁ B₂ hB₂ hl₁ hl₂ hp hn
  unfold State.openBin at hB₁ hB₂
  rcases List.mem_append.1 hB₁ with h1 | h1 <;> rcases List.mem_append.1 hB₂ with h2 | h2
  · exact hs B₁ h1 B₂ h2 hl₁ hl₂ hp hn
  · simp at h2; subst h2; exact hN hn B₁ h1 hl₁ hp
  · simp at h1; subst h1; exact hP hp B₂ h2 hl₂ hn
  · simp at h1 h2; subst h1; subst h2; exact absurd hp hn

lemma not_fit_of_nil {s : State} {pos : Bool} {r : ℝ} (h : fitLone s pos r = []) {B : Bin}
    (hB : B ∈ s.bins) (hl : B.partner = none) (hs : 1 / 2 < B.main.res ↔ pos = true) :
    1 < B.main.res + r := by
  by_contra hc
  have : B ∈ fitLone s pos r := mem_fitLone.2 ⟨hB, hl, hs, not_lt.1 hc⟩
  rw [h] at this; simp at this

lemma iff_true_of {a : ℝ} (h : 1 / 2 < a) : (1 / 2 < a ↔ true = true) := ⟨fun _ => rfl, fun _ => h⟩
lemma iff_false_of {a : ℝ} (h : ¬ 1 / 2 < a) : (1 / 2 < a ↔ false = true) :=
  ⟨fun h' => absurd h' h, fun h' => absurd h' Bool.false_ne_true⟩

section Rules
variable {τ : Table} (hτ : τ.WF)

theorem sep_join {s : State} (h : Inv τ s) (hs : SepInv s) {B : Bin} (hB : B ∈ s.bins)
    (c : Cont) : SepInv (s.join B c) :=
  sep_mod_nonlone h hs hB _ (by simp)

theorem sep_promoteJoin {s : State} (h : Inv τ s) (hs : SepInv s) {B : Bin} (hB : B ∈ s.bins)
    (j : ℕ) (c : Cont) : SepInv (s.promoteJoin τ B j c) :=
  sep_mod_nonlone h hs hB _ (by simp)

theorem sep_addAt {s : State} (h : Inv τ s) (hs : SepInv s) {e : Bin × Slot × Cont}
    (he : e ∈ s.slots) (x : Item) (k : Kind → Kind) : SepInv (s.addAt e.1 e.2.1 x k) := by
  obtain ⟨B, hB, he'⟩ := List.mem_flatMap.1 he
  unfold Bin.slotList at he'
  rcases List.mem_cons.1 he' with rfl | he'
  · exact sep_mod_same h hs hB _ (by simp [Bin.upd]) (by simp [Bin.upd, Cont.add])
  · cases hB' : B.partner with
    | none => rw [hB'] at he'; simp at he'
    | some p =>
      rw [hB'] at he'; simp at he'; subst he'
      exact sep_mod_same h hs hB _ (by simp [Bin.upd, hB']) (by simp [Bin.upd])

theorem sep_placeNeg {s : State} (h : Inv τ s) (hs : SepInv s) {c : Cont}
    (hneg : ¬ 1 / 2 < c.res) : SepInv (placeNeg τ s c) := by
  unfold placeNeg
  split
  · rename_i B hB
    exact sep_join h hs (mem_fitLone.1 (mem_of_head? hB)).1 c
  · rename_i hnone
    split
    · rename_i B hB
      exact SepInv.of_bins (sep_promoteJoin h hs (List.mem_filter.1 (mem_of_argmax hB)).1 _ c)
        (State.incP_bins _ _)
    · apply sep_open hs (fun hp => absurd hp hneg)
      intro _ B₁ hB₁ hl₁ hp
      exact not_fit_of_nil (List.head?_eq_none_iff.1 hnone) hB₁ hl₁ (iff_true_of hp)

theorem sep_placePos {s : State} (h : Inv τ s) (hs : SepInv s) {c : Cont}
    (hpos : 1 / 2 < c.res) : SepInv (placePos s c) := by
  unfold placePos
  split
  · rename_i B hB
    exact sep_join h hs (mem_fitLone.1 (List.mem_filter.1 (mem_of_head? hB)).1).1 c
  · rename_i hnone
    split
    · rename_i B hB
      exact sep_join h hs (mem_fitLone.1 (List.mem_filter.1 (mem_of_argmax hB)).1).1 c
    · rename_i hnone2
      refine sep_open hs ?_ (fun hn => absurd hpos hn)
      intro _ B₂ hB₂ hl₂ hn
      rw [add_comm]
      by_contra hc
      have hmem : B₂ ∈ fitLone s false c.res := mem_fitLone.2 ⟨hB₂, hl₂, iff_false_of hn, not_lt.1 hc⟩
      by_cases ht : B₂.main.isTemp
      · have : B₂ ∈ (fitLone s false c.res).filter (fun B => decide B.main.isTemp) :=
          List.mem_filter.2 ⟨hmem, by simp [ht]⟩
        rw [List.argmax_eq_none.1 hnone2] at this; simp at this
      · have : B₂ ∈ (fitLone s false c.res).filter (fun B => decide (¬ B.main.isTemp)) :=
          List.mem_filter.2 ⟨hmem, by simp [ht]⟩
        rw [List.head?_eq_none_iff.1 hnone] at this; simp at this

theorem sep_placeOrd {s : State} (h : Inv τ s) (hs : SepInv s) (c : Cont) :
    SepInv (placeOrd τ s c) := by
  unfold placeOrd; split_ifs with hp
  · exact sep_placePos h hs hp
  · exact sep_placeNeg h hs hp

theorem sep_stepHuge {s : State} (h : Inv τ s) (hs : SepInv s) {x : Item}
    (hx : 1 / 2 < x.size) : SepInv (stepHuge s x) := by
  unfold stepHuge
  split
  · rename_i B hB; exact sep_join h hs (mem_fitLone.1 (mem_of_argmax hB)).1 _
  · rename_i hnone
    refine sep_open hs ?_ (fun hn => absurd hx hn)
    intro _ B₂ hB₂ hl₂ hn
    rw [add_comm]
    exact not_fit_of_nil (List.argmax_eq_none.1 hnone) hB₂ hl₂ (iff_false_of hn)

include hτ in
theorem sep_stepLarge {s : State} (h : Inv τ s) (hs : SepInv s) {j : ℕ} (hj2 : 2 ≤ j)
    (hjL : j ≤ τ.L) {x : Item} (hxb : τ.b j < x.size) (hxu : x.size ≤ τ.ub j) :
    SepInv (stepLarge τ s j x) := by
  have hub := hτ.large_ub_gt hj2 hjL
  have hb3 := hτ.large_lo j hj2 hjL
  have hhalf := hτ.ub_le_half hj2 (le_trans hjL hτ.L_le)
  unfold stepLarge
  split
  · rename_i e he
    exact sep_addAt h hs (List.mem_filter.1 (mem_of_argmax he)).1 x _
  · split_ifs with hP
    · split
      · rename_i B hB
        exact SepInv.of_bins (sep_join h hs (mem_fitLone.1 (mem_of_argmax hB)).1 _) rfl
      · rename_i hnone
        refine SepInv.of_bins (sep_open hs (fun hp => by simp only at hp; linarith) ?_) rfl
        intro _ B₁ hB₁ hl₁ hp
        exact not_fit_of_nil (List.argmax_eq_none.1 hnone) hB₁ hl₁ (iff_true_of hp)
    · split
      · rename_i B hB
        exact SepInv.of_bins (sep_join h hs (mem_fitLone.1 (mem_of_head? hB)).1 _) rfl
      · rename_i hnone
        have hnil := List.head?_eq_none_iff.1 hnone
        split
        · rename_i B hB
          have hmem := List.mem_filter.1 (mem_of_argmax hB)
          obtain ⟨hl, hk⟩ := of_decide_eq_true hmem.2
          refine SepInv.of_bins (sep_mod h hs hmem.1 _ ?_ ?_) rfl
          · intro _ _ B₂ hB₂ _ hl₂ hn
            simp only
            rw [add_comm]
            exact not_fit_of_nil hnil hB₂ hl₂ (iff_false_of hn)
          · intro _ hn
            simp only at hn; exfalso; apply hn; linarith
        · refine SepInv.of_bins (sep_open hs ?_ (fun hn => by simp only at hn; exfalso; apply hn; linarith)) rfl
          intro _ B₂ hB₂ hl₂ hn
          simp only
          rw [add_comm]
          exact not_fit_of_nil hnil hB₂ hl₂ (iff_false_of hn)

theorem sep_stepSmall {s : State} (h : Inv τ s) (hs : SepInv s) (j : ℕ) (x : Item) :
    SepInv (stepSmall τ s j x) := by
  unfold stepSmall
  split
  · rename_i e he; exact sep_addAt h hs (List.mem_of_find?_eq_some he) x _
  · exact SepInv.of_bins (sep_placeOrd h hs _) (State.incS_bins _ _ _)

theorem sep_stepTiny {s : State} (h : Inv τ s) (hs : SepInv s) (k : ℕ) (x : Item) :
    SepInv (stepTiny τ s k x) := by
  unfold stepTiny
  split
  · rename_i e he; exact sep_addAt h hs (List.mem_of_find?_eq_some he) x _
  · exact SepInv.of_bins (sep_placeOrd h hs _) (State.incT_bins _ _ _)

include hτ in
/-- **Separation is invariant under every v4 transition.** -/
theorem sep_step {s : State} (h : Inv τ s) (hs : SepInv s) (x : Item) :
    SepInv (step τ s x) := by
  refine SepInv.of_bins (s := dispatch τ s x) ?_ rfl
  unfold dispatch
  split_ifs with h1 h2 h3
  · exact sep_stepHuge h hs h1
  · obtain ⟨hj2, -, hb, hu⟩ := hτ.cls_spec h2 (not_lt.1 h1)
    exact sep_stepLarge hτ h hs hj2 h3 hb hu
  · exact sep_stepSmall h hs _ x
  · exact sep_stepTiny h hs _ x

end Rules

/-- The separation invariant holds after every prefix of every input. -/
theorem v4_sep (τ : Table) (hτ : τ.WF) (I : List Item) : SepInv ((v4 τ hτ).run I) := by
  induction I using List.reverseRecOn with
  | nil => intro B hB; simp [OnlineAlg.run, v4, State.init] at hB
  | append_singleton I x ih =>
    rw [OnlineAlg.run_append_single]
    exact sep_step hτ ((v4 τ hτ).inv_run I) ih x

/-! ## Reservations are positive -/

theorem ContOK.res_pos {τ : Table} (hτ : τ.WF) {c : Cont} (h : ContOK τ c) : 0 < c.res := by
  unfold ContOK at h
  split at h
  · obtain ⟨x, -, hr, hx⟩ := h; rw [hr]; linarith
  · obtain ⟨-, -, x, -, hr, -⟩ := h; rw [hr]; exact x.pos
  · obtain ⟨-, -, h23, -⟩ := h; linarith
  · rename_i j i _
    obtain ⟨hjL, hjM, hi, hr, -⟩ := h
    have := (hτ.stypes_ok j hjL hjM i hi).1
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast this
    have := hτ.ub_pos hjM
    rw [hr]; nlinarith
  · rename_i k i _
    obtain ⟨-, -, hi, hr, -⟩ := h
    rw [hr]; linarith [(hτ.T_ok i hi).1, hτ.bM_pos]

/-! ## The threshold and the bin charges at termination -/

/-- **A separating threshold exists at termination** (and avoids any finite set `E` of
scenario-table endpoints). -/
theorem v4_threshold (τ : Table) (hτ : τ.WF) (I : List Item) (E : Finset ℝ) :
    ∃ t, t ∉ E ∧ 0 < t ∧ t < 1 / 2 ∧
      ∀ B ∈ ((v4 τ hτ).run I).bins, B.partner = none →
        (1 / 2 < B.main.res → 1 - B.main.res < t) ∧ (¬ 1 / 2 < B.main.res → t < B.main.res) := by
  set s := (v4 τ hτ).run I
  have hinv : Inv τ s := (v4 τ hτ).inv_run I
  have hsep : SepInv s := v4_sep τ hτ I
  let LP := (s.bins.filter (fun B => decide (B.partner = none ∧ 1 / 2 < B.main.res))).map
    (fun B => B.main.res)
  let LN := (s.bins.filter (fun B => decide (B.partner = none ∧ ¬ 1 / 2 < B.main.res))).map
    (fun B => B.main.res)
  obtain ⟨t, htE, ht0, ht1, hP, hN⟩ := exists_separating_threshold LP LN E
    (by
      intro V hV
      obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hV
      exact (of_decide_eq_true (List.mem_filter.1 hB).2).2)
    (by
      intro W hW
      obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hW
      exact (hinv.ok B (List.mem_filter.1 hB).1).1.res_pos hτ)
    (by
      intro V hV W hW
      obtain ⟨B₁, hB₁, rfl⟩ := List.mem_map.1 hV
      obtain ⟨B₂, hB₂, rfl⟩ := List.mem_map.1 hW
      have h1 := List.mem_filter.1 hB₁; have h2 := List.mem_filter.1 hB₂
      obtain ⟨hl₁, hp⟩ := of_decide_eq_true h1.2
      obtain ⟨hl₂, hn⟩ := of_decide_eq_true h2.2
      exact hsep B₁ h1.1 B₂ h2.1 hl₁ hl₂ hp hn)
  refine ⟨t, htE, ht0, ht1, fun B hB hl => ⟨fun hp => ?_, fun hn => ?_⟩⟩
  · exact hP _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hB, decide_eq_true ⟨hl, hp⟩⟩))
  · exact hN _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hB, decide_eq_true ⟨hl, hn⟩⟩))

/-- Total container charge of a bin. -/
noncomputable def binCharge (t w : ℝ) (B : Bin) : ℝ :=
  (B.conts.map (fun c => chargeOf t w c.res)).sum

/-- **Every bin has total container charge at least one, hence `A(I) ≤ Σ charges`.**
For every threshold `t` separating the final lone bins and every `w ∈ [0,1]`. -/
theorem v4_cost_le_charge (τ : Table) (hτ : τ.WF) (I : List Item) (t w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (ht : ∀ B ∈ ((v4 τ hτ).run I).bins, B.partner = none →
      (1 / 2 < B.main.res → 1 - B.main.res < t) ∧ (¬ 1 / 2 < B.main.res → t < B.main.res)) :
    ((v4 τ hτ).cost I : ℝ) ≤ (((v4 τ hτ).run I).bins.map (binCharge t w)).sum := by
  set s := (v4 τ hτ).run I
  have hinv : Inv τ s := (v4 τ hτ).inv_run I
  have hcost : ((v4 τ hτ).cost I : ℝ) = (s.bins.length : ℝ) := by
    unfold OnlineAlg.cost OnlineAlg.packing; change ((State.pack s).length : ℝ) = _
    simp [State.pack]
  rw [hcost]
  have := List.length_nsmul_le_sum (s.bins.map (binCharge t w)) 1 (by
    intro r hr
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hr
    obtain ⟨-, -, hp⟩ := hinv.ok B hB
    unfold binCharge Bin.conts
    cases hpB : B.partner with
    | none =>
      obtain ⟨h1, h2⟩ := ht B hB hpB
      simp only [Option.toList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      by_cases hpos : 1 / 2 < B.main.res
      · rw [chargeOf_lonePos hpos (h1 hpos)]
      · rw [chargeOf_loneNeg hpos (h2 hpos)]
    | some p =>
      obtain ⟨-, hfit, hsign, -⟩ := hp p hpB
      simp only [Option.toList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      by_cases hpos : 1 / 2 < B.main.res
      · exact pair_charge_ge_one hw0 hw1 hpos (hsign.1 hpos) hfit
      · have hpp : 1 / 2 < p.res := by
          by_contra hc; exact hpos (hsign.2 hc)
        rw [add_comm]
        exact pair_charge_ge_one hw0 hw1 hpp hpos (by linarith))
  simpa using this

/-- Existence form: for every input there is a separating threshold avoiding `E` with
`A(I) ≤` total container charge (for every `w ∈ [0,1]`). -/
theorem v4_cost_le_charge_exists (τ : Table) (hτ : τ.WF) (I : List Item) (E : Finset ℝ) :
    ∃ t, t ∉ E ∧ 0 < t ∧ t < 1 / 2 ∧ ∀ w, 0 ≤ w → w ≤ 1 →
      ((v4 τ hτ).cost I : ℝ) ≤ (((v4 τ hτ).run I).bins.map (binCharge t w)).sum := by
  obtain ⟨t, htE, ht0, ht1, ht⟩ := v4_threshold τ hτ I E
  exact ⟨t, htE, ht0, ht1, fun w hw0 hw1 => v4_cost_le_charge τ hτ I t w hw0 hw1 ht⟩

end C94
