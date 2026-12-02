module

public import C94.Invariants

/-!
# C94 — the threshold-class suffix argument on the concrete v4 trace
(PROOF.md § "The large class containing the threshold")

Fix a large class `k` and a threshold `t`.  Call a temporary singleton of class `k` *big* if
its item (= its reservation) exceeds `t`, and call a pair of class `k` *good* if it is matched
or contains an item above `t`.  With

* `X = #singletons(k) - #big temporary singletons(k)` and
* `Z = #pairs(k) - #good pairs(k)`,

`xz_step` shows that every transition with a big temporary singleton before or after it
satisfies `X' ≥ X` and `Z' ≤ Z`:

* a promotion (negative-triggered or in place) picks the largest eligible temporary singleton
  of its class, and eligibility depends only on the class, so with a big temporary singleton
  present it never promotes a small one;
* a lone declared pair is opened only when its class has no temporary singleton;
* an in-place pair contains the promoted (big) singleton's item, a joined pair is matched;
* matched bins never become lone and items are never removed.

`suffix_xz` then takes the last prefix `I₀` with no big temporary singleton of class `k`; every
later state has one, so `X(end) ≥ X(I₀) = S₀` and `Z(end) ≤ Z(I₀) ≤ P₀`.
-/

@[expose] public section

namespace C94

open Classical

/-- Singletons of class `k`. -/
def cS (k : ℕ) (v : Cont × Bool) : ℕ := (v.1.kind.isS k).toNat
/-- Temporary singletons of class `k`. -/
def cT (k : ℕ) (v : Cont × Bool) : ℕ := (v.1.kind.isT k).toNat
/-- Big temporary singletons of class `k`. -/
noncomputable def cBT (k : ℕ) (t : ℝ) (v : Cont × Bool) : ℕ :=
  if v.1.kind.isT k = true ∧ t < v.1.res then 1 else 0
/-- Good pairs of class `k`: matched, or holding an item above `t`. -/
noncomputable def cG (k : ℕ) (t : ℝ) (v : Cont × Bool) : ℕ :=
  if v.1.kind.isP k = true ∧ (v.2 = false ∨ ∃ y ∈ v.1.items, t < y.size) then 1 else 0

@[simp] lemma cS_mk (k : ℕ) (c : Cont) (b : Bool) : cS k (c, b) = (c.kind.isS k).toNat := rfl
@[simp] lemma cT_mk (k : ℕ) (c : Cont) (b : Bool) : cT k (c, b) = (c.kind.isT k).toNat := rfl
@[simp] lemma cBT_mk (k : ℕ) (t : ℝ) (c : Cont) (b : Bool) :
    cBT k t (c, b) = if c.kind.isT k = true ∧ t < c.res then 1 else 0 := rfl
@[simp] lemma cG_mk (k : ℕ) (t : ℝ) (c : Cont) (b : Bool) :
    cG k t (c, b) = if c.kind.isP k = true ∧ (b = false ∨ ∃ y ∈ c.items, t < y.size) then 1 else 0 :=
  rfl

/-- A big temporary singleton of class `k` is present. -/
def HasBT (k : ℕ) (t : ℝ) (s : State) : Prop :=
  ∃ v ∈ s.views, v.1.kind.isT k = true ∧ t < v.1.res

/-- `X` does not decrease and `Z` does not increase from `s` to `s'`. -/
def XZ (k : ℕ) (t : ℝ) (s s' : State) : Prop :=
  cenN (cS k) s + cenN (cBT k t) s' ≤ cenN (cS k) s' + cenN (cBT k t) s ∧
  cenN (cP k) s' + cenN (cG k t) s ≤ cenN (cP k) s + cenN (cG k t) s'

lemma XZ.refl (k : ℕ) (t : ℝ) (s : State) : XZ k t s s := ⟨le_rfl, le_rfl⟩

lemma XZ.trans {k : ℕ} {t : ℝ} {s s' s'' : State} (h1 : XZ k t s s') (h2 : XZ k t s' s'') :
    XZ k t s s'' := by
  unfold XZ at *; omega

lemma XZ.of_views {k : ℕ} {t : ℝ} {s s' s'' : State} (h : XZ k t s s')
    (hv : s''.views = s'.views) : XZ k t s s'' := by
  unfold XZ cenN at *; rw [hv]; exact h

lemma xz_of_repl {k : ℕ} {t : ℝ} {s s' : State} {o n : List (Cont × Bool)} (hR : Repl s s' o n)
    (h1 : (n.map (cBT k t)).sum + (o.map (cS k)).sum ≤ (n.map (cS k)).sum + (o.map (cBT k t)).sum)
    (h2 : (n.map (cP k)).sum + (o.map (cG k t)).sum ≤ (o.map (cP k)).sum + (n.map (cG k t)).sum) :
    XZ k t s s' := by
  have e1 := hR.cenN (cS k); have e2 := hR.cenN (cBT k t)
  have e3 := hR.cenN (cP k); have e4 := hR.cenN (cG k t)
  unfold XZ; omega

lemma hasBT_back {k : ℕ} {t : ℝ} {s s' : State} {o n : List (Cont × Bool)} (hR : Repl s s' o n)
    (hn : ∀ v ∈ n, v.1.kind.isT k = false) (h : HasBT k t s') : HasBT k t s := by
  obtain ⟨v, hv, h1, h2⟩ := h
  rcases hR.mem' hv with h' | h'
  · rw [hn v h'] at h1; exact absurd h1 (by simp)
  · exact ⟨v, h', h1, h2⟩

/-- With a big temporary singleton present, the maximal singleton chosen among the temporary
singletons of class `k` is big. -/
lemma big_of_max {τ : Table} {k : ℕ} {t : ℝ} {s : State} (h : Inv τ s) (hb : HasBT k t s)
    {B : Bin}
    (hmax : ∀ B' ∈ s.bins, B'.partner = none → B'.main.kind = Kind.single k true →
      B'.main.res ≤ B.main.res) : t < B.main.res := by
  obtain ⟨v, hv, h1, h2⟩ := hb
  have ht : v.1.isTemp := (isTemp_iff v.1).2 ⟨k, h1⟩
  obtain ⟨B', hB', hl', hm', -⟩ := views_temp h hv ht
  have hk' : B'.main.kind = Kind.single k true := by
    rw [hm']; cases hk : v.1.kind <;> rw [hk] at h1 <;> simp at h1; rw [h1.1, h1.2]
  have := hmax B' hB' hl' hk'
  rw [hm'] at this; linarith

section Steps
variable {τ : Table} {k : ℕ} {t : ℝ}

lemma xz_join {s : State} (h : Inv τ s) {B : Bin} (hB : B ∈ s.bins) (hl : B.partner = none)
    {c : Cont} (hc : c.kind.isT k = false) : XZ k t s (s.join B c) := by
  apply xz_of_repl (repl_join h hB hl c)
  · simp [Cont.mkRegular_kind, hc]; omega
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cP_mk, cG_mk,
      Cont.mkRegular_kind, Kind.isP_reg]
    split_ifs <;> simp_all

lemma xz_open {s : State} {c : Cont}
    (hc : c.kind.isP k = true → ∃ y ∈ c.items, t < y.size) : XZ k t s (s.openBin c) := by
  apply xz_of_repl (repl_open s c)
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cS_mk,
      cBT_mk]
    split_ifs with h1
    · cases hk : c.kind <;> rw [hk] at h1 <;> simp at h1; simp [h1.1.1]
    · omega
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cP_mk,
      cG_mk, zero_add]
    by_cases hp : c.kind.isP k = true
    · rw [ite_eq_left ⟨hp, Or.inr (hc hp)⟩]; simp [hp]
    · simp [hp]

lemma xz_promote {s : State} (h : Inv τ s) (hb : HasBT k t s) {B : Bin} (hB : B ∈ s.bins)
    (hl : B.partner = none) {j : ℕ} (hk : B.main.kind = Kind.single j true)
    (hmax : ∀ B' ∈ s.bins, B'.partner = none → B'.main.kind = Kind.single j true →
      B'.main.res ≤ B.main.res)
    {c : Cont} (hc : ∀ j, c.kind.isL j = false) : XZ k t s (s.promoteJoin τ B j c) := by
  have hcS : c.kind.isS k = false := by have := hc k; cases hk : c.kind <;> simp_all
  have hcT : c.kind.isT k = false := by have := hc k; cases hk : c.kind <;> simp_all
  have hcP : c.kind.isP k = false := by have := hc k; cases hk : c.kind <;> simp_all
  apply xz_of_repl (repl_promoteJoin h hB hl j c)
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cS_mk, cBT_mk,
      hk, Kind.isS_single, Kind.isT_single, Kind.isS_pair, Kind.isT_pair, hcS, hcT]
    by_cases hj : j = k
    · subst hj
      have := big_of_max h hb hmax
      simp [this]
    · simp [hj]
  · simp [hk, hcP, toNat_beq]

lemma xz_inplace {s : State} (h : Inv τ s) (hb : HasBT k t s) {B : Bin} (hB : B ∈ s.bins)
    (hl : B.partner = none) {j : ℕ} (hk : B.main.kind = Kind.single j true)
    (hmax : ∀ B' ∈ s.bins, B'.partner = none → B'.main.kind = Kind.single j true →
      B'.main.res ≤ B.main.res) (V : ℝ) (x : Item) : XZ k t s (s.inplace B j V x) := by
  have hok := views_contOK h (main_view_mem hB)
  simp only at hok
  unfold ContOK at hok; rw [hk] at hok
  obtain ⟨-, -, y, hy, hr, -, -⟩ := hok
  apply xz_of_repl (repl_inplace h hB hl j V x)
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cS_mk, cBT_mk,
      hk, Kind.isS_single, Kind.isT_single, Kind.isS_pair, Kind.isT_pair]
    by_cases hj : j = k
    · subst hj
      have := big_of_max h hb hmax
      simp [this]
    · simp [hj]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cP_mk, cG_mk,
      hk, Kind.isP_single, Kind.isP_pair]
    by_cases hj : j = k
    · subst hj
      have := big_of_max h hb hmax
      rw [hr] at this
      simp [hy, this]
    · simp [hj]

lemma xz_placeD {s s₁ : State} (h : Inv τ s) {c : Cont} (hp : PlaceD τ s c s₁)
    (hc : ∀ j, c.kind.isL j = false) (hb : HasBT k t s ∨ HasBT k t s₁) : XZ k t s s₁ := by
  have hcT : c.kind.isT k = false := by have := hc k; cases hk : c.kind <;> simp_all
  have hcP : c.kind.isP k = false := by have := hc k; cases hk : c.kind <;> simp_all
  cases hp with
  | join B hB hl => exact xz_join h hB hl hcT
  | promote B j hB hl hk hlt hmax =>
    have hR := repl_promoteJoin h hB hl j c
    have hb' : HasBT k t s := by
      rcases hb with hb | hb
      · exact hb
      · exact hasBT_back (hR.of_views rfl rfl (t' := (s.promoteJoin τ B j c).incP j))
          (by simp [hcT]) hb
    exact (xz_promote h hb' hB hl hk hmax hc).of_views rfl
  | opn => exact xz_open (by simp [hcP])

/-- **One transition: `X` does not decrease and `Z` does not increase**, provided a big
temporary singleton of class `k` is present before or after the transition. -/
theorem xz_step {s s' : State} {x : Item} (h : Inv τ s) (hd : StepD τ s x s')
    (hb : HasBT k t s ∨ HasBT k t s') : XZ k t s s' := by
  cases hd with
  | hugeJoin B hB hl hx => exact xz_join h hB hl (by simp)
  | hugeOpen hx => exact xz_open (by simp)
  | complete j e he hk hj =>
    obtain ⟨l, hR⟩ := repl_addAt h he x (fun _ => Kind.pair j false)
    apply xz_of_repl hR
    · simp [hk]
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cP_mk, cG_mk,
        hk, Kind.isP_pair, Cont.add]
      split_ifs with h1 h2 <;> simp_all
  | singleJoin j B hB hl hq hP hj => exact (xz_join h hB hl (by simp)).of_views rfl
  | singleOpen j hq hP hj => exact (xz_open (by simp)).of_views rfl
  | pairJoin j B hB hl hq hP hj => exact (xz_join h hB hl (by simp)).of_views rfl
  | inplace j B hB hl hk hmax hq hP hj =>
    have hR := repl_inplace h hB hl j (x.size + τ.ub j) x
    have hb' : HasBT k t s := by
      rcases hb with hb | hb
      · exact hb
      · exact hasBT_back (hR.of_views rfl rfl (t' := (s.inplace B j _ x).incP j)) (by simp) hb
    exact (xz_inplace h hb' hB hl hk hmax _ x).of_views rfl
  | pairOpen j hq hP hnt hj =>
    refine (xz_open ?_).of_views (s' := s.openBin (pairC τ s j x)) rfl
    intro hpk
    have hjk : j = k := by simpa using hpk
    subst hjk
    exfalso
    have hb' : HasBT j t s := by
      rcases hb with hb | hb
      · exact hb
      · exact hasBT_back ((repl_open s (pairC τ s j x)).of_views rfl rfl
          (t' := ((s.openBin _).incN j).incP j)) (by simp) hb
    obtain ⟨v, hv, h1, -⟩ := hb'
    obtain ⟨B, hB, hl, hm, -⟩ := views_temp h hv ((isTemp_iff v.1).2 ⟨j, h1⟩)
    apply hnt B hB hl
    rw [hm]; cases hk : v.1.kind <;> rw [hk] at h1 <;> simp at h1; rw [h1.1, h1.2]
  | smallAdd j e he i hk hlen hj =>
    obtain ⟨l, hR⟩ := repl_addAt h he x id
    exact xz_of_repl hR (by simp [hk]) (by simp [hk])
  | smallNew j hnone hj s₁ hp =>
    exact (xz_placeD h hp (by simp) hb).of_views rfl
  | tinyAdd k' e he i hk hopen hx =>
    obtain ⟨l, hR⟩ := repl_addAt h he x id
    exact xz_of_repl hR (by simp [hk]) (by simp [hk])
  | tinyNew k' hnone hx s₁ hp =>
    exact (xz_placeD h hp (by simp) hb).of_views rfl

end Steps

/-! ## The suffix after the last state without a big temporary singleton -/

/-- **Suffix bounds on the v4 trace.**  For every input `I`, class `k` and threshold `t` there
is a prefix `I₀ = I.take i₀` whose final state has no big temporary singleton of class `k`, such
that `X` has not decreased and `Z` has not increased from the end of `I₀` to the end of `I`. -/
theorem suffix_xz (τ : Table) (hτ : τ.WF) (I : List Item) (k : ℕ) (t : ℝ) :
    ∃ i₀ ≤ I.length, ¬ HasBT k t ((v4 τ hτ).run (I.take i₀)) ∧
      XZ k t ((v4 τ hτ).run (I.take i₀)) ((v4 τ hτ).run I) := by
  set P : ℕ → Prop := fun i => ¬ HasBT k t ((v4 τ hτ).run (I.take i))
  have hP0 : P 0 := by
    simp only [P, List.take_zero, OnlineAlg.run_nil]
    rintro ⟨v, hv, -⟩; simp [v4, State.init, State.views] at hv
  set i₀ := Nat.findGreatest P I.length
  have hi₀ : i₀ ≤ I.length := Nat.findGreatest_le _
  have hPi₀ : P i₀ := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) hP0
  have hlater : ∀ i, i₀ < i → i ≤ I.length → HasBT k t ((v4 τ hτ).run (I.take i)) := by
    intro i hi hiL
    by_contra hc
    exact Nat.findGreatest_is_greatest hi hiL hc
  refine ⟨i₀, hi₀, hPi₀, ?_⟩
  -- induction along the suffix
  have key : ∀ m, i₀ + m ≤ I.length →
      XZ k t ((v4 τ hτ).run (I.take i₀)) ((v4 τ hτ).run (I.take (i₀ + m))) := by
    intro m
    induction m with
    | zero => intro _; exact XZ.refl _ _ _
    | succ m ih =>
      intro hm
      have hlt : i₀ + m < I.length := by omega
      have htake : I.take (i₀ + (m + 1)) = I.take (i₀ + m) ++ [I[i₀ + m]] := by
        rw [← add_assoc, List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
      have hrun : (v4 τ hτ).run (I.take (i₀ + (m + 1))) =
          step τ ((v4 τ hτ).run (I.take (i₀ + m))) I[i₀ + m] := by
        rw [htake, OnlineAlg.run_append_single]; rfl
      refine (ih (by omega)).trans ?_
      rw [hrun]
      have hinv : Inv τ ((v4 τ hτ).run (I.take (i₀ + m))) := (v4 τ hτ).inv_run _
      have hd := stepD_dispatch hτ ((v4 τ hτ).run (I.take (i₀ + m))) I[i₀ + m]
      have hb := hlater (i₀ + (m + 1)) (by omega) hm
      rw [hrun] at hb
      exact (xz_step hinv hd (Or.inr hb)).of_views rfl
  have := key (I.length - i₀) (by omega)
  rwa [show i₀ + (I.length - i₀) = I.length by omega, List.take_length] at this

end C94
