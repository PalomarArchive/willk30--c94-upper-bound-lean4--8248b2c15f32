module

public import C94.CertData
public import C94.MainTheorem

/-!
# C94 — the published certificate table is well-formed (kernel-checked)

`tbl` is the v4 `Table` built verbatim from the published `certificate/` files
(`M = 903` boundaries, large classes `2..342`, small classes `343..903`, tiny pool `904`,
26 tiny bands, 73 tiny reserves).  `tbl_WF : tbl.WF` is proved by small Boolean checkers
whose soundness is proved in Lean and which are evaluated by the Lean kernel
(`decide +kernel`, checked by the kernel; nothing is trusted beyond the kernel).

Consequently every concrete-machine theorem holds for the actual published C94 algorithm:
`c94_feasible` (every bin of every finite input has load `≤ 1`), `c94_components`
(separating threshold, `A(I) ≤ Σ` container charges, quota invariants).  The unconditional
accounting and master theorem for this table are in `C94/CertMaster.lean`.
-/

@[expose] public section

namespace C94.Cert

open Classical

/-! ## Rationals as numerator/denominator pairs -/

noncomputable def q (p : ℕ × ℕ) : ℝ := (p.1 : ℝ) / p.2

lemma q_nonneg (p : ℕ × ℕ) : 0 ≤ q p := by unfold q; positivity

lemma q_lt_of {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) (h : b.1 * a.2 < a.1 * b.2) :
    q b < q a := by
  unfold q
  rw [div_lt_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast ha)]
  exact_mod_cast h

theorem antiB_spec : ∀ (l : List (ℕ × ℕ)), antiB l = true → ∀ j, j + 1 < l.length →
    q (l.getD (j + 1) (0, 1)) < q (l.getD j (0, 1))
  | a :: b :: rest, h, 0, _ => by
      simp only [antiB, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact q_lt_of h.1.1.2 h.1.2 h.1.1.1
  | a :: b :: rest, h, j + 1, hj => by
      simp only [antiB, Bool.and_eq_true] at h
      have := antiB_spec (b :: rest) h.2 j (by simp at hj ⊢; omega)
      simpa only [List.getD_cons_succ] using this
  | [], _, j, hj => by simp at hj
  | [_], _, j, hj => by simp at hj

lemma getD_mem {l : List (ℕ × ℕ)} {j : ℕ} (hj : j < l.length) : l.getD j (0, 1) ∈ l := by
  rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

/-! ## Share rows -/

/-- Share of type `i` in a row `[(i, n, d, s)]` (`0` if absent). -/
noncomputable def lookup (r : List (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : ℝ :=
  ((r.find? (fun e => decide (e.1 = i))).map (fun e => q (e.2.1, e.2.2.1))).getD 0

lemma lookup_nonneg (r : List (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : 0 ≤ lookup r i := by
  unfold lookup
  cases r.find? (fun e => decide (e.1 = i)) with
  | none => simp
  | some e => simp only [Option.map_some, Option.getD_some]; exact q_nonneg _

theorem sum_lookup : ∀ (r : List (ℕ × ℕ × ℕ × ℕ)), (r.map (·.1)).Nodup →
    ∑ i ∈ (r.map (·.1)).toFinset, lookup r i = (r.map (fun e => q (e.2.1, e.2.2.1))).sum
  | [], _ => by simp
  | e :: r, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1), List.map_cons,
      List.sum_cons]
    have h1 : lookup (e :: r) e.1 = q (e.2.1, e.2.2.1) := by simp [lookup]
    have h2 : ∑ i ∈ (r.map (·.1)).toFinset, lookup (e :: r) i =
        ∑ i ∈ (r.map (·.1)).toFinset, lookup r i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hne : e.1 ≠ i := fun h => hnd.1 (h ▸ List.mem_toFinset.1 hi)
      simp [lookup, hne]
    rw [h1, h2, sum_lookup r hnd.2]

lemma sum_q_eq (D : ℕ) (hD : 0 < D) : ∀ l : List (ℕ × ℕ × ℕ × ℕ),
    (∀ e ∈ l, 0 < e.2.2.1 ∧ e.2.1 * D = e.2.2.2 * e.2.2.1) →
    (l.map (fun e => q (e.2.1, e.2.2.1))).sum = ((l.map (·.2.2.2)).sum : ℝ) / D
  | [], _ => by simp
  | e :: l, h => by
    have he := h e (by simp)
    have hrest := sum_q_eq D hD l (fun e' he' => h e' (by simp [he']))
    rw [List.map_cons, List.sum_cons, hrest, List.map_cons, List.sum_cons]
    have hq : q (e.2.1, e.2.2.1) = (e.2.2.2 : ℝ) / D := by
      unfold q
      rw [div_eq_div_iff (by exact_mod_cast he.1.ne') (by exact_mod_cast hD.ne')]
      exact_mod_cast he.2
    rw [hq]; ring

theorem rowOK_spec {g : ℕ × List (ℕ × ℕ × ℕ × ℕ)} (h : rowOK g = true) :
    (g.2.map (·.1)).Nodup ∧ (g.2.map (fun e => q (e.2.1, e.2.2.1))).sum = 1 := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hD, hall⟩, hsum⟩, hnd⟩ := h
  refine ⟨hnd, ?_⟩
  rw [sum_q_eq g.1 hD g.2 (fun e he => by simpa using hall e he)]
  have h' : (g.2.map (fun x : ℕ × ℕ × ℕ × ℕ => (x.2.2.2 : ℝ))).sum = (g.1 : ℝ) := by
    rw [← hsum, Nat.cast_list_sum, List.map_map]; rfl
  rw [h']
  exact div_self (by exact_mod_cast hD.ne')

/-! ## The table -/

/-- Share row of pool `j` (irreducible for the elaborator; the kernel still evaluates it in the
`decide +kernel` checks). -/
@[irreducible] def classRow (j : ℕ) : ℕ × List (ℕ × ℕ × ℕ × ℕ) :=
  ((propL.find? (fun g => decide (g.1 = j))).map (·.2)).getD (1, [])

/-- **The published C94 certificate table** as a v4 `Table`. -/
noncomputable def tbl : Table where
  M := 903
  b j := q (bL.getD j (0, 1))
  L := 342
  stypes j := ((classRow j).2.map (·.1)).toFinset
  salpha j i := lookup (classRow j).2 i
  d j := if 2 ≤ j ∧ j ≤ 342 then lookup (classRow j).2 2 else 1
  nb := 26
  c k := q (cL.getD k (0, 1))
  ttypes := ((classRow 904).2.map (·.1)).toFinset
  T i := q (resL.getD (i - 1) (0, 1))
  talpha i := lookup (classRow 904).2 i

/-! ## Kernel-evaluated checks -/

def propKeysOK : Nat → List (Nat × Nat × List (Nat × Nat × Nat × Nat)) → Bool
  | _, [] => true
  | j, g :: rest => Nat.beq g.1 j && propKeysOK (j + 1) rest

def checkPropKeys : Bool :=
  Nat.beq propL.length 903 && propKeysOK 2 propL

theorem checkPropKeys_ok : checkPropKeys = true := by decide +kernel

lemma hpropKeys : propL.length = 903 ∧ propKeysOK 2 propL = true := by
  have h := checkPropKeys_ok
  simp only [checkPropKeys, Bool.and_eq_true, Nat.beq_eq] at h
  exact h

private lemma find?_of_propKeysOK :
    ∀ (k : Nat) (l : List (Nat × Nat × List (Nat × Nat × Nat × Nat))),
      propKeysOK k l = true → ∀ (i : Nat) (hi : i < l.length),
        l.find? (fun g => decide (g.1 = k + i)) = some l[i]
  | _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k, g :: rest, hk, 0, _ => by
      simp only [propKeysOK, Bool.and_eq_true, Nat.beq_eq] at hk
      simp [List.find?, hk.1]
  | k, g :: rest, hk, i + 1, hi => by
      simp only [propKeysOK, Bool.and_eq_true, Nat.beq_eq] at hk
      have hne : g.1 ≠ k + (i + 1) := by omega
      have hrec := find?_of_propKeysOK (k + 1) rest hk.2 i (by simpa using hi)
      have hadd : k + 1 + i = k + (i + 1) := by omega
      rw [hadd] at hrec
      simp [List.find?, hne, hrec]

lemma classRow_eq_getElem {j : ℕ} (hj2 : 2 ≤ j) (hjM : j ≤ 904) :
    classRow j = (propL[j - 2]'(by rw [hpropKeys.1]; omega)).2 := by
  have hj_eq : j = 2 + (j - 2) := by omega
  have hfind := find?_of_propKeysOK 2 propL hpropKeys.2 (j - 2) (by rw [hpropKeys.1]; omega)
  rw [← hj_eq] at hfind
  unfold classRow
  rw [hfind]
  rfl

def checkB : Bool :=
  antiB bL && bL.all (fun p => decide (0 < p.2)) && decide (bL.length = 904) &&
  decide (bL.getD 0 (0, 1) = (1, 1)) && decide (bL.getD 1 (0, 1) = (1, 2)) &&
  decide (bL.getD 903 (0, 1) = (1, 160))

def dOKRow (g : ℕ × List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  match g.2.find? (fun e => decide (e.1 = 2)) with
  | some e => decide (0 < e.2.1) && decide (e.2.1 ≤ e.2.2.1) && decide (0 < e.2.2.1)
  | none => false

def dOK (j : ℕ) : Bool :=
  match (classRow j).2.find? (fun e => decide (e.1 = 2)) with
  | some e => decide (0 < e.2.1) && decide (e.2.1 ≤ e.2.2.1) && decide (0 < e.2.2.1)
  | none => false

def checkSmallZip : List (Nat × Nat × List (Nat × Nat × Nat × Nat)) → List (Nat × Nat) → Bool
  | [], _ => true
  | _, [] => true
  | g :: gs, p :: ps =>
    !g.2.2.isEmpty &&
    g.2.2.all (fun e => Nat.ble 1 e.1 && Nat.ble (e.1 * p.1) p.2) &&
    checkSmallZip gs ps

private lemma checkSmallZip_spec :
    ∀ (gs : List (Nat × Nat × List (Nat × Nat × Nat × Nat))) (ps : List (Nat × Nat)),
      checkSmallZip gs ps = true →
      ∀ i (hg : i < gs.length) (hp : i < ps.length),
        (gs[i]).2.2 ≠ [] ∧ ∀ e ∈ (gs[i]).2.2, 1 ≤ e.1 ∧ e.1 * (ps[i]).1 ≤ (ps[i]).2
  | [], _, _, _, hg, _ => absurd hg (Nat.not_lt_zero _)
  | _, [], _, _, _, hp => absurd hp (Nat.not_lt_zero _)
  | g :: gs, p :: ps, h, 0, _, _ => by
      simp only [checkSmallZip, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        List.all_eq_true, Nat.ble_eq] at h
      exact ⟨h.1.1, fun e he => h.1.2 e he⟩
  | _ :: gs, _ :: ps, h, i + 1, hg, hp => by
      simp only [checkSmallZip, Bool.and_eq_true] at h
      exact checkSmallZip_spec gs ps h.2 i (by simpa using hg) (by simpa using hp)

def checkLarge : Bool :=
  ((bL.drop 2).take 341).all (fun p => Nat.ble p.2 (3 * p.1)) &&
  (propL.take 341).all (fun g => dOKRow g.2)

def checkSmall : Bool :=
  checkSmallZip ((propL.drop 341).take 561) (bL.drop 342)

def checkRows : Bool :=
  (propL.drop 341).all (fun g => rowOK g.2)

def checkC : Bool :=
  antiB cL && decide (cL.length = 27) && decide (cL.getD 0 (0, 1) = (1, 160)) &&
  decide (cL.getD 26 (0, 1) = (0, 1))

def checkTiny : Bool :=
  !(classRow 904).2.isEmpty &&
  (classRow 904).2.all (fun e => decide (1 ≤ e.1) &&
    decide (0 < (resL.getD (e.1 - 1) (0, 1)).2) &&
    decide ((resL.getD (e.1 - 1) (0, 1)).2 ≤ 160 * (resL.getD (e.1 - 1) (0, 1)).1) &&
    decide ((resL.getD (e.1 - 1) (0, 1)).1 ≤ (resL.getD (e.1 - 1) (0, 1)).2))

theorem checkB_ok : checkB = true := by decide +kernel
theorem checkLarge_ok : checkLarge = true := by decide +kernel
theorem checkSmall_ok : checkSmall = true := by decide +kernel
theorem checkRows_ok : checkRows = true := by decide +kernel
theorem checkC_ok : checkC = true := by decide +kernel
theorem checkTiny_ok : checkTiny = true := by decide +kernel

/-! ## Soundness: the table is well-formed -/

lemma hB : antiB bL = true ∧ (∀ p ∈ bL, 0 < p.2) ∧ bL.length = 904 ∧ bL.getD 0 (0, 1) = (1, 1) ∧
    bL.getD 1 (0, 1) = (1, 2) ∧ bL.getD 903 (0, 1) = (1, 160) := by
  have h := checkB_ok
  simp only [checkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

lemma hC : antiB cL = true ∧ cL.length = 27 ∧ cL.getD 0 (0, 1) = (1, 160) ∧
    cL.getD 26 (0, 1) = (0, 1) := by
  have h := checkC_ok
  simp only [checkC, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

lemma b_den_pos {j : ℕ} (hj : j < 904) : 0 < (bL.getD j (0, 1)).2 :=
  hB.2.1 _ (getD_mem (by rw [hB.2.2.1]; exact hj))

lemma q_bM : q (bL.getD 903 (0, 1)) = 1 / 160 := by
  rw [hB.2.2.2.2.2]; unfold q; norm_num

private lemma getElem_drop_add {α : Type*} (l : List α) (d i k : Nat)
    (h1 : i < (l.drop d).length) (h2 : k < l.length) (hk : d + i = k) :
    (l.drop d)[i] = l[k] := by
  subst hk; rw [List.getElem_drop]

private lemma getElem_drop_take_add {α : Type*} (l : List α) (d n i k : Nat)
    (h1 : i < ((l.drop d).take n).length) (h2 : k < l.length) (hk : d + i = k) :
    ((l.drop d).take n)[i] = l[k] := by
  subst hk; rw [List.getElem_take, List.getElem_drop]

lemma getElem_idx_eq {α : Type*} (l : List α) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i] = l[j] := by
  subst h; rfl

lemma large_facts {j : ℕ} (hj2 : 2 ≤ j) (hjL : j ≤ 342) :
    (bL.getD j (0, 1)).2 ≤ 3 * (bL.getD j (0, 1)).1 ∧ dOK j = true := by
  have h := checkLarge_ok
  unfold checkLarge at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have hbLen := hB.2.2.1
    rw [List.getD_eq_getElem _ _ (by rw [hbLen]; omega)]
    have hmem : bL[j]'(by rw [hbLen]; omega) ∈ (bL.drop 2).take 341 := by
      have hidx := getElem_drop_take_add bL 2 341 (j - 2) j
        (by simp [hbLen]; omega) (by rw [hbLen]; omega) (by omega)
      rw [← hidx]
      exact List.getElem_mem _
    exact Nat.ble_eq.mp (List.all_eq_true.1 h1 _ hmem)
  · change dOKRow (classRow j) = true
    rw [classRow_eq_getElem hj2 (by omega)]
    have hpLen := hpropKeys.1
    have hmem : propL[j - 2]'(by rw [hpLen]; omega) ∈ propL.take 341 := by
      have hidx : propL[j - 2]'(by rw [hpLen]; omega) =
          (propL.take 341)[j - 2]'(by simp [hpLen]; omega) := by
        rw [List.getElem_take]
      rw [hidx]
      exact List.getElem_mem _
    exact List.all_eq_true.1 h2 _ hmem

lemma small_facts {j : ℕ} (hjL : 342 < j) (hjM : j ≤ 903) :
    (classRow j).2 ≠ [] ∧ ∀ e ∈ (classRow j).2,
      1 ≤ e.1 ∧ e.1 * (bL.getD (j - 1) (0, 1)).1 ≤ (bL.getD (j - 1) (0, 1)).2 := by
  have hpLen := hpropKeys.1
  have hbLen := hB.2.2.1
  have hs := checkSmallZip_spec _ _ checkSmall_ok (j - 343) (by simp [hpLen]; omega) (by simp [hbLen]; omega)
  have hp_eq : (((propL.drop 341).take 561)[j - 343]'(by simp [hpLen]; omega)).2 = classRow j := by
    have hidx := getElem_drop_take_add propL 341 561 (j - 343) (j - 2)
      (by simp [hpLen]; omega) (by rw [hpLen]; omega) (by omega)
    rw [hidx, classRow_eq_getElem (by omega) (by omega)]
  have hb_eq : (bL.drop 342)[j - 343]'(by simp [hbLen]; omega) = bL.getD (j - 1) (0, 1) := by
    have hidx := getElem_drop_add bL 342 (j - 343) (j - 1)
      (by simp [hbLen]; omega) (by rw [hbLen]; omega) (by omega)
    rw [hidx, List.getD_eq_getElem _ _ (by rw [hbLen]; omega)]
  rw [hp_eq, hb_eq] at hs
  exact hs

lemma row_facts {j : ℕ} (hjL : 342 < j) (hjM : j ≤ 904) : rowOK (classRow j) = true := by
  have hpLen := hpropKeys.1
  rw [classRow_eq_getElem (by omega) hjM]
  have hmem : propL[j - 2]'(by rw [hpLen]; omega) ∈ propL.drop 341 := by
    have hidx := getElem_drop_add propL 341 (j - 343) (j - 2)
      (by simp [hpLen]; omega) (by rw [hpLen]; omega) (by omega)
    rw [← hidx]
    exact List.getElem_mem _
  exact List.all_eq_true.1 checkRows_ok _ hmem

lemma tiny_facts : (classRow 904).2 ≠ [] ∧ ∀ e ∈ (classRow 904).2,
    0 < (resL.getD (e.1 - 1) (0, 1)).2 ∧
    (resL.getD (e.1 - 1) (0, 1)).2 ≤ 160 * (resL.getD (e.1 - 1) (0, 1)).1 ∧
    (resL.getD (e.1 - 1) (0, 1)).1 ≤ (resL.getD (e.1 - 1) (0, 1)).2 := by
  have h := checkTiny_ok
  unfold checkTiny at h
  rw [Bool.and_eq_true] at h
  refine ⟨?_, fun e he => ?_⟩
  · have := h.1; intro hnil; rw [hnil] at this; simp at this
  · have h2 := List.all_eq_true.1 h.2 e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact ⟨h2.1.1.2, h2.1.2, h2.2⟩

lemma mem_stypes {j i : ℕ} (h : i ∈ ((classRow j).2.map (·.1)).toFinset) :
    ∃ e ∈ (classRow j).2, e.1 = i := by
  rw [List.mem_toFinset, List.mem_map] at h; exact h

set_option maxRecDepth 100000 in
theorem tbl_WF : tbl.WF where
  b0 := by show q (bL.getD 0 (0, 1)) = 1; rw [hB.2.2.2.1]; unfold q; norm_num
  b1 := by show q (bL.getD 1 (0, 1)) = 1 / 2; rw [hB.2.2.2.2.1]; unfold q; norm_num
  banti := fun j hj => antiB_spec bL hB.1 j (by
    rw [hB.2.2.1]; have : j < 903 := hj; omega)
  M_ge := by show 1 ≤ 903; norm_num
  bM_pos := by show 0 < q (bL.getD 903 (0, 1)); rw [q_bM]; norm_num
  L_le := by show 342 ≤ 903; norm_num
  large_lo := by
    intro j hj2 hjL
    have hjL' : j ≤ 342 := hjL
    have h1 := (large_facts hj2 hjL').1
    have hpos := b_den_pos (j := j) (by omega)
    show 1 / 3 ≤ q (bL.getD j (0, 1))
    unfold q
    rw [le_div_iff₀ (by exact_mod_cast hpos)]
    have : ((bL.getD j (0, 1)).2 : ℝ) ≤ 3 * (bL.getD j (0, 1)).1 := by exact_mod_cast h1
    linarith
  stypes_ne := by
    intro j hjL hjM
    have hne := (small_facts (j := j) hjL hjM).1
    show (((classRow j).2.map (·.1)).toFinset).Nonempty
    rw [List.toFinset_nonempty_iff]
    exact fun h => hne (List.map_eq_nil_iff.1 h)
  stypes_ok := by
    intro j hjL hjM i hi
    have hjL' : 342 < j := hjL
    have hjM' : j ≤ 903 := hjM
    obtain ⟨e, he, rfl⟩ := mem_stypes hi
    obtain ⟨h1, h2⟩ := (small_facts hjL' hjM').2 e he
    refine ⟨h1, ?_⟩
    have hpos := b_den_pos (j := j - 1) (by omega)
    show (e.1 : ℝ) * q (bL.getD (j - 1) (0, 1)) ≤ 1
    unfold q
    rw [mul_div_assoc', div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast h2
  salpha_nonneg := fun j i => lookup_nonneg _ _
  salpha_sum := by
    intro j hjL hjM
    have hjM' : j ≤ 903 := hjM
    obtain ⟨hnd, hsum⟩ := rowOK_spec (row_facts (j := j) hjL (by omega))
    show ∑ i ∈ ((classRow j).2.map (·.1)).toFinset, lookup (classRow j).2 i = 1
    rw [sum_lookup _ hnd, hsum]
  d_pos := by
    intro j
    show 0 < (if 2 ≤ j ∧ j ≤ 342 then lookup (classRow j).2 2 else 1)
    split_ifs with hj
    · have h2 := (large_facts hj.1 hj.2).2
      unfold dOK at h2
      unfold lookup
      split at h2
      · rename_i e he
        rw [he]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        simp only [Option.map_some, Option.getD_some]
        unfold q
        exact div_pos (by exact_mod_cast h2.1.1) (by exact_mod_cast h2.2)
      · simp at h2
    · norm_num
  d_le := by
    intro j
    show (if 2 ≤ j ∧ j ≤ 342 then lookup (classRow j).2 2 else 1) ≤ 1
    split_ifs with hj
    · have h2 := (large_facts hj.1 hj.2).2
      unfold dOK at h2
      unfold lookup
      split at h2
      · rename_i e he
        rw [he]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        simp only [Option.map_some, Option.getD_some]
        unfold q
        rw [div_le_one (by exact_mod_cast h2.2)]
        exact_mod_cast h2.1.2
      · simp at h2
    · norm_num
  nb_ge := by show 1 ≤ 26; norm_num
  c0 := by
    show q (cL.getD 0 (0, 1)) = q (bL.getD 903 (0, 1))
    rw [hC.2.2.1, hB.2.2.2.2.2]
  canti := fun k hk => antiB_spec cL hC.1 k (by
    rw [hC.2.1]; have : k < 26 := hk; omega)
  cnb := by show q (cL.getD 26 (0, 1)) = 0; rw [hC.2.2.2]; unfold q; norm_num
  ttypes_ne := by
    show (((classRow 904).2.map (·.1)).toFinset).Nonempty
    rw [List.toFinset_nonempty_iff]
    exact fun h => tiny_facts.1 (List.map_eq_nil_iff.1 h)
  T_ok := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := mem_stypes hi
    obtain ⟨h2, h3, h4⟩ := tiny_facts.2 e he
    show q (bL.getD 903 (0, 1)) ≤ q (resL.getD (e.1 - 1) (0, 1)) ∧
      q (resL.getD (e.1 - 1) (0, 1)) ≤ 1
    rw [q_bM]
    unfold q
    constructor
    · rw [le_div_iff₀ (by exact_mod_cast h2)]
      have : ((resL.getD (e.1 - 1) (0, 1)).2 : ℝ) ≤ 160 * (resL.getD (e.1 - 1) (0, 1)).1 := by
        exact_mod_cast h3
      linarith
    · rw [div_le_one (by exact_mod_cast h2)]; exact_mod_cast h4
  talpha_nonneg := fun i => lookup_nonneg _ _
  talpha_sum := by
    obtain ⟨hnd, hsum⟩ := rowOK_spec (row_facts (j := 904) (by omega) le_rfl)
    show ∑ i ∈ ((classRow 904).2.map (·.1)).toFinset, lookup (classRow 904).2 i = 1
    rw [sum_lookup _ hnd, hsum]

/-! ## Consequences for the published C94 algorithm -/

/-- The published C94 v4 algorithm. -/
noncomputable def c94 : OnlineAlg := v4 tbl tbl_WF

/-- **Physical feasibility of the published C94 algorithm:** on every finite input every bin
has load at most one and the packing is a permutation of the input. -/
theorem c94_feasible : c94.Feasible := v4_feasible tbl tbl_WF

theorem c94_isPacking (I : List Item) : IsPacking I (c94.packing I) := v4_isPacking tbl tbl_WF I

/-- Separating threshold, bins ≤ total container charge, quota invariants and large-class
quota bounds for the published C94 algorithm on every finite input. -/
theorem c94_components (I : List Item) (E : Finset ℝ) :
    IsPacking I (c94.packing I) ∧
    (∃ t, t ∉ E ∧ 0 < t ∧ t < 1 / 2 ∧ ∀ w, 0 ≤ w → w ≤ 1 →
      (c94.cost I : ℝ) ≤ ((c94.run I).bins.map (binCharge t w)).sum) ∧
    QInv tbl (c94.run I) ∧
    (∀ j, tbl.d j * (c94.run I).nL j - 2 ≤ (c94.run I).pL j ∧
      ((c94.run I).pL j : ℝ) ≤ tbl.d j * (c94.run I).nL j) :=
  v4_certified_components tbl tbl_WF I E

/-! ## The binding-witness classes are read from the table -/

theorem row612 : (classRow 612).2 = [(2, 13338039, 58893049, 13338039),
    (3, 11390287, 58893049, 11390287), (7, 34164723, 58893049, 34164723)] := by decide +kernel

theorem row869 : (classRow 869).2 = [(37, 36959144768832, 162118664805509, 36959144768832),
    (38, 3170897823808, 162118664805509, 3170897823808),
    (39, 161971334976, 162118664805509, 161971334976),
    (43, 1961557234208, 162118664805509, 1961557234208),
    (44, 29234046321480, 162118664805509, 29234046321480),
    (57, 3632177701152, 162118664805509, 3632177701152),
    (64, 5525400056605, 162118664805509, 5525400056605),
    (66, 6399778204352, 162118664805509, 6399778204352),
    (133, 75073691360096, 162118664805509, 75073691360096)] := by decide +kernel

theorem bounds_binding : bL.getD 611 (0, 1) = (251, 2000) ∧ bL.getD 612 (0, 1) = (1, 8) ∧
    bL.getD 868 (0, 1) = (1, 133) ∧ bL.getD 869 (0, 1) = (1, 134) := by decide +kernel

/-- In the published table, class 612 is the small class `(1/8, 251/2000]` with types
`{2, 3, 7}` and class 869 is the small class `(1/134, 1/133]` with types
`{37, 38, 39, 43, 44, 57, 64, 66, 133}`; their shares are the ones used in
`Binding.class612_weight` / `Binding.class869_weight`. -/
theorem binding_classes :
    tbl.L < 612 ∧ tbl.b 612 = 1 / 8 ∧ tbl.ub 612 = 251 / 2000 ∧
    tbl.stypes 612 = {2, 3, 7} ∧
    tbl.salpha 612 2 = 13338039 / 58893049 ∧ tbl.salpha 612 3 = 11390287 / 58893049 ∧
    tbl.salpha 612 7 = 34164723 / 58893049 ∧
    tbl.L < 869 ∧ tbl.b 869 = 1 / 134 ∧ tbl.ub 869 = 1 / 133 ∧
    tbl.stypes 869 = {37, 38, 39, 43, 44, 57, 64, 66, 133} := by
  obtain ⟨h611, h612, h868, h869⟩ := bounds_binding
  refine ⟨by show 342 < 612; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, by show 342 < 869; norm_num, ?_, ?_, ?_⟩
  · show q (bL.getD 612 (0, 1)) = 1 / 8; rw [h612]; unfold q; norm_num
  · show q (bL.getD (612 - 1) (0, 1)) = 251 / 2000; rw [show 612 - 1 = 611 from rfl, h611]
    unfold q; norm_num
  · show ((classRow 612).2.map (·.1)).toFinset = {2, 3, 7}; rw [row612]; decide
  · show lookup (classRow 612).2 2 = _; rw [row612]; simp [lookup, q]
  · show lookup (classRow 612).2 3 = _; rw [row612]; simp [lookup, q]
  · show lookup (classRow 612).2 7 = _; rw [row612]; simp [lookup, q]
  · show q (bL.getD 869 (0, 1)) = 1 / 134; rw [h869]; unfold q; norm_num
  · show q (bL.getD (869 - 1) (0, 1)) = 1 / 133; rw [show 869 - 1 = 868 from rfl, h868]
    unfold q; norm_num
  · show ((classRow 869).2.map (·.1)).toFinset = {37, 38, 39, 43, 44, 57, 64, 66, 133}
    rw [row869]; decide

end C94.Cert
