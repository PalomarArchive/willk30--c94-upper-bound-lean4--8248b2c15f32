module

public import C94.CertTable
public import C94.Accounting

/-!
# C94 — the published table: additive constant 7015, `B ≥ 1/2`, accounting and master theorem

Kernel-evaluated Boolean checkers over the generated certificate data (`decide +kernel`, no
`native_decide`) with soundness proofs:

* `checkL_ok` / `Lsmall_sum_le` : `Σ_{j=343}^{903} L_j ≤ 4253` in exact rational arithmetic
  (each `L_j = m - 1 + (J - 1 + Σ (J - i))/μ` is computed as an exact fraction from the share
  row, rounded up to a multiple of `10⁻⁶`, and the rounded values are summed);
* `checkTA_ok` / `tinyB_ge` : `Σ_i α_i T_i ≥ 81/160` for the tiny pool, hence every band has
  `Σ_i α_i F_i ≥ Σ_i α_i (T_i - h) ≥ 81/160 - 1/160 = 1/2`, so `B ≥ 1/2` and `D ≤ 2`;
* `c94_constant_le_7015` : `C(tbl) = 14 + 6·341 + Σ L_j + 3·9·26 ≤ 7015`;
* `c94_accounting` : `A(I) ≤ W(I) + 7015` for the published algorithm on every input,
  every separating threshold and every valid row;
* `c94_master` : with the finite pricing certificate (G2) as the only hypothesis,
  `A(I) ≤ R·OPT(I) + 7015` and the asymptotic ratio is at most `R`.
-/

@[expose] public section

namespace C94

open Classical

/-- **v4 master theorem.**  For every well-formed table with `B ≥ 1/2`, every finite endpoint
set `E` and every `R`: if the pricing certificate (G2) holds, then the v4 algorithm produces a
valid packing of every finite input with `A(I) ≤ R·OPT(I) + C(τ)`, and its asymptotic
competitive ratio is at most `R`.  The per-run accounting `A ≤ W + C` is proved
(`v4_accounting`), not assumed. -/
theorem v4_master (τ : Table) (hτ : τ.WF) (hB : 1 / 2 ≤ τ.tinyB) (E : Finset ℝ) (R : ℝ)
    (hG2 : ∀ t, t ∉ E → 0 < t → t < 1 / 2 → ∃ rp : RowParams, RowValid τ t rp ∧
      ∀ B : List Item, load B ≤ 1 → weightOf (wt τ t rp) B ≤ R) :
    (∀ I, IsPacking I ((v4 τ hτ).packing I)) ∧ (v4 τ hτ).AdditiveBound R τ.Cconst ∧
      (v4 τ hτ).asymptoticRatio ≤ (R : EReal) := by
  have hex := fun I => v4_accounting_exists τ hτ hB I E
  choose tI htE ht0 ht1 hacc using hex
  have hrow := fun I => hG2 (tI I) (htE I) (ht0 I) (ht1 I)
  choose rpI hvI hpI using hrow
  exact weighting_master (v4 τ hτ) (v4_feasible τ hτ) R τ.Cconst (fun I => wt τ (tI I) (rpI I))
    (fun I => hacc I (rpI I) (hvI I)) (fun I B hB' => hpI I B hB')

end C94

namespace C94.Cert

open Classical Finset

/-! ## Exact fractions -/

/-- `⌈a / b⌉` for `b > 0`. -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

lemma q_le_ceilDiv {a b : ℕ} (hb : 0 < b) (c : ℕ) (hc : 0 < c) :
    q (a, b) ≤ (ceilDiv (c * a) b : ℝ) / c := by
  unfold q ceilDiv
  have h1 : c * a ≤ (c * a + b - 1) / b * b := by
    have := Nat.lt_div_mul_add (a := c * a + b - 1) hb
    have h2 : c * a + b - 1 < (c * a + b - 1) / b * b + b := this
    omega
  simp only
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hc)]
  have : ((c * a : ℕ) : ℝ) ≤ (((c * a + b - 1) / b * b : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at this
  nlinarith

/-- Sum of a list of fractions. -/
def fsum : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 1)
  | p :: l => (p.1 * (fsum l).2 + (fsum l).1 * p.2, p.2 * (fsum l).2)

theorem fsum_spec : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, 0 < p.2) →
    0 < (fsum l).2 ∧ q (fsum l) = (l.map q).sum
  | [], _ => by simp [fsum, q]
  | p :: l, h => by
    obtain ⟨h1, h2⟩ := fsum_spec l (fun p' hp' => h p' (by simp [hp']))
    have hp := h p (by simp)
    refine ⟨Nat.mul_pos hp h1, ?_⟩
    simp only [fsum, List.map_cons, List.sum_cons, ← h2]
    unfold q
    push_cast
    field_simp

/-! ## Rows: lookups, maxima -/

def lmax (l : List ℕ) : ℕ := l.foldr max 0

lemma le_lmax : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ lmax l
  | [], x, hx => by simp at hx
  | a :: l, x, hx => by
    unfold lmax; simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (le_lmax l x hx) (le_max_right _ _)

lemma lmax_mem : ∀ (l : List ℕ), l ≠ [] → lmax l ∈ l
  | [], h => absurd rfl h
  | [a], _ => by show max a 0 ∈ [a]; rw [Nat.max_zero]; exact List.mem_singleton_self a
  | a :: b :: l, _ => by
    have ih := lmax_mem (b :: l) (by simp)
    unfold lmax at ih ⊢; simp only [List.foldr_cons] at ih ⊢
    rcases le_total a (max b (List.foldr max 0 l)) with h | h
    · rw [max_eq_right h]; exact List.mem_cons_of_mem _ ih
    · rw [max_eq_left h]; exact List.mem_cons_self

theorem sum_lookup_mul (f : ℕ → ℝ) : ∀ (r : List (ℕ × ℕ × ℕ × ℕ)), (r.map (·.1)).Nodup →
    ∑ i ∈ (r.map (·.1)).toFinset, f i * lookup r i = (r.map (fun e => f e.1 * q (e.2.1, e.2.2.1))).sum
  | [], _ => by simp
  | e :: r, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1), List.map_cons,
      List.sum_cons]
    have h1 : lookup (e :: r) e.1 = q (e.2.1, e.2.2.1) := by simp [lookup]
    have h2 : ∑ i ∈ (r.map (·.1)).toFinset, f i * lookup (e :: r) i =
        ∑ i ∈ (r.map (·.1)).toFinset, f i * lookup r i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hne : e.1 ≠ i := fun h => hnd.1 (h ▸ List.mem_toFinset.1 hi)
      simp [lookup, hne]
    rw [h1, h2, sum_lookup_mul f r hnd.2]

/-- A valid row stores its shares as `s / D`. -/
lemma row_share {g : ℕ × List (ℕ × ℕ × ℕ × ℕ)} (h : rowOK g = true) {e : ℕ × ℕ × ℕ × ℕ}
    (he : e ∈ g.2) : q (e.2.1, e.2.2.1) = (e.2.2.2 : ℝ) / g.1 := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hD, hall⟩, -⟩, -⟩ := h
  have he' := hall e he
  unfold q
  rw [div_eq_div_iff (by exact_mod_cast he'.1.ne') (by exact_mod_cast hD.ne')]
  exact_mod_cast he'.2

/-! ## Small-class allowances -/

/-- `L_j` as an exact fraction computed from a share row. -/
def Lfrac (g : ℕ × List (ℕ × ℕ × ℕ × ℕ)) : ℕ × ℕ :=
  ((g.2.length - 1) * (g.2.map (fun e => e.1 * e.2.2.2)).sum +
    (lmax (g.2.map (·.1)) - 1 + (g.2.length * lmax (g.2.map (·.1)) - (g.2.map (·.1)).sum)) * g.1,
   (g.2.map (fun e => e.1 * e.2.2.2)).sum)

def Lgood (g : ℕ × List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  decide (0 < (Lfrac g).2) && decide (1 ≤ g.2.length) && decide (1 ≤ lmax (g.2.map (·.1))) &&
  decide ((g.2.map (·.1)).sum ≤ g.2.length * lmax (g.2.map (·.1)))

def Lcost (r : ℕ × List (ℕ × ℕ × ℕ × ℕ)) : ℕ :=
  ceilDiv (1000000 * (Lfrac r).1) (Lfrac r).2

def checkL : Bool :=
  let rows := (propL.drop 341).take 561
  rows.all (fun g => Lgood g.2) &&
  Nat.ble (rows.map (fun g => Lcost g.2)).sum (4253 * 1000000)

theorem checkL_ok : checkL = true := by decide +kernel

/-- Soundness: the real allowance `L_j` of the published table equals the exact fraction. -/
theorem Lsmall_eq {j : ℕ} (hjL : 342 < j) (hjM : j ≤ 903) (hg : Lgood (classRow j) = true) :
    tbl.Lsmall j = q (Lfrac (classRow j)) := by
  set g := classRow j with hgdef
  have hrow : rowOK g = true := row_facts (j := j) hjL (by omega)
  obtain ⟨hnd, -⟩ := rowOK_spec hrow
  have hD : 0 < g.1 := by
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hrow; exact hrow.1.1.1
  simp only [Lgood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨hM, hm1⟩, hJ1⟩, hsJ⟩ := hg
  have hS : (tbl.stypes j).Nonempty := tbl_WF.stypes_ne j hjL hjM
  have hst : tbl.stypes j = (g.2.map (·.1)).toFinset := rfl
  have hne : g.2.map (·.1) ≠ [] := by
    intro h; rw [List.map_eq_nil_iff] at h; rw [h] at hm1; simp at hm1
  -- maximum
  have hmax : (tbl.stypes j).max' hS = lmax (g.2.map (·.1)) := by
    apply le_antisymm
    · apply Finset.max'_le; intro i hi; rw [hst, List.mem_toFinset] at hi; exact le_lmax _ i hi
    · apply Finset.le_max'; rw [hst, List.mem_toFinset]; exact lmax_mem _ hne
  -- cardinality
  have hcard : (tbl.stypes j).card = g.2.length := by
    rw [hst, List.toFinset_card_of_nodup hnd, List.length_map]
  -- the two sums
  set J := lmax (g.2.map (·.1))
  set M := (g.2.map (fun e => e.1 * e.2.2.2)).sum
  have hsum1 : ∑ i ∈ tbl.stypes j, ((J : ℝ) - i) =
      (g.2.length : ℝ) * (J : ℝ) - (((g.2.map (·.1)).sum : ℕ) : ℝ) := by
    rw [hst, List.sum_toFinset _ hnd, List.map_map]
    have : ∀ l : List (ℕ × ℕ × ℕ × ℕ), (l.map ((fun i : ℕ => (J : ℝ) - i) ∘ (·.1))).sum =
        (l.length : ℝ) * (J : ℝ) - (((l.map (·.1)).sum : ℕ) : ℝ) := by
      intro l; induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih,
          Function.comp]; push_cast; ring
    exact this g.2
  have hsum2 : ∑ i ∈ tbl.stypes j, (i : ℝ) * tbl.salpha j i = (M : ℝ) / g.1 := by
    show ∑ i ∈ (g.2.map (·.1)).toFinset, ((i : ℕ) : ℝ) * lookup g.2 i = _
    rw [sum_lookup_mul (fun i => (i : ℝ)) g.2 hnd]
    have : ∀ l : List (ℕ × ℕ × ℕ × ℕ), (∀ e ∈ l, e ∈ g.2) →
        (l.map (fun e => ((e.1 : ℕ) : ℝ) * q (e.2.1, e.2.2.1))).sum =
          (((l.map (fun e => e.1 * e.2.2.2)).sum : ℕ) : ℝ) / (g.1 : ℝ) := by
      intro l hl; induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih (fun e he => hl e (by simp [he])), row_share hrow (hl a (by simp))]
        push_cast; ring
    exact this g.2 (fun e he => he)
  unfold Table.Lsmall
  rw [dite_eq_left hS, hmax, hcard, hsum1, hsum2]
  have hLf : Lfrac g = ((g.2.length - 1) * M +
      (J - 1 + (g.2.length * J - (g.2.map (·.1)).sum)) * g.1, M) := rfl
  rw [hLf]
  unfold q
  simp only
  have hm1' : (1 : ℝ) ≤ g.2.length := by exact_mod_cast hm1
  have hJ1' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hDpos : (0 : ℝ) < g.1 := by exact_mod_cast hD
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_add,
    Nat.cast_sub hJ1, Nat.cast_sub hsJ, Nat.cast_mul]
  field_simp
  ring

/-- **`Σ_{small j} L_j ≤ 4253`** for the published table. -/
private lemma map_snd_comp {α β γ : Type*} (f : β → γ) (l : List (α × β)) :
    l.map (fun g => f g.2) = (l.map (·.2)).map f := by
  rw [List.map_map]; rfl

private lemma map_comp_fn {α β γ : Type*} (f : β → γ) (h : α → β) (l : List α) :
    l.map (fun j => f (h j)) = (l.map h).map f := by
  rw [List.map_map]; rfl

theorem Lsmall_sum_le : ∑ j ∈ Ioc 342 903, tbl.Lsmall j ≤ 4253 := by
  have h := checkL_ok
  unfold checkL at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hgood0, hsum⟩ := h
  have hrows_map : ((propL.drop 341).take 561).map (·.2) = (List.range' 343 561).map classRow := by
    apply List.ext_getElem
    · simp [hpropKeys.1]
    · intro i h1 h2
      have hi : i < 561 := by simpa using h2
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range']
      rw [classRow_eq_getElem (by omega) (by omega)]
      exact congrArg Prod.snd
        (getElem_idx_eq propL (by rw [hpropKeys.1]; omega) (by rw [hpropKeys.1]; omega) (by omega))
  have hgood : (List.range' 343 561).all (fun j => Lgood (classRow j)) = true := by
    have h0 : ((List.range' 343 561).map classRow).all Lgood = true := by
      rw [← hrows_map, List.all_map]
      exact hgood0
    rwa [List.all_map] at h0
  have hsum_raw := Nat.ble_eq.mp hsum
  rw [map_snd_comp Lcost _, hrows_map, ← map_comp_fn Lcost classRow _] at hsum_raw
  have hle : ∀ j ∈ Ioc 342 903, tbl.Lsmall j ≤
      (Lcost (classRow j) : ℝ) / 1000000 := by
    intro j hj
    obtain ⟨hjL, hjM⟩ := mem_Ioc.1 hj
    have hg := List.all_eq_true.1 hgood j (List.mem_range'_1.2 ⟨by omega, by omega⟩)
    rw [Lsmall_eq hjL hjM hg]
    have hpos : 0 < (Lfrac (classRow j)).2 := by
      simp only [Lgood, Bool.and_eq_true, decide_eq_true_eq] at hg; exact hg.1.1.1
    have := q_le_ceilDiv (a := (Lfrac (classRow j)).1) hpos 1000000 (by norm_num)
    simpa [Lcost] using this
  refine le_trans (Finset.sum_le_sum hle) ?_
  rw [← Finset.sum_div, div_le_iff₀ (by norm_num)]
  have e : ∑ j ∈ Ioc 342 903, (Lcost (classRow j) : ℝ) =
      (((List.range' 343 561).map (fun j => Lcost (classRow j))).sum : ℝ) := by
    rw [Nat.Ioc_eq_range', Nat.cast_list_sum, List.map_map]
    rfl
  rw [e]
  exact_mod_cast hsum_raw

/-! ## Tiny pool: `B ≥ 1/2` -/

/-- Terms `α_i T_i = s_i a_i / (D b_i)` of the tiny pool. -/
def taTerms : List (ℕ × ℕ) :=
  (classRow 904).2.map (fun e => (e.2.2.2 * (resL.getD (e.1 - 1) (0, 1)).1,
    (classRow 904).1 * (resL.getD (e.1 - 1) (0, 1)).2))

def checkTA : Bool :=
  taTerms.all (fun p => decide (0 < p.2)) && decide (81 * (fsum taTerms).2 ≤ 160 * (fsum taTerms).1) &&
  decide ((classRow 904).2.length = 9)

theorem checkTA_ok : checkTA = true := by decide +kernel

theorem talphaT_ge : (81 : ℝ) / 160 ≤ ∑ i ∈ tbl.ttypes, tbl.talpha i * tbl.T i := by
  have h := checkTA_ok
  simp only [checkTA, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hpos, hcmp⟩, -⟩ := h
  have hrow := row_facts (j := 904) (by omega) le_rfl
  obtain ⟨hnd, -⟩ := rowOK_spec hrow
  have hD : 0 < (classRow 904).1 := by
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hrow; exact hrow.1.1.1
  obtain ⟨hpos', hq⟩ := fsum_spec taTerms (fun p hp => hpos p hp)
  have hsum : ∑ i ∈ tbl.ttypes, tbl.talpha i * tbl.T i = (taTerms.map q).sum := by
    show ∑ i ∈ ((classRow 904).2.map (·.1)).toFinset, lookup (classRow 904).2 i *
      q (resL.getD (i - 1) (0, 1)) = _
    simp_rw [mul_comm (lookup _ _)]
    rw [sum_lookup_mul (fun i => q (resL.getD (i - 1) (0, 1))) _ hnd]
    unfold taTerms
    rw [List.map_map]
    apply list_sum_congr
    intro e he
    have hb := (tiny_facts.2 e he).1
    simp only [Function.comp]
    rw [row_share hrow he]
    unfold q; push_cast
    field_simp
  rw [hsum, ← hq]
  unfold q
  rw [le_div_iff₀ (by exact_mod_cast hpos')]
  have : ((81 * (fsum taTerms).2 : ℕ) : ℝ) ≤ ((160 * (fsum taTerms).1 : ℕ) : ℝ) := by
    exact_mod_cast hcmp
  push_cast at this; linarith

/-- **`B ≥ 1/2`** for the published table (so `D ≤ 2` on every row). -/
theorem tinyB_ge : 1 / 2 ≤ tbl.tinyB := by
  have hne : (Icc 1 tbl.nb).Nonempty := ⟨1, mem_Icc.2 ⟨le_rfl, tbl_WF.nb_ge⟩⟩
  unfold Table.tinyB; rw [dite_eq_left hne]
  apply Finset.le_inf'
  intro k hk
  obtain ⟨hk1, hkn⟩ := mem_Icc.1 hk
  have hH := tbl_WF.bandHi_le_H hk1 hkn
  have hbM : tbl.b tbl.M = 1 / 160 := q_bM
  unfold Table.bandAvg
  have h1 : ∑ i ∈ tbl.ttypes, tbl.talpha i * (tbl.T i - tbl.bandHi k) ≤
      ∑ i ∈ tbl.ttypes, tbl.talpha i * tbl.Fband k i := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (tbl_WF.talpha_nonneg i)
  have h2 : ∑ i ∈ tbl.ttypes, tbl.talpha i * (tbl.T i - tbl.bandHi k) =
      ∑ i ∈ tbl.ttypes, tbl.talpha i * tbl.T i - tbl.bandHi k := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, tbl_WF.talpha_sum, one_mul]
  have := talphaT_ge
  rw [hbM] at hH
  linarith

/-! ## Exact `B` lower bound across all 26 tiny bands -/

def bandMax (k : ℕ) (e : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ :=
  let t := resL.getD (e.1 - 1) (0, 1)
  let hi := cL.getD (k - 1) (0, 1)
  let lo := cL.getD k (0, 1)
  let c := (t.1 * hi.2) / (t.2 * hi.1)
  let optV := (t.1 * hi.2 - hi.1 * t.2, t.2 * hi.2)
  let optC := (lo.1 * c, lo.2)
  if optV.1 * optC.2 ≤ optC.1 * optV.2 then optC else optV

def bandTerms (k : ℕ) : List (ℕ × ℕ) :=
  (classRow 904).2.map (fun e => let m := bandMax k e; (e.2.2.2 * m.1, m.2))

def checkExactBand (k : ℕ) : Bool :=
  let t := bandTerms k
  t.all (fun p => decide (0 < p.2)) &&
  (classRow 904).2.all (fun e =>
    let rp := resL.getD (e.1 - 1) (0, 1)
    let hi := cL.getD (k - 1) (0, 1)
    let lo := cL.getD k (0, 1)
    decide (0 < hi.1) && decide (0 < hi.2) && decide (0 < lo.2) &&
    decide (0 < rp.2) && decide (hi.1 * rp.2 ≤ rp.1 * hi.2)) &&
  decide (1476182660244665564303158 * (classRow 904).1 * (fsum t).2 ≤
    2318291742624454596892229 * (fsum t).1)

def checkExactTB : Bool :=
  (List.range' 1 26).all checkExactBand

theorem checkExactTB_ok : checkExactTB = true := by decide +kernel

lemma floor_div_nat (a b c d : ℕ) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ⌊((a : ℝ) / b) / ((c : ℝ) / d)⌋₊ = (a * d) / (b * c) := by
  have hbc : 0 < b * c := Nat.mul_pos hb hc
  have h1 : ((a : ℝ) / b) / ((c : ℝ) / d) = ((a * d : ℕ) : ℝ) / ((b * c : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [h1, Nat.floor_eq_iff (by positivity)]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by exact_mod_cast hbc)]
    exact_mod_cast Nat.div_mul_le_self (a * d) (b * c)
  · rw [div_lt_iff₀ (by exact_mod_cast hbc)]
    have hlt : a * d < ((a * d) / (b * c) + 1) * (b * c) := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.lt_div_mul_add hbc
    exact_mod_cast hlt

theorem bandMax_eq {k : ℕ} (_hk1 : 1 ≤ k) (_hk26 : k ≤ 26)
    {e : ℕ × ℕ × ℕ × ℕ} (he : e ∈ (classRow 904).2) (hcb : checkExactBand k = true) :
    tbl.Fband k e.1 = q (bandMax k e) := by
  simp only [checkExactBand, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcb
  obtain ⟨⟨-, hinfo⟩, -⟩ := hcb
  obtain ⟨⟨⟨⟨hhi1, hhi2⟩, hlo2⟩, hrp2⟩, hle⟩ := hinfo e he
  set t := resL.getD (e.1 - 1) (0, 1)
  set hi := cL.getD (k - 1) (0, 1)
  set lo := cL.getD k (0, 1)
  have ht_eq : tbl.T e.1 = q t := rfl
  have hhi_eq : tbl.bandHi k = q hi := rfl
  have hlo_eq : tbl.bandLo k = q lo := rfl
  have htk : tbl.tinyK k e.1 = (t.1 * hi.2) / (t.2 * hi.1) := by
    unfold Table.tinyK
    rw [ht_eq, hhi_eq, q, q, floor_div_nat _ _ _ _ hrp2 hhi1 hhi2]
  have hsub : q t - q hi = q (t.1 * hi.2 - hi.1 * t.2, t.2 * hi.2) := by
    unfold q; simp only
    have hm : hi.1 * t.2 ≤ t.1 * hi.2 := hle
    have : ((t.1 * hi.2 - hi.1 * t.2 : ℕ) : ℝ) = (t.1 : ℝ) * hi.2 - (hi.1 : ℝ) * t.2 := by
      rw [Nat.cast_sub hm]; push_cast; ring
    rw [this]; field_simp; push_cast; ring
  have hmul : q lo * (((t.1 * hi.2) / (t.2 * hi.1) : ℕ) : ℝ) =
      q (lo.1 * ((t.1 * hi.2) / (t.2 * hi.1)), lo.2) := by
    unfold q; push_cast; ring
  unfold Table.Fband
  rw [ht_eq, hhi_eq, hlo_eq, htk, hsub, hmul]
  change max (q (t.1 * hi.2 - hi.1 * t.2, t.2 * hi.2))
      (q (lo.1 * ((t.1 * hi.2) / (t.2 * hi.1)), lo.2)) =
    q (if (t.1 * hi.2 - hi.1 * t.2) * lo.2 ≤
        (lo.1 * ((t.1 * hi.2) / (t.2 * hi.1))) * (t.2 * hi.2) then
      (lo.1 * ((t.1 * hi.2) / (t.2 * hi.1)), lo.2)
    else (t.1 * hi.2 - hi.1 * t.2, t.2 * hi.2))
  split_ifs with hcmp
  · refine max_eq_right ?_
    unfold q; simp only
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos hrp2 hhi2) (by exact_mod_cast hlo2)]
    exact_mod_cast hcmp
  · refine max_eq_left ?_
    unfold q; simp only
    rw [div_le_div_iff₀ (by exact_mod_cast hlo2) (by exact_mod_cast Nat.mul_pos hrp2 hhi2)]
    exact_mod_cast Nat.le_of_lt (not_le.1 hcmp)

/-- **Exact lower bound `B ≥ 1476182660244665564303158 / 2318291742624454596892229`**
for the published table `tbl`. -/
theorem tinyB_ge_exact :
    (1476182660244665564303158 : ℝ) / 2318291742624454596892229 ≤ tbl.tinyB := by
  have hne : (Icc 1 tbl.nb).Nonempty := ⟨1, mem_Icc.2 ⟨le_rfl, tbl_WF.nb_ge⟩⟩
  unfold Table.tinyB; rw [dite_eq_left hne]
  apply Finset.le_inf'
  intro k hk
  obtain ⟨hk1, hkn⟩ := mem_Icc.1 hk
  have hk26 : k ≤ 26 := hkn
  have htb : checkExactTB = true := checkExactTB_ok
  have hcb : checkExactBand k = true :=
    List.all_eq_true.1 htb k (List.mem_range'_1.2 ⟨hk1, by omega⟩)
  have hcb' := hcb
  simp only [checkExactBand, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcb'
  obtain ⟨⟨hpos, -⟩, hcmp⟩ := hcb'
  have hrow := row_facts (j := 904) (by omega) le_rfl
  obtain ⟨hnd, -⟩ := rowOK_spec hrow
  have hD : 0 < (classRow 904).1 := by
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hrow; exact hrow.1.1.1
  obtain ⟨hpos', hq⟩ := fsum_spec (bandTerms k) (fun p hp => hpos p hp)
  have hsum : tbl.bandAvg k = ((bandTerms k).map q).sum / ((classRow 904).1 : ℝ) := by
    unfold Table.bandAvg
    show ∑ i ∈ ((classRow 904).2.map (·.1)).toFinset, lookup (classRow 904).2 i *
        tbl.Fband k i = _
    simp_rw [mul_comm (lookup _ _)]
    rw [sum_lookup_mul (fun i => tbl.Fband k i) _ hnd]
    unfold bandTerms
    rw [List.map_map]
    have : ∀ l : List (ℕ × ℕ × ℕ × ℕ), (∀ e ∈ l, e ∈ (classRow 904).2) →
        (l.map (fun e => tbl.Fband k e.1 * q (e.2.1, e.2.2.1))).sum =
          (l.map (q ∘ (fun e => let m := bandMax k e; (e.2.2.2 * m.1, m.2)))).sum /
            ((classRow 904).1 : ℝ) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]
        rw [ih (fun e he => hl e (by simp [he])), row_share hrow (hl a (by simp)),
          bandMax_eq hk1 hk26 (hl a (by simp)) hcb]
        unfold q; simp only; push_cast; ring
    exact this _ (fun _ h => h)
  rw [hsum, ← hq]
  unfold q
  have hDpos : (0 : ℝ) < ((classRow 904).1 : ℝ) := by exact_mod_cast hD
  have hSpos : (0 : ℝ) < ((fsum (bandTerms k)).2 : ℝ) := by exact_mod_cast hpos'
  rw [div_div, div_le_div_iff₀ (by positivity) (mul_pos hSpos hDpos)]
  have hcmp' : ((1476182660244665564303158 * (classRow 904).1 * (fsum (bandTerms k)).2 : ℕ) : ℝ) ≤
      ((2318291742624454596892229 * (fsum (bandTerms k)).1 : ℕ) : ℝ) := by
    exact_mod_cast hcmp
  push_cast at hcmp'; linarith

lemma ttypes_card : tbl.ttypes.card = 9 := by
  have h := checkTA_ok
  simp only [checkTA, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hnd, -⟩ := rowOK_spec (row_facts (j := 904) (by omega) le_rfl)
  show (((classRow 904).2.map (·.1)).toFinset).card = 9
  rw [List.toFinset_card_of_nodup hnd, List.length_map, h.2]

/-- **The additive constant of the published table:** `C(tbl) ≤ 7015`
(`14 + 6·341 + Σ L_j + 3·9·26` with `Σ L_j ≤ 4253`). -/
theorem c94_constant_le_7015 : tbl.Cconst ≤ 7015 := by
  unfold Table.Cconst
  have h1 : (Icc 2 tbl.L).card = 341 := by show (Icc 2 342).card = 341; simp
  have h2 : tbl.nb = 26 := rfl
  have h3 : tbl.M = 903 := rfl
  have h4 : tbl.L = 342 := rfl
  rw [h1, ttypes_card, h2, h3, h4]
  have := Lsmall_sum_le
  push_cast
  linarith

/-! ## Accounting and master theorem for the published algorithm -/

/-- **Accounting for the published C94 algorithm:** for every finite input, every threshold
`t ∈ (0, 1/2)` separating the final lone bins and every valid row at `t`,
`A(I) ≤ Σ_{x∈I} wt(x) + 7015`. -/
theorem c94_accounting (I : List Item) (t : ℝ) (ht0 : 0 < t)
    (hsep : ∀ B ∈ (c94.run I).bins, B.partner = none →
      (1 / 2 < B.main.res → 1 - B.main.res < t) ∧ (¬ 1 / 2 < B.main.res → t < B.main.res))
    (rp : RowParams) (hv : RowValid tbl t rp) :
    (c94.cost I : ℝ) ≤ weightOf (wt tbl t rp) I + 7015 := by
  have := v4_accounting tbl tbl_WF tinyB_ge I t ht0 hsep rp hv
  have h7 := c94_constant_le_7015
  change (c94.cost I : ℝ) ≤ _ at this
  linarith

/-- Existence form of `c94_accounting`: every input has such a threshold avoiding any finite
endpoint set. -/
theorem c94_accounting_exists (I : List Item) (E : Finset ℝ) :
    ∃ t, t ∉ E ∧ 0 < t ∧ t < 1 / 2 ∧ ∀ rp, RowValid tbl t rp →
      (c94.cost I : ℝ) ≤ weightOf (wt tbl t rp) I + 7015 := by
  obtain ⟨t, htE, ht0, ht1, hsep⟩ := v4_threshold tbl tbl_WF I E
  exact ⟨t, htE, ht0, ht1, fun rp hv => c94_accounting I t ht0 hsep rp hv⟩

/-- **Master theorem for the published C94 algorithm.**  The only hypothesis is the finite
pricing certificate (G2): for every threshold outside the scenario endpoints `E`, the
certificate supplies valid row parameters under which every feasible bin weighs at most `R`.
Then every finite input is packed validly with `A(I) ≤ R·OPT(I) + 7015`, and the asymptotic
competitive ratio is at most `R`. -/
theorem c94_master (E : Finset ℝ) (R : ℝ)
    (hG2 : ∀ t, t ∉ E → 0 < t → t < 1 / 2 → ∃ rp : RowParams, RowValid tbl t rp ∧
      ∀ B : List Item, load B ≤ 1 → weightOf (wt tbl t rp) B ≤ R) :
    (∀ I, IsPacking I (c94.packing I)) ∧ c94.AdditiveBound R 7015 ∧
      c94.asymptoticRatio ≤ (R : EReal) := by
  obtain ⟨h1, h2, h3⟩ := v4_master tbl tbl_WF tinyB_ge E R hG2
  refine ⟨h1, fun I => ?_, h3⟩
  have := h2 I
  have h7 := c94_constant_le_7015
  change (c94.cost I : ℝ) ≤ _ at this
  linarith

end C94.Cert
