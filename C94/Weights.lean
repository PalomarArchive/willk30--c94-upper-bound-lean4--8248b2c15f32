module

public import C94.Suffix
public import C94.ThresholdClass
public import C94.AnchorDiscount
public import C94.MainTheorem

/-!
# C94 — the row-dependent item weights, valid row parameters and the additive constant

(PROOF.md §§ "A separating threshold", "Quotas and basic classes", "The large class containing
the threshold", "What the actual pair reservation can certify".)

For a threshold `t` and row parameters `rp = (x, y, u, v, w, f, anchor)`:

* huge item of size `s`: the charge of its container, `1` if `s ≥ 1 - t`, else `w`;
* large class `j` with `b_j < t ≤ b_{j-1}` (the threshold class): `u` at size `≤ t`, else `v`;
* the eligible anchor class `j` (if any): `z_L = (1 - dβ)/(1 + d)`, plus `β` above
  `g = 1 - y - b_{j-1}`, with `β = (1 - w)(g - b_j)`;
* any other large class `j`: `((1-d) r₁ + d r₂)/(1+d)` with the endpoint charges
  `r₁ = charge(b_{j-1})`, `r₂ = charge(2 b_{j-1})`;
* small class `j`: `z_j = Σ α_i r_i / Σ i α_i` with `r_i = charge(i b_{j-1})`;
* tiny item of size `s`: `f · D · s` with `D = Σ α_i charge(T_i) / B`,
  `B = min_bands Σ α_i F_i(l,h)`, `F_i = max(T_i - h, l ⌊T_i/h⌋)`.

`RowValid τ t rp` collects the conditions on the row used by the accounting: `x < t < y`,
`0 ≤ u ≤ v ≤ 1`, `0 ≤ w ≤ 1`, `f ≥ 1`, the three dual inequalities when `t` lies in a large
class, and the eligibility conditions of the anchor class.  The table-wide constant is
`C(τ) = 14 + 6·#large + Σ_small L_j + 3·|tiny types|·#bands`.
-/

@[expose] public section

namespace C94

open Classical Finset

/-- Row parameters of the weighting (one row `(x, y)` of the dual/scenario table). -/
structure RowParams where
  x : ℝ
  y : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  f : ℝ
  anc : Option ℕ

namespace Table
variable (τ : Table)

/-- `t` lies in large class `j`. -/
def IsThr (t : ℝ) (j : ℕ) : Prop := 2 ≤ j ∧ j ≤ τ.L ∧ τ.b j < t ∧ t ≤ τ.ub j

/-- Charge of small type `i` of class `j`. -/
noncomputable def rS (t w : ℝ) (j i : ℕ) : ℝ := chargeOf t w (i * τ.ub j)
/-- Small-class item weight `z_j`. -/
noncomputable def zS (t w : ℝ) (j : ℕ) : ℝ :=
  (∑ i ∈ τ.stypes j, τ.salpha j i * τ.rS t w j i) / ∑ i ∈ τ.stypes j, (i : ℝ) * τ.salpha j i
/-- Charge of tiny type `i`. -/
noncomputable def rT (t w : ℝ) (i : ℕ) : ℝ := chargeOf t w (τ.T i)
/-- Closed-load guarantee `F_i(l,h) = max(T_i - h, l ⌊T_i/h⌋)` of band `k`. -/
noncomputable def Fband (k i : ℕ) : ℝ := max (τ.T i - τ.bandHi k) (τ.bandLo k * τ.tinyK k i)
/-- Average guaranteed load of band `k`. -/
noncomputable def bandAvg (k : ℕ) : ℝ := ∑ i ∈ τ.ttypes, τ.talpha i * τ.Fband k i
/-- `B = min_bands Σ α_i F_i`. -/
noncomputable def tinyB : ℝ :=
  if h : (Icc 1 τ.nb).Nonempty then (Icc 1 τ.nb).inf' h τ.bandAvg else 1
/-- Tiny density `D = Σ α_i r_i / B`. -/
noncomputable def tinyD (t w : ℝ) : ℝ := (∑ i ∈ τ.ttypes, τ.talpha i * τ.rT t w i) / τ.tinyB
/-- Endpoint charges of a large class. -/
noncomputable def r1 (t w : ℝ) (j : ℕ) : ℝ := chargeOf t w (τ.ub j)
noncomputable def r2 (t w : ℝ) (j : ℕ) : ℝ := chargeOf t w (2 * τ.ub j)
/-- Basic large-class item weight. -/
noncomputable def zL (t w : ℝ) (j : ℕ) : ℝ :=
  ((1 - τ.d j) * τ.r1 t w j + τ.d j * τ.r2 t w j) / (1 + τ.d j)
/-- Anchor split point `g = 1 - y - b_{j-1}`, discount `β = (1 - w)(g - b_j)`, and base weight. -/
noncomputable def ancG (y : ℝ) (j : ℕ) : ℝ := 1 - y - τ.ub j
noncomputable def ancB (y w : ℝ) (j : ℕ) : ℝ := (1 - w) * (τ.ancG y j - τ.b j)
noncomputable def zA (y w : ℝ) (j : ℕ) : ℝ := (1 - τ.d j * τ.ancB y w j) / (1 + τ.d j)

/-- Small-class deficit allowance `L_j = m - 1 + (J - 1 + Σ (J - i))/μ`. -/
noncomputable def Lsmall (j : ℕ) : ℝ :=
  if h : (τ.stypes j).Nonempty then
    ((τ.stypes j).card - 1 : ℝ) + ((((τ.stypes j).max' h : ℕ) : ℝ) - 1 +
      ∑ i ∈ τ.stypes j, ((((τ.stypes j).max' h : ℕ) : ℝ) - i)) /
      ∑ i ∈ τ.stypes j, (i : ℝ) * τ.salpha j i
  else 0

/-- **The table-wide additive constant** `14 + 6·#large + Σ_small L_j + 3·|tiny types|·#bands`. -/
noncomputable def Cconst : ℝ :=
  14 + 6 * ((Icc 2 τ.L).card : ℝ) + ∑ j ∈ Ioc τ.L τ.M, τ.Lsmall j +
    3 * (τ.ttypes.card : ℝ) * τ.nb

end Table

/-- **The item weight** of PROOF.md for threshold `t` and row parameters `rp`. -/
noncomputable def wt (τ : Table) (t : ℝ) (rp : RowParams) (x : Item) : ℝ :=
  if 1 / 2 < x.size then chargeOf t rp.w x.size
  else if τ.b τ.M < x.size then
    if τ.cls x.size ≤ τ.L then
      (if τ.IsThr t (τ.cls x.size) then (if x.size ≤ t then rp.u else rp.v)
       else if rp.anc = some (τ.cls x.size) then
         τ.zA rp.y rp.w (τ.cls x.size) +
           (if τ.ancG rp.y (τ.cls x.size) < x.size then τ.ancB rp.y rp.w (τ.cls x.size) else 0)
       else τ.zL t rp.w (τ.cls x.size))
    else τ.zS t rp.w (τ.cls x.size)
  else rp.f * τ.tinyD t rp.w * x.size

/-- **Valid row parameters at the threshold `t`.** -/
structure RowValid (τ : Table) (t : ℝ) (rp : RowParams) : Prop where
  xt : rp.x < t
  ty : t < rp.y
  u0 : 0 ≤ rp.u
  uv : rp.u ≤ rp.v
  v1 : rp.v ≤ 1
  w0 : 0 ≤ rp.w
  w1 : rp.w ≤ 1
  f1 : 1 ≤ rp.f
  dual : ∀ k, τ.IsThr t k →
    1 ≤ (1 + τ.d k) * rp.u + (1 - τ.d k) * rp.w ∧ 1 ≤ τ.d k * rp.u + rp.v ∧
    1 ≤ (1 - τ.d k) * rp.v + 2 * τ.d k * rp.u + τ.d k * (1 - rp.w)
  anc : ∀ j, rp.anc = some j → 2 ≤ j ∧ j ≤ τ.L ∧ rp.y ≤ 1 / 3 ∧ 1 - 2 * τ.ub j ≤ rp.x ∧
    τ.b j < τ.ancG rp.y j ∧ τ.ancG rp.y j < τ.ub j

/-! ## Classification of items -/

namespace Table.WF
variable {τ : Table} (hτ : τ.WF)
include hτ

lemma cls_eq {s : ℝ} {j : ℕ} (hj1 : 1 ≤ j) (hjM : j ≤ τ.M) (hb : τ.b j < s)
    (hu : s ≤ τ.ub j) : τ.cls s = j := by
  have hex : ∃ j, τ.b j < s := ⟨j, hb⟩
  unfold Table.cls; rw [dite_eq_left hex]
  rw [Nat.find_eq_iff]
  refine ⟨hb, fun n hn => ?_⟩
  have : τ.b (j - 1) ≤ τ.b n := hτ.b_anti (by omega) (by omega)
  unfold Table.ub at hu
  linarith

lemma b_le_half {j : ℕ} (hj : 1 ≤ j) (hjM : j ≤ τ.M) : τ.b j ≤ 1 / 2 := by
  rw [← hτ.b1]; exact hτ.b_anti hj hjM

lemma bM_le_b {j : ℕ} (hjM : j ≤ τ.M) : τ.b τ.M ≤ τ.b j := hτ.b_anti hjM le_rfl

/-- Weight of an item of large class `j`. -/
lemma wt_large (t : ℝ) (rp : RowParams) {y : Item} {j : ℕ} (hj2 : 2 ≤ j) (hjL : j ≤ τ.L)
    (hb : τ.b j < y.size) (hu : y.size ≤ τ.ub j) :
    wt τ t rp y = (if τ.IsThr t j then (if y.size ≤ t then rp.u else rp.v)
       else if rp.anc = some j then
         τ.zA rp.y rp.w j + (if τ.ancG rp.y j < y.size then τ.ancB rp.y rp.w j else 0)
       else τ.zL t rp.w j) := by
  have hjM : j ≤ τ.M := le_trans hjL hτ.L_le
  have h1 : ¬ 1 / 2 < y.size := by have := hτ.ub_le_half hj2 hjM; linarith
  have h2 : τ.b τ.M < y.size := lt_of_le_of_lt (hτ.bM_le_b hjM) hb
  have h3 := hτ.cls_eq (by omega) hjM hb hu
  unfold wt; rw [ite_eq_right h1, ite_eq_left h2, h3, ite_eq_left hjL]

/-- Weight of an item of small class `j`. -/
lemma wt_small (t : ℝ) (rp : RowParams) {y : Item} {j : ℕ} (hj2 : 2 ≤ j) (hjL : τ.L < j)
    (hjM : j ≤ τ.M) (hb : τ.b j < y.size) (hu : y.size ≤ τ.ub j) :
    wt τ t rp y = τ.zS t rp.w j := by
  have h1 : ¬ 1 / 2 < y.size := by have := hτ.ub_le_half hj2 hjM; linarith
  have h2 : τ.b τ.M < y.size := lt_of_le_of_lt (hτ.bM_le_b hjM) hb
  have h3 := hτ.cls_eq (by omega) hjM hb hu
  unfold wt; rw [ite_eq_right h1, ite_eq_left h2, h3, ite_eq_right (not_le.2 hjL)]

/-- Weight of a tiny item of band `k`. -/
lemma wt_tiny (t : ℝ) (rp : RowParams) {y : Item} {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ τ.nb)
    (hu : y.size ≤ τ.bandHi k) : wt τ t rp y = rp.f * τ.tinyD t rp.w * y.size := by
  have hH := hτ.bandHi_le_H hk1 hk
  have h1 : ¬ 1 / 2 < y.size := by
    have := hτ.b_le_half (j := τ.M) hτ.M_ge le_rfl; linarith
  have h2 : ¬ τ.b τ.M < y.size := by linarith
  unfold wt; rw [ite_eq_right h1, ite_eq_right h2]

omit hτ in
lemma wt_huge (t : ℝ) (rp : RowParams) {y : Item} (h : 1 / 2 < y.size) :
    wt τ t rp y = chargeOf t rp.w y.size := by
  unfold wt; rw [ite_eq_left h]

end Table.WF

/-! ## Basic facts about the parameters -/

lemma Table.tinyB_le {τ : Table} {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ τ.nb) :
    τ.tinyB ≤ τ.bandAvg k := by
  have hne : (Icc 1 τ.nb).Nonempty := ⟨k, mem_Icc.2 ⟨hk1, hk⟩⟩
  unfold Table.tinyB; rw [dite_eq_left hne]
  exact inf'_le _ (mem_Icc.2 ⟨hk1, hk⟩)

lemma Table.tinyD_nonneg {τ : Table} (hτ : τ.WF) (hB : 1 / 2 ≤ τ.tinyB) {t w : ℝ} (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) : 0 ≤ τ.tinyD t w := by
  unfold Table.tinyD
  apply div_nonneg _ (by linarith)
  exact sum_nonneg (fun i _ => mul_nonneg (hτ.talpha_nonneg i) (chargeOf_nonneg hw0 hw1))

lemma Table.tinyD_le_two {τ : Table} (hτ : τ.WF) (hB : 1 / 2 ≤ τ.tinyB) {t w : ℝ} (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) : τ.tinyD t w ≤ 2 := by
  unfold Table.tinyD
  have hρ : ∑ i ∈ τ.ttypes, τ.talpha i * τ.rT t w i ≤ 1 := by
    calc ∑ i ∈ τ.ttypes, τ.talpha i * τ.rT t w i ≤ ∑ i ∈ τ.ttypes, τ.talpha i :=
          sum_le_sum (fun i _ => by
            have := hτ.talpha_nonneg i
            have := chargeOf_le_one (t := t) (V := τ.T i) hw0 hw1
            unfold Table.rT; nlinarith)
      _ = 1 := hτ.talpha_sum
  rw [div_le_iff₀ (by linarith)]; linarith

end C94
