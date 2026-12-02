module

public import C94.QuotaMachine

/-!
# C94 — exact offline pricing and the weighting master theorem
(PROOF.md §§ "Exact offline pricing", "Fixed-table lower certificate", closing paragraph of
"The large class containing the threshold")

* `pricing_bound` : the proxy/fractional-tiny pricing reduction.  If every non-tiny item of a
  bin has a proxy of strictly smaller size and at least its weight, and every tiny item has
  weight at most `D · size`, then the bin's weight is at most
  `c·D + Σ_j m_j (h_j - D s_j)` for the proxy multiplicities `m`, which are strictly feasible
  (`Σ m_j s_j < c`) unless no proxy occurs.  Hence any bound on the finite knapsack
  `max_{m strictly feasible} Σ m_j (h_j - D s_j)` bounds every bin.
* `bin_weight_le_of_pricing` : the two v4 families — huge-bin offset one with capacity `y`,
  ordinary bins offset zero with capacity one — give `weight(bin) ≤ R` for every feasible bin.
* `weighting_master` : if the online accounting gives `A(I) ≤ W(I) + C` and every feasible
  bin has weight `≤ R`, then `A(I) ≤ R·OPT(I) + C` for every finite input and the asymptotic
  competitive ratio is at most `R`.
-/

@[expose] public section

namespace C94

open Finset

/-- Weight of a list of items. -/
def weightOf (wt : Item → ℝ) (B : List Item) : ℝ := (B.map wt).sum

lemma weightOf_perm (wt : Item → ℝ) {B B' : List Item} (h : B.Perm B') :
    weightOf wt B = weightOf wt B' := (h.map wt).sum_eq

lemma weightOf_flatten (wt : Item → ℝ) (P : List (List Item)) :
    weightOf wt P.flatten = (P.map (weightOf wt)).sum := by
  induction P with
  | nil => simp [weightOf]
  | cons b P ih => simp [weightOf, List.flatten_cons] at *; rw [ih]

/-! ## The pricing reduction -/

section Pricing

variable {ι : Type*} [DecidableEq ι]

/-- Proxy multiplicities of a bin. -/
def proxyCount (prox : Item → Option ι) (B : List Item) (j : ι) : ℕ :=
  (B.filter (fun x => prox x = some j)).length

lemma proxyCount_cons (prox : Item → Option ι) (x : Item) (B : List Item) (j : ι) :
    proxyCount prox (x :: B) j = proxyCount prox B j + (if prox x = some j then 1 else 0) := by
  unfold proxyCount
  by_cases h : prox x = some j <;> simp [h]

/-- Core of the pricing reduction, by induction on the bin. -/
theorem pricing_core (Ty : Finset ι) (ps ph : ι → ℝ) (prox : Item → Option ι) (D : ℝ)
    (wt : Item → ℝ) (hD : 0 ≤ D)
    (htiny : ∀ x, prox x = none → wt x ≤ D * x.size)
    (hdisc : ∀ x j, prox x = some j → j ∈ Ty ∧ ps j < x.size ∧ wt x ≤ ph j)
    (B : List Item) :
    weightOf wt B ≤ D * load B + ∑ j ∈ Ty, (proxyCount prox B j : ℝ) * (ph j - D * ps j) ∧
    (∑ j ∈ Ty, (proxyCount prox B j : ℝ) * ps j) ≤ load B ∧
    ((∃ x ∈ B, (prox x).isSome) → (∑ j ∈ Ty, (proxyCount prox B j : ℝ) * ps j) < load B) := by
  induction B with
  | nil => simp [weightOf, proxyCount]
  | cons x B ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have hsplit : ∀ f : ι → ℝ, ∑ j ∈ Ty, (proxyCount prox (x :: B) j : ℝ) * f j =
        ∑ j ∈ Ty, (proxyCount prox B j : ℝ) * f j +
          ∑ j ∈ Ty, (if prox x = some j then f j else 0) := by
      intro f
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [proxyCount_cons]; split_ifs <;> push_cast <;> ring
    rw [hsplit, hsplit]
    simp only [weightOf, List.map_cons, List.sum_cons, load_cons] at ih1 ⊢
    have hxpos := x.pos
    cases hpx : prox x with
    | none =>
      simp only [reduceCtorEq, ite_false, Finset.sum_const_zero, add_zero]
      have := htiny x hpx
      refine ⟨by nlinarith, by linarith, ?_⟩
      rintro ⟨y, hy, hys⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [hpx] at hys; simp at hys
      · have := ih3 ⟨y, hy, hys⟩; linarith
    | some j₀ =>
      obtain ⟨hj₀, hps, hwt⟩ := hdisc x j₀ hpx
      have hsum : ∀ f : ι → ℝ, ∑ j ∈ Ty, (if some j₀ = some j then f j else 0) = f j₀ := by
        intro f
        simp only [Option.some.injEq]
        rw [Finset.sum_ite_eq Ty j₀ f, ite_eq_left hj₀]
      rw [hsum, hsum]
      refine ⟨?_, by linarith, fun _ => by linarith⟩
      have : D * ps j₀ ≤ D * x.size := mul_le_mul_of_nonneg_left hps.le hD
      linarith

/-- **Pricing reduction.**  If the bin has load at most `c`, then its weight is at most
`c·D + K`, where `K` bounds the proxy knapsack over all strictly feasible multiplicities
(`Σ m_j s_j < c`) and the empty multiplicity. -/
theorem pricing_bound (Ty : Finset ι) (ps ph : ι → ℝ) (prox : Item → Option ι) (D c K : ℝ)
    (wt : Item → ℝ) (hD : 0 ≤ D)
    (htiny : ∀ x, prox x = none → wt x ≤ D * x.size)
    (hdisc : ∀ x j, prox x = some j → j ∈ Ty ∧ ps j < x.size ∧ wt x ≤ ph j)
    (hknap : ∀ m : ι → ℕ, ((∀ j ∈ Ty, m j = 0) ∨ (∑ j ∈ Ty, (m j : ℝ) * ps j) < c) →
      ∑ j ∈ Ty, (m j : ℝ) * (ph j - D * ps j) ≤ K)
    (B : List Item) (hB : load B ≤ c) :
    weightOf wt B ≤ c * D + K := by
  obtain ⟨h1, -, h3⟩ := pricing_core Ty ps ph prox D wt hD htiny hdisc B
  have hfeas : (∀ j ∈ Ty, proxyCount prox B j = 0) ∨
      (∑ j ∈ Ty, (proxyCount prox B j : ℝ) * ps j) < c := by
    by_cases hany : ∃ x ∈ B, (prox x).isSome
    · exact Or.inr (lt_of_lt_of_le (h3 hany) hB)
    · left
      intro j _
      unfold proxyCount
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx hpx
      exact hany ⟨x, hx, by simp at hpx; simp [hpx]⟩
  have hK := hknap (proxyCount prox B) (by
    rcases hfeas with h | h
    · exact Or.inl h
    · exact Or.inr h)
  have : D * load B ≤ D * c := mul_le_mul_of_nonneg_left hB hD
  linarith

end Pricing

/-- **Two-family bin bound (v4 offline pricing).**  Let `t < y` and `t ≤ 1/2`.
* Ordinary family (capacity `1`, offset `0`): every item of size `< 1 - t` has a proxy in
  family 1 (huge items: proxy size `1/2`), and `D + K₁ ≤ R`.
* Huge-bin family (capacity `y`, offset `1`): an item of size `≥ 1 - t` has weight `≤ 1`;
  every item of size `≤ t` has a proxy in family 2; and `1 + y D + K₂ ≤ R`.
Then every feasible bin has weight at most `R`. -/
theorem bin_weight_le_of_pricing {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (wt : Item → ℝ) (t y D R : ℝ) (hty : t < y) (hD : 0 ≤ D)
    -- ordinary family
    (Ty₁ : Finset ι₁) (ps₁ ph₁ : ι₁ → ℝ) (prox₁ : Item → Option ι₁) (K₁ : ℝ)
    (htiny₁ : ∀ x, x.size < 1 - t → prox₁ x = none → wt x ≤ D * x.size)
    (hdisc₁ : ∀ x j, x.size < 1 - t → prox₁ x = some j → j ∈ Ty₁ ∧ ps₁ j < x.size ∧ wt x ≤ ph₁ j)
    (hknap₁ : ∀ m : ι₁ → ℕ, ((∀ j ∈ Ty₁, m j = 0) ∨ (∑ j ∈ Ty₁, (m j : ℝ) * ps₁ j) < 1) →
      ∑ j ∈ Ty₁, (m j : ℝ) * (ph₁ j - D * ps₁ j) ≤ K₁)
    (hR₁ : D + K₁ ≤ R)
    -- huge-bin family
    (hbig : ∀ x, 1 - t ≤ x.size → wt x ≤ 1)
    (Ty₂ : Finset ι₂) (ps₂ ph₂ : ι₂ → ℝ) (prox₂ : Item → Option ι₂) (K₂ : ℝ)
    (htiny₂ : ∀ x, x.size ≤ t → prox₂ x = none → wt x ≤ D * x.size)
    (hdisc₂ : ∀ x j, x.size ≤ t → prox₂ x = some j → j ∈ Ty₂ ∧ ps₂ j < x.size ∧ wt x ≤ ph₂ j)
    (hknap₂ : ∀ m : ι₂ → ℕ, ((∀ j ∈ Ty₂, m j = 0) ∨ (∑ j ∈ Ty₂, (m j : ℝ) * ps₂ j) < y) →
      ∑ j ∈ Ty₂, (m j : ℝ) * (ph₂ j - D * ps₂ j) ≤ K₂)
    (hR₂ : 1 + y * D + K₂ ≤ R)
    (B : List Item) (hB : load B ≤ 1) : weightOf wt B ≤ R := by
  by_cases hx : ∃ x₀ ∈ B, 1 - t ≤ x₀.size
  · obtain ⟨x₀, hx₀, hbig₀⟩ := hx
    have hperm := List.perm_cons_erase hx₀
    have hrest : load (B.erase x₀) ≤ t := by
      have := load_perm hperm; rw [load_cons] at this; linarith
    have hsmall : ∀ x ∈ B.erase x₀, x.size ≤ t := by
      intro x hx
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hx
      have : x.size ≤ load (B.erase x₀) := by
        rw [hsplit]; simp only [load_append, load_cons]
        linarith [load_nonneg pre, load_nonneg post]
      linarith
    -- restrict family 2 to the items of the rest
    let prox₂' : Item → Option ι₂ := fun x => if x.size ≤ t then prox₂ x else none
    let wt' : Item → ℝ := fun x => if x.size ≤ t then wt x else D * x.size
    have hrestw := pricing_bound Ty₂ ps₂ ph₂ prox₂' D y K₂ wt' hD
      (fun x hx => by
        simp only [prox₂', wt'] at hx ⊢
        split_ifs at hx ⊢ with h
        · exact htiny₂ x h hx
        · exact le_rfl)
      (fun x j hx => by
        simp only [prox₂', wt'] at hx ⊢
        split_ifs at hx ⊢ with h
        exact hdisc₂ x j h hx)
      hknap₂ (B.erase x₀) (by linarith)
    have heq : weightOf wt' (B.erase x₀) = weightOf wt (B.erase x₀) := by
      unfold weightOf; congr 1
      apply List.map_congr_left
      intro x hx; simp only [wt', ite_eq_left (hsmall x hx)]
    rw [weightOf_perm wt hperm]
    simp only [weightOf, List.map_cons, List.sum_cons]
    have := hbig x₀ hbig₀
    unfold weightOf at heq hrestw
    linarith
  · push Not at hx
    have hall := hx
    let prox₁' : Item → Option ι₁ := fun x => if x.size < 1 - t then prox₁ x else none
    let wt' : Item → ℝ := fun x => if x.size < 1 - t then wt x else D * x.size
    have h := pricing_bound Ty₁ ps₁ ph₁ prox₁' D 1 K₁ wt' hD
      (fun x hx => by
        simp only [prox₁', wt'] at hx ⊢
        split_ifs at hx ⊢ with h
        · exact htiny₁ x h hx
        · exact le_rfl)
      (fun x j hx => by
        simp only [prox₁', wt'] at hx ⊢
        split_ifs at hx ⊢ with h
        exact hdisc₁ x j h hx)
      hknap₁ B hB
    have heq : weightOf wt' B = weightOf wt B := by
      unfold weightOf; congr 1
      apply List.map_congr_left
      intro x hx'; simp only [wt', ite_eq_left (hall x hx')]
    linarith

/-! ## The master theorem -/

/-- **Weighting master theorem.**  Let `A` be a deterministic online algorithm that never
overfills a bin.  Suppose its run on every input `I` is covered by item weights `wt I`
(`A(I) ≤ Σ_{x∈I} wt I x + C`; the weight may depend on the run, e.g. through the separating
threshold) and every feasible bin has weight at most `R` under every such weighting.  Then for
every finite input the algorithm produces a valid packing with `A(I) ≤ R·OPT(I) + C`, and the
asymptotic competitive ratio is at most `R`. -/
theorem weighting_master (A : OnlineAlg) (hA : A.Feasible) (R C : ℝ)
    (wt : List Item → Item → ℝ)
    (hcharge : ∀ I, (A.cost I : ℝ) ≤ weightOf (wt I) I + C)
    (hbin : ∀ I (B : List Item), load B ≤ 1 → weightOf (wt I) B ≤ R) :
    (∀ I, IsPacking I (A.packing I)) ∧ A.AdditiveBound R C ∧ A.asymptoticRatio ≤ (R : EReal) := by
  have hadd : A.AdditiveBound R C := by
    intro I
    obtain ⟨P, ⟨hfit, hperm⟩, hlen⟩ := OPT_spec I
    have hW : weightOf (wt I) I ≤ R * OPT I := by
      rw [← weightOf_perm _ hperm, weightOf_flatten, ← hlen]
      have := List.sum_le_length_nsmul (P.map (weightOf (wt I))) R (by
        intro r hr; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr; exact hbin I b (hfit b hb))
      simpa [mul_comm] using this
    linarith [hcharge I]
  exact ⟨A.isPacking hA, hadd, A.asymptoticRatio_le_of_additive hadd⟩

/-- The master theorem combined with the two-family pricing: if every input has a
weighting row for which the online accounting holds and the two proxy knapsacks are bounded,
the additive bound and the ratio bound follow. -/
theorem master_from_pricing (A : OnlineAlg) (hA : A.Feasible) (R C : ℝ)
    (wt : List Item → Item → ℝ)
    (hcharge : ∀ I, (A.cost I : ℝ) ≤ weightOf (wt I) I + C)
    (hprice : ∀ I (B : List Item), load B ≤ 1 → weightOf (wt I) B ≤ R) :
    ∀ I, IsPacking I (A.packing I) ∧ (A.cost I : ℝ) ≤ R * OPT I + C := by
  obtain ⟨h1, h2, -⟩ := weighting_master A hA R C wt hcharge hprice
  exact fun I => ⟨h1 I, h2 I⟩

/-! ## The v4 instance -/

/-- **Everything proved about the concrete v4 run on an arbitrary finite input**, for any
well-formed table: a valid packing; at termination a separating threshold `t ∈ (0,1/2)`
avoiding any finite endpoint set, for which (with any `w ∈ [0,1]`) the bin count is at most
the total container charge; the ordinary-pool quota deviations `e_i ≤ 1`; and the large-class
quota bounds `dn - 2 ≤ P ≤ dn`. -/
theorem v4_certified_components (τ : Table) (hτ : τ.WF) (I : List Item) (E : Finset ℝ) :
    IsPacking I ((v4 τ hτ).packing I) ∧
    (∃ t, t ∉ E ∧ 0 < t ∧ t < 1 / 2 ∧ ∀ w, 0 ≤ w → w ≤ 1 →
      ((v4 τ hτ).cost I : ℝ) ≤ (((v4 τ hτ).run I).bins.map (binCharge t w)).sum) ∧
    QInv τ ((v4 τ hτ).run I) ∧
    (∀ j, τ.d j * ((v4 τ hτ).run I).nL j - 2 ≤ ((v4 τ hτ).run I).pL j ∧
      (((v4 τ hτ).run I).pL j : ℝ) ≤ τ.d j * ((v4 τ hτ).run I).nL j) := by
  refine ⟨v4_isPacking τ hτ I, v4_cost_le_charge_exists τ hτ I E, v4_quota τ hτ I, fun j => ?_⟩
  obtain ⟨h1, h2, -, -⟩ := v4_large_quota τ hτ I j
  exact ⟨h1, h2⟩

end C94
