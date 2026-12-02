module

public import C94.Accounting

/-!
# C94 — the v4 master theorem with the accounting discharged

The only hypothesis left is the finite pricing certificate (G2):

`hG2 : ∀ t ∉ E, 0 < t < 1/2 → ∃ rp, RowValid τ t rp ∧ ∀ feasible bin B, weight(B) ≤ R`,

i.e. for every threshold avoiding the finitely many scenario endpoints `E` the certificate
supplies valid row parameters (its row `(x, y) ∋ t`, the dual point `(u, v, w)`, the tiny
factor and the eligible anchor class) under which every bin of load at most one has weight at
most `R`.  This is the statement checked row by row (2,322 rows) by the two external exact
checkers; `bin_weight_le_of_pricing` reduces it to the finite proxy knapsacks.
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
