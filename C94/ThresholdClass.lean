module

public import C94.Charging

/-!
# C94 — the large class containing the threshold (PROOF.md § "The large class containing
the threshold")

`threshold_potential` is the exact final estimate `Φ ≥ n - 14` from the suffix argument,
for every dual point `(u, v, w)` satisfying the three verified inequalities and every real `d`
(in particular `a = 1 - d = 0` is included), and all counts satisfying the suffix bounds.
(Lean shows that the hypotheses `0 ≤ u`, `0 ≤ d ≤ 1` used in the prose are not needed.)
`suffix_counts` derives the bounds `S - S₀ ≤ a z + 2` and `P - P₀ ≥ d z - 2` from the
large-class quota invariant `0 ≤ d n - P ≤ 2` at the two instants.
-/

@[expose] public section

namespace C94

/-- The bracket `a v + d (2u + p)` with `p = min(v - u, 1 - w)` is at least one. -/
lemma threshold_bracket {u v w d : ℝ}
    (dual2 : 1 ≤ d * u + v) (dual3 : 1 ≤ (1 - d) * v + 2 * d * u + d * (1 - w)) :
    1 ≤ (1 - d) * v + d * (2 * u + min (v - u) (1 - w)) := by
  rcases min_choice (v - u) (1 - w) with h | h <;> rw [h] <;> nlinarith

/-- From the quota invariant at times `τ` and the end: `S - S₀ ≤ a z + 2` and
`P - P₀ ≥ d z - 2`, where `z = n - n₀`. -/
theorem suffix_counts {d n₀ P₀ n P : ℝ}
    (h0hi : P₀ ≤ d * n₀) (hlo : d * n - 2 ≤ P) :
    (n - P) - (n₀ - P₀) ≤ (1 - d) * (n - n₀) + 2 ∧ d * (n - n₀) - 2 ≤ P - P₀ := by
  constructor <;> nlinarith

/-- **Threshold-class potential.**  With `u ≤ v ≤ 1`, `0 ≤ w ≤ 1`,
`a = 1 - d` and the verified inequalities
`(1+d)u + aw ≥ 1`, `du + v ≥ 1`, `av + 2du + d(1-w) ≥ 1`;
`S = n - P` with `dn - 2 ≤ P ≤ dn`; suffix length `0 ≤ z ≤ n`; `0 ≤ m ≤ az + 2`;
`K ≥ max(0, dz - 2)`; and
`Φ ≥ 2uP + (u+w)S + (v-u-w)m + pK - 4u` with `p = min(v-u, 1-w)`,
we get `Φ ≥ n - 14`. -/
theorem threshold_potential {u v w d n P S m K z Φ : ℝ}
    (huv : u ≤ v) (hv1 : v ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (dual1 : 1 ≤ (1 + d) * u + (1 - d) * w) (dual2 : 1 ≤ d * u + v)
    (dual3 : 1 ≤ (1 - d) * v + 2 * d * u + d * (1 - w))
    (hS : S = n - P) (hPlo : d * n - 2 ≤ P) (hPhi : P ≤ d * n)
    (hz0 : 0 ≤ z) (hzn : z ≤ n) (hm0 : 0 ≤ m) (hm : m ≤ (1 - d) * z + 2)
    (hK0 : 0 ≤ K) (hK : d * z - 2 ≤ K)
    (hΦ : 2 * u * P + (u + w) * S + (v - u - w) * m + min (v - u) (1 - w) * K - 4 * u ≤ Φ) :
    n - 14 ≤ Φ := by
  set p := min (v - u) (1 - w) with hp
  have hp0 : 0 ≤ p := le_min (by linarith) (by linarith)
  have hp1 : p ≤ 1 - w := min_le_right _ _
  set A₀ := 2 * u * d + (u + w) * (1 - d) with hA₀
  have hA₀1 : 1 ≤ A₀ := by rw [hA₀]; nlinarith
  have hn0 : 0 ≤ n := le_trans hz0 hzn
  -- the first two terms are at least `n A₀ - 2`
  have hfirst : n * A₀ - 2 ≤ 2 * u * P + (u + w) * S := by
    rw [hS]
    rcases le_total w u with hwu | hwu
    · have : (u - w) * (d * n - 2) ≤ (u - w) * P :=
        mul_le_mul_of_nonneg_left hPlo (by linarith)
      rw [hA₀]; nlinarith
    · have : (u - w) * (d * n) ≤ (u - w) * P :=
        mul_le_mul_of_nonpos_left hPhi (by linarith)
      rw [hA₀]; nlinarith
  have hnA : n ≤ n * A₀ := by nlinarith
  rcases le_or_gt 0 (v - u - w) with hc | hc
  · -- `v - u - w ≥ 0`: the remaining terms are nonnegative
    have : 0 ≤ (v - u - w) * m := mul_nonneg hc hm0
    have : 0 ≤ p * K := mul_nonneg hp0 hK0
    nlinarith
  · -- otherwise substitute the bounds for `m` and `K`
    have hmK : (v - u - w) * ((1 - d) * z + 2) ≤ (v - u - w) * m :=
      mul_le_mul_of_nonpos_left hm hc.le
    have hKK : p * (d * z - 2) ≤ p * K := mul_le_mul_of_nonneg_left hK hp0
    have hbr : 1 ≤ (1 - d) * v + d * (2 * u + p) := threshold_bracket dual2 dual3
    have hsplit : n * A₀ + (v - u - w) * ((1 - d) * z + 2) + p * (d * z - 2) =
        (n - z) * A₀ + z * ((1 - d) * v + d * (2 * u + p)) + 2 * (v - u - w) - 2 * p := by
      rw [hA₀]; ring
    have h1 : n - z ≤ (n - z) * A₀ := by nlinarith
    have h2 : z ≤ z * ((1 - d) * v + d * (2 * u + p)) := by nlinarith
    nlinarith

end C94
