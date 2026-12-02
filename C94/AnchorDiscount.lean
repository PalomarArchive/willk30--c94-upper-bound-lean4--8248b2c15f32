module

public import C94.Charging

/-!
# C94 — what the actual pair reservation can certify (PROOF.md § "What the actual pair
reservation can certify")

Row `(x, y)` with `y ≤ 1/3`, large class `(b, h]` with `1 - 2h ≤ x` and `b < g = 1 - y - h < h`.
-/

@[expose] public section

namespace C94

/-- An anchor of size at most `g = 1 - y - h` gives a pair reservation at most `1 - y < 1 - t`,
so (being positive) the pair is charged only `w`. -/
theorem anchor_small_charge {t w y h a : ℝ} (ht : t < y) (ha : a ≤ 1 - y - h)
    (hpos : 1 / 2 < a + h) : chargeOf t w (a + h) = w := by
  unfold chargeOf
  rw [ite_eq_left hpos, ite_eq_right (by linarith)]

/-- Pairs have distinct anchors, so at most `min(P, N_H)` pairs have an anchor above `g`. -/
theorem costly_pairs_le {ι κ : Type*} (pairs : Finset ι) (items : Finset κ) (anchor : ι → κ)
    (hinj : Set.InjOn anchor pairs) (hmem : ∀ p ∈ pairs, anchor p ∈ items)
    (size : κ → ℝ) (g : ℝ) :
    (pairs.filter (fun p => g < size (anchor p))).card ≤
      min pairs.card (items.filter (fun x => g < size x)).card := by
  refine le_min (Finset.card_filter_le _ _) ?_
  apply Finset.card_le_card_of_injOn anchor
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨hmem p hp.1, hp.2⟩
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
    exact hinj hp.1 hq.1 hpq

/-- **Anchor discount, charge side.**  For `0 ≤ β ≤ 1 - w`, `S = n - P`, `P ≥ dn - 2`:
`S + wP + (1-w) min(P, N_H) ≤ n - βP + βN_H ≤ (1 - dβ) n + 2β + βN_H`. -/
theorem anchor_charge {S P n NH d β w : ℝ} (hS : S = n - P) (hPlo : d * n - 2 ≤ P)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1 - w) :
    S + w * P + (1 - w) * min P NH ≤ n - β * P + β * NH ∧
      n - β * P + β * NH ≤ (1 - d * β) * n + 2 * β + β * NH := by
  constructor
  · have hmin : min P NH ≤ P := min_le_left _ _
    have hmin2 : min P NH ≤ NH := min_le_right _ _
    have h1 : β * (P - min P NH) ≤ (1 - w) * (P - min P NH) :=
      mul_le_mul_of_nonneg_right hβ (by linarith)
    have h2 : β * min P NH ≤ β * NH := mul_le_mul_of_nonneg_left hmin2 hβ0
    rw [hS]; nlinarith
  · have := mul_le_mul_of_nonneg_left hPlo hβ0
    nlinarith

/-- **Anchor discount, weight side.**  With `n ≤ N/(1+d) + 2`, `0 ≤ β ≤ 1` and `0 < d ≤ 1`,
weights `z_L = (1 - dβ)/(1+d)` on all class items and an extra `β` on each item above `g`
cover the actual class charge up to `4`. -/
theorem anchor_cover {S P n N NH d β w : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hS : S = n - P) (hPlo : d * n - 2 ≤ P) (hn : n ≤ N / (1 + d) + 2)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1 - w) (hw0 : 0 ≤ w) :
    S + w * P + (1 - w) * min P NH ≤ (1 - d * β) / (1 + d) * N + β * NH + 4 := by
  obtain ⟨h1, h2⟩ := anchor_charge (d := d) (NH := NH) hS hPlo hβ0 hβ
  have hβ1 : β ≤ 1 := by linarith
  have hc : 0 ≤ 1 - d * β := by nlinarith
  have hpos : (0 : ℝ) < 1 + d := by linarith
  have h3 : (1 - d * β) * n ≤ (1 - d * β) * (N / (1 + d) + 2) := mul_le_mul_of_nonneg_left hn hc
  have h4 : (1 - d * β) * (N / (1 + d)) = (1 - d * β) / (1 + d) * N := by ring
  nlinarith

/-- An eligible class contains `(1 - y)/2` in its interior, so a row has at most one eligible
large class (classes are disjoint). -/
theorem eligible_contains_mid {b h y : ℝ} (hbg : b < 1 - y - h) (hgh : 1 - y - h < h) :
    b < (1 - y) / 2 ∧ (1 - y) / 2 < h := by
  constructor <;> linarith

theorem eligible_unique {b h b' h' y : ℝ} (hbg : b < 1 - y - h) (hgh : 1 - y - h < h)
    (hbg' : b' < 1 - y - h') (hgh' : 1 - y - h' < h') (hdisj : h ≤ b' ∨ h' ≤ b) : False := by
  have := eligible_contains_mid hbg hgh
  have := eligible_contains_mid hbg' hgh'
  rcases hdisj with h | h <;> linarith

/-- The certified discount `β = (1 - w)(g - b)` lies in `[0, 1 - w]` whenever `0 < g - b < 1`
and `w ≤ 1`. -/
theorem anchor_beta_range {w g b : ℝ} (hw1 : w ≤ 1) (h0 : 0 < g - b) (h1 : g - b < 1) :
    0 ≤ (1 - w) * (g - b) ∧ (1 - w) * (g - b) ≤ 1 - w := by
  constructor <;> nlinarith

end C94
