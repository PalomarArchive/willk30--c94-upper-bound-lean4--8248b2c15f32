module

public import C94.Defs

/-!
# C94 — quotas, container charges and basic-class deficits (PROOF.md §§ "A separating
threshold" (charge part) and "Quotas and basic classes")

All statements are exact real-arithmetic statements; the per-class lemmas are stated for an
arbitrary finite set of supported types with arbitrary nonnegative shares summing to one, so they
apply to every pool of every certificate table.
-/

@[expose] public section

namespace C94

open Finset

/-! ## Container charges -/

/-- Charge of a container of reservation `V` on the row with threshold `t` and price `w`:
a positive container (`V > 1/2`) is charged `1` if `V ≥ 1 - t` and `w` otherwise; a negative
container is charged `1 - w` if `V ≤ t` and `1` otherwise. -/
noncomputable def chargeOf (t w V : ℝ) : ℝ :=
  if 1 / 2 < V then (if 1 - t ≤ V then 1 else w) else (if V ≤ t then 1 - w else 1)

lemma chargeOf_nonneg {t w V : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : 0 ≤ chargeOf t w V := by
  unfold chargeOf; split_ifs <;> linarith

lemma chargeOf_le_one {t w V : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : chargeOf t w V ≤ 1 := by
  unfold chargeOf; split_ifs <;> linarith

/-- In a paired bin (one positive, one negative container, total reservation `≤ 1`) the two
charges sum to at least one: either one charge is `1` and the other is nonnegative, or they are
`w` and `1 - w`. -/
theorem pair_charge_ge_one {t w V₁ V₂ : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hp : 1 / 2 < V₁) (hn : ¬ 1 / 2 < V₂) (hfit : V₁ + V₂ ≤ 1) :
    1 ≤ chargeOf t w V₁ + chargeOf t w V₂ := by
  unfold chargeOf
  rw [ite_eq_left hp, ite_eq_right hn]
  split_ifs with h1 h2 h2 <;> linarith

/-- A lone positive container whose gap `1 - V` lies below `t` has charge one. -/
lemma chargeOf_lonePos {t w V : ℝ} (hp : 1 / 2 < V) (ht : 1 - V < t) : chargeOf t w V = 1 := by
  unfold chargeOf; rw [ite_eq_left hp, ite_eq_left (by linarith)]

/-- A lone negative container whose reservation exceeds `t` has charge one. -/
lemma chargeOf_loneNeg {t w V : ℝ} (hn : ¬ 1 / 2 < V) (ht : t < V) : chargeOf t w V = 1 := by
  unfold chargeOf; rw [ite_eq_right hn, ite_eq_right (by linarith)]

/-- A large pair is positive and its charge is nondecreasing in its reservation, so the
charge computed at the conservative reservation `2 b_{j-1}` dominates the actual charge. -/
lemma chargeOf_mono_pos {t w V V' : ℝ} (hw1 : w ≤ 1) (hp : 1 / 2 < V) (hVV' : V ≤ V') :
    chargeOf t w V ≤ chargeOf t w V' := by
  have hp' : 1 / 2 < V' := by linarith
  unfold chargeOf
  rw [ite_eq_left hp, ite_eq_left hp']
  split_ifs <;> linarith

/-! ## Quotas -/

/-- The quota rule always has a candidate: if the shares of the supported types are
nonnegative and sum to one, some type of positive share has `n_i ≤ α_i n`. -/
theorem quota_exists (S : Finset ℕ) (α : ℕ → ℝ) (hα : ∀ i ∈ S, 0 ≤ α i)
    (hsum : ∑ i ∈ S, α i = 1) (n : ℕ → ℕ) :
    ∃ i ∈ S, 0 < α i ∧ (n i : ℝ) ≤ α i * ∑ k ∈ S, (n k : ℝ) := by
  by_contra hcon
  push Not at hcon
  set N : ℝ := ∑ k ∈ S, (n k : ℝ)
  have hpos : ∃ i ∈ S, 0 < α i := by
    by_contra h; push Not at h
    have : ∑ i ∈ S, α i ≤ 0 := Finset.sum_nonpos h
    linarith
  obtain ⟨i₀, hi₀, hα₀⟩ := hpos
  have hlt : ∑ i ∈ S, α i * N < ∑ i ∈ S, (n i : ℝ) := by
    apply Finset.sum_lt_sum
    · intro i hi
      rcases (hα i hi).lt_or_eq with h | h
      · exact (hcon i hi h).le
      · rw [← h]; simp
    · exact ⟨i₀, hi₀, hcon i₀ hi₀ hα₀⟩
  rw [← Finset.sum_mul, hsum, one_mul] at hlt
  exact lt_irrefl _ hlt

/-- One creation step of the quota rule preserves `n_i ≤ α_i n + 1` for every type. -/
theorem quota_step (S : Finset ℕ) (α : ℕ → ℝ) (hα : ∀ i ∈ S, 0 ≤ α i) (n : ℕ → ℕ)
    (hinv : ∀ i ∈ S, (n i : ℝ) ≤ α i * (∑ k ∈ S, (n k : ℝ)) + 1)
    (k : ℕ) (hk : k ∈ S) (hchoice : (n k : ℝ) ≤ α k * ∑ j ∈ S, (n j : ℝ)) :
    ∀ i ∈ S, ((Function.update n k (n k + 1) i : ℕ) : ℝ) ≤
      α i * (∑ j ∈ S, ((Function.update n k (n k + 1) j : ℕ) : ℝ)) + 1 := by
  have htot : ∑ j ∈ S, ((Function.update n k (n k + 1) j : ℕ) : ℝ) =
      (∑ j ∈ S, (n j : ℝ)) + 1 := by
    rw [← Finset.add_sum_erase S _ hk, ← Finset.add_sum_erase S (fun j => (n j : ℝ)) hk]
    simp only [Function.update_self, Nat.cast_add, Nat.cast_one]
    have : ∑ x ∈ S.erase k, ((Function.update n k (n k + 1) x : ℕ) : ℝ) =
        ∑ x ∈ S.erase k, (n x : ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [this]; ring
  intro i hi
  rw [htot]
  by_cases hik : i = k
  · subst hik
    simp only [Function.update_self, Nat.cast_add, Nat.cast_one]
    nlinarith [hα i hi]
  · rw [Function.update_of_ne hik]
    nlinarith [hα i hi, hinv i hi]

/-- Deviations `e_i = n_i - α_i n` sum to zero. -/
lemma sum_dev_eq_zero (S : Finset ℕ) (α n : ℕ → ℝ) (hsum : ∑ i ∈ S, α i = 1) :
    ∑ i ∈ S, (n i - α i * ∑ k ∈ S, n k) = 0 := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, sub_self]

/-- Pool charge bound: with type charges `r_i ∈ [0,1]` and deviations `e_i ≤ 1`, the total
charge is at most `n ∑ α_i r_i + m`. -/
theorem pool_charge_bound (S : Finset ℕ) (α r n : ℕ → ℝ)
    (hr0 : ∀ i ∈ S, 0 ≤ r i) (hr1 : ∀ i ∈ S, r i ≤ 1)
    (he : ∀ i ∈ S, n i - α i * (∑ k ∈ S, n k) ≤ 1) :
    ∑ i ∈ S, n i * r i ≤ (∑ k ∈ S, n k) * ∑ i ∈ S, α i * r i + S.card := by
  set N := ∑ k ∈ S, n k
  have h : ∀ i ∈ S, n i * r i ≤ N * (α i * r i) + 1 := by
    intro i hi
    have e := he i hi
    have hr0' := hr0 i hi; have hr1' := hr1 i hi
    by_cases hneg : n i - α i * N ≤ 0
    · nlinarith
    · nlinarith
  calc ∑ i ∈ S, n i * r i ≤ ∑ i ∈ S, (N * (α i * r i) + 1) := Finset.sum_le_sum h
    _ = N * ∑ i ∈ S, α i * r i + S.card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp

/-! ## Small classes -/

/-- **Small-class deficit.**  Let `S` be the supported cardinalities (all `≥ 1`), `J = max S`,
`m = |S|`, `μ = ∑ i α_i`, `z = (∑ α_i r_i)/μ`, `Q = ∑ n_i r_i`.  If `e_i ≤ 1` and the item count
satisfies `N ≥ ∑ i n_i - (J - 1)`, then
`Q - z N ≤ m - 1 + (J - 1 + ∑_{i∈S} (J - i)) / μ = L_j`. -/
theorem small_class_deficit (S : Finset ℕ) (hS : S.Nonempty) (α r n : ℕ → ℝ) (N : ℝ)
    (hpos : ∀ i ∈ S, 1 ≤ i) (hα : ∀ i ∈ S, 0 ≤ α i) (hsum : ∑ i ∈ S, α i = 1)
    (hr0 : ∀ i ∈ S, 0 ≤ r i) (hr1 : ∀ i ∈ S, r i ≤ 1)
    (he : ∀ i ∈ S, n i - α i * (∑ k ∈ S, n k) ≤ 1)
    (hN : (∑ i ∈ S, (i : ℝ) * n i) - ((S.max' hS : ℕ) - 1 : ℝ) ≤ N) :
    (∑ i ∈ S, n i * r i) - ((∑ i ∈ S, α i * r i) / ∑ i ∈ S, (i : ℝ) * α i) * N ≤
      (S.card - 1 : ℝ) + (((S.max' hS : ℕ) : ℝ) - 1 + ∑ i ∈ S, (((S.max' hS : ℕ) : ℝ) - i)) /
        ∑ i ∈ S, (i : ℝ) * α i := by
  set μ := ∑ i ∈ S, (i : ℝ) * α i with hμ
  set J : ℝ := ((S.max' hS : ℕ) : ℝ) with hJ
  set ρ := ∑ i ∈ S, α i * r i with hρ
  set z := ρ / μ with hz
  set ntot := ∑ k ∈ S, n k with hntot
  have hμ1 : 1 ≤ μ := by
    calc (1 : ℝ) = ∑ i ∈ S, α i := hsum.symm
      _ ≤ μ := Finset.sum_le_sum (fun i hi => by
          have : (1 : ℝ) ≤ i := by exact_mod_cast hpos i hi
          nlinarith [hα i hi])
  have hμpos : 0 < μ := by linarith
  have hρ0 : 0 ≤ ρ := Finset.sum_nonneg (fun i hi => mul_nonneg (hα i hi) (hr0 i hi))
  have hρ1 : ρ ≤ 1 := by
    calc ρ ≤ ∑ i ∈ S, α i := Finset.sum_le_sum (fun i hi => by
          nlinarith [hα i hi, hr0 i hi, hr1 i hi])
      _ = 1 := hsum
  have hz0 : 0 ≤ z := div_nonneg hρ0 hμpos.le
  have hzμ : z * μ = ρ := div_mul_cancel₀ ρ hμpos.ne'
  have hJi : ∀ i ∈ S, (i : ℝ) ≤ J := fun i hi => by
    rw [hJ]; exact_mod_cast S.le_max' i hi
  -- c_i = r_i - i z
  set c : ℕ → ℝ := fun i => r i - i * z with hc
  obtain ⟨k, hk, hkmin⟩ := S.exists_min_image c hS
  have hsumαc : ∑ i ∈ S, α i * c i = 0 := by
    simp only [hc, mul_sub, Finset.sum_sub_distrib]
    have : ∑ i ∈ S, α i * (i * z) = z * μ := by
      rw [hμ, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [this, hzμ]; ring
  set e : ℕ → ℝ := fun i => n i - α i * ntot with he_def
  have hsume : ∑ i ∈ S, e i = 0 := sum_dev_eq_zero S α n hsum
  -- ∑ n_i c_i = ∑ e_i (c_i - c_k)
  have hnc : ∑ i ∈ S, n i * c i = ∑ i ∈ S, e i * (c i - c k) := by
    have h1 : ∑ i ∈ S, n i * c i = ∑ i ∈ S, e i * c i + ntot * ∑ i ∈ S, α i * c i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; simp only [he_def]; ring
    have h2 : ∑ i ∈ S, e i * (c i - c k) = ∑ i ∈ S, e i * c i - c k * ∑ i ∈ S, e i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [h1, h2, hsumαc, hsume]; ring
  -- termwise bound, the k-th term vanishes
  have hterm : ∀ i ∈ S, e i * (c i - c k) ≤ 1 + z * (J - i) := by
    intro i hi
    have hck := hkmin i hi
    have hei : e i ≤ 1 := he i hi
    have h1 : e i * (c i - c k) ≤ c i - c k := by nlinarith
    have h2 : c i - c k ≤ 1 + z * (J - i) := by
      simp only [hc]
      have := hr1 i hi; have := hr0 k hk
      have hkJ := hJi k hk
      nlinarith
    linarith
  have hsum_erase : ∑ i ∈ S, e i * (c i - c k) ≤ ∑ i ∈ S.erase k, (1 + z * (J - i)) := by
    rw [← Finset.add_sum_erase S _ hk]
    simp only [sub_self, mul_zero, zero_add]
    exact Finset.sum_le_sum (fun i hi => hterm i (Finset.mem_of_mem_erase hi))
  have herase_eq : ∑ i ∈ S.erase k, (1 + z * (J - i)) =
      ((S.card : ℝ) - 1) + z * ∑ i ∈ S.erase k, (J - i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Finset.card_erase_of_mem hk, Nat.cast_sub (Finset.card_pos.2 hS)]
  have herase_le : ∑ i ∈ S.erase k, (J - i) ≤ ∑ i ∈ S, (J - i) := by
    rw [← Finset.add_sum_erase S (fun i => J - (i : ℝ)) hk]
    have := hJi k hk; linarith
  -- assemble
  have hQ : ∑ i ∈ S, n i * r i - z * N ≤ ∑ i ∈ S, n i * c i + z * (J - 1) := by
    have hexp : ∑ i ∈ S, n i * c i = ∑ i ∈ S, n i * r i - z * ∑ i ∈ S, (i : ℝ) * n i := by
      simp only [hc, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro i _; ring
    rw [hexp]
    nlinarith
  set X := J - 1 + ∑ i ∈ S, (J - i) with hX
  have hX0 : 0 ≤ X := by
    have hJ1 : 1 ≤ J := le_trans (by exact_mod_cast hpos k hk) (hJi k hk)
    have : 0 ≤ ∑ i ∈ S, (J - i) := Finset.sum_nonneg (fun i hi => by linarith [hJi i hi])
    linarith
  have hzX : z * X ≤ X / μ := by
    rw [hz, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hμpos]
    nlinarith
  have hfinal : ∑ i ∈ S, n i * r i - z * N ≤ ((S.card : ℝ) - 1) + z * X := by
    have := mul_le_mul_of_nonneg_left herase_le hz0
    rw [hX]; nlinarith
  linarith

/-! ## Tiny bands -/

/-- `⌊T/h⌋ h ≤ T`. -/
lemma floor_div_mul_le {T h : ℝ} (hh : 0 < h) (hT : 0 ≤ T) : (⌊T / h⌋₊ : ℝ) * h ≤ T := by
  have := Nat.floor_le (div_nonneg hT hh.le)
  calc (⌊T / h⌋₊ : ℝ) * h ≤ T / h * h := mul_le_mul_of_nonneg_right this hh.le
    _ = T := div_mul_cancel₀ T hh.ne'

/-- `T ≥ h > 0` implies `⌊T/h⌋ ≥ 1`. -/
lemma one_le_floor_div {T h : ℝ} (hh : 0 < h) (hT : h ≤ T) : 1 ≤ ⌊T / h⌋₊ := by
  rw [Nat.one_le_floor_iff, le_div_iff₀ hh]; linarith

lemma load_le_card_mul {items : List Item} {h : ℝ} (hy : ∀ y ∈ items, y.size ≤ h) :
    load items ≤ items.length * h := by
  induction items with
  | nil => simp
  | cons x xs ih =>
    simp only [load_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have := hy x (by simp)
    have := ih (fun y hy' => hy y (by simp [hy']))
    linarith

lemma card_mul_lt_load {items : List Item} {l : ℝ} (hne : items ≠ [])
    (hy : ∀ y ∈ items, l < y.size) : items.length * l < load items := by
  induction items with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    simp only [load_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hx := hy x (by simp)
    by_cases hxs : xs = []
    · subst hxs; simp; linarith
    · have := ih hxs (fun y hy' => hy y (by simp [hy']))
      linarith

/-- Count-based closure is physically feasible: at most `k = ⌊T/h⌋` items of size `≤ h`. -/
theorem tiny_count_feasible {items : List Item} {h T : ℝ} (hh : 0 < h) (hT : 0 ≤ T)
    (hy : ∀ y ∈ items, y.size ≤ h) (hlen : items.length ≤ ⌊T / h⌋₊) : load items ≤ T := by
  have h1 := load_le_card_mul hy
  have h2 : (items.length : ℝ) * h ≤ (⌊T / h⌋₊ : ℝ) * h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hh.le
  linarith [floor_div_mul_le hh hT]

/-- Volume-based closure is physically feasible: an open container has load `≤ T - h`
and the next item has size `≤ h`. -/
theorem tiny_vol_feasible {items : List Item} {y : Item} {h T : ℝ}
    (hopen : load items ≤ T - h) (hy : y.size ≤ h) : load (items ++ [y]) ≤ T := by
  simp; linarith

/-- Closed-load guarantee, count mode: if `l k > T - h`, a container closed after exactly
`k ≥ 1` items of the band `(l,h]` holds more than `F = max(T - h, l k)`. -/
theorem tiny_count_closed {items : List Item} {l h T : ℝ} (hk1 : 1 ≤ ⌊T / h⌋₊)
    (hlen : items.length = ⌊T / h⌋₊) (hl : ∀ y ∈ items, l < y.size)
    (hmode : T - h < l * ⌊T / h⌋₊) : max (T - h) (l * ⌊T / h⌋₊) < load items := by
  have hne : items ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  have := card_mul_lt_load hne hl
  rw [hlen] at this
  rw [max_eq_right hmode.le]; linarith

/-- Closed-load guarantee, volume mode: if `l k ≤ T - h`, a container closed as soon as its
load exceeds `T - h` holds more than `F = max(T - h, l k)`. -/
theorem tiny_vol_closed {items : List Item} {l h T : ℝ} (hmode : ¬ T - h < l * ⌊T / h⌋₊)
    (hclosed : T - h < load items) : max (T - h) (l * ⌊T / h⌋₊) < load items := by
  rw [max_eq_left (not_lt.1 hmode)]; exact hclosed

/-- **Tiny-band deficit.**  For one band with `m` supported types, `n_i = α_i n + e_i`,
`e_i ≤ 1`, closed-load guarantees `F_i ∈ [0,1]`, `B ≤ ∑ α_i F_i`, `D = ∑ α_i r_i / B ≤ 2`,
total load `≥ ∑ n_i F_i - 1` and total charge `≤ n ∑ α_i r_i + m`, the band's deficit against
the item weights `f D s` (`f ≥ 1`) is at most `3 m`. -/
theorem tiny_band_deficit (S : Finset ℕ) (hS : S.Nonempty) (α r F n : ℕ → ℝ)
    (Ld Ch B D f : ℝ)
    (hα : ∀ i ∈ S, 0 ≤ α i) (hsum : ∑ i ∈ S, α i = 1)
    (hr0 : ∀ i ∈ S, 0 ≤ r i) (hF0 : ∀ i ∈ S, 0 ≤ F i) (hF1 : ∀ i ∈ S, F i ≤ 1)
    (hn0 : 0 ≤ ∑ k ∈ S, n k)
    (he : ∀ i ∈ S, n i - α i * (∑ k ∈ S, n k) ≤ 1)
    (hB : B ≤ ∑ i ∈ S, α i * F i) (hBpos : 0 < B)
    (hD : D = (∑ i ∈ S, α i * r i) / B) (hD2 : D ≤ 2)
    (hload : (∑ i ∈ S, n i * F i) - 1 ≤ Ld) (hLd0 : 0 ≤ Ld)
    (hch : Ch ≤ (∑ k ∈ S, n k) * (∑ i ∈ S, α i * r i) + S.card) (hf : 1 ≤ f) :
    Ch - f * D * Ld ≤ 3 * S.card := by
  set ntot := ∑ k ∈ S, n k
  set e : ℕ → ℝ := fun i => n i - α i * ntot with he_def
  have hsume : ∑ i ∈ S, e i = 0 := sum_dev_eq_zero S α n hsum
  -- some deviation is nonpositive
  obtain ⟨k, hk, hek⟩ : ∃ k ∈ S, e k ≤ 0 := by
    by_contra h; push Not at h
    have : 0 < ∑ i ∈ S, e i := Finset.sum_pos (fun i hi => h i hi) hS
    linarith
  have hterm : ∀ i ∈ S, min (e i) 0 ≤ e i * F i := by
    intro i hi
    have := hF0 i hi; have := hF1 i hi
    rcases le_total (e i) 0 with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; positivity
  have hmin : -((S.card : ℝ) - 1) ≤ ∑ i ∈ S, min (e i) 0 := by
    -- ∑ min(e,0) = ∑ e - ∑ max(e,0) = -∑ max(e,0) ≥ -(m-1)
    have hsplit : ∑ i ∈ S, min (e i) 0 = ∑ i ∈ S, e i - ∑ i ∈ S, max (e i) 0 := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
      rcases le_total (e i) 0 with h | h
      · rw [min_eq_left h, max_eq_right h]; ring
      · rw [min_eq_right h, max_eq_left h]; ring
    have hmax : ∑ i ∈ S, max (e i) 0 ≤ (S.card : ℝ) - 1 := by
      rw [← Finset.add_sum_erase S _ hk, max_eq_right hek, zero_add]
      calc ∑ i ∈ S.erase k, max (e i) 0 ≤ ∑ i ∈ S.erase k, (1 : ℝ) :=
            Finset.sum_le_sum (fun i hi => max_le (he i (Finset.mem_of_mem_erase hi)) zero_le_one)
        _ = (S.card : ℝ) - 1 := by
            simp [Finset.card_erase_of_mem hk, Nat.cast_sub (Finset.card_pos.2 hS)]
    rw [hsplit, hsume]; linarith
  have hnF : ntot * B - ((S.card : ℝ) - 1) ≤ ∑ i ∈ S, n i * F i := by
    have h1 : ∑ i ∈ S, n i * F i = ntot * ∑ i ∈ S, α i * F i + ∑ i ∈ S, e i * F i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; simp only [he_def]; ring
    have h2 : ∑ i ∈ S, min (e i) 0 ≤ ∑ i ∈ S, e i * F i := Finset.sum_le_sum hterm
    have h3 : ntot * B ≤ ntot * ∑ i ∈ S, α i * F i := mul_le_mul_of_nonneg_left hB hn0
    linarith
  have hρ0 : 0 ≤ ∑ i ∈ S, α i * r i := Finset.sum_nonneg (fun i hi => mul_nonneg (hα i hi) (hr0 i hi))
  have hD0 : 0 ≤ D := by rw [hD]; exact div_nonneg hρ0 hBpos.le
  have hDB : D * B = ∑ i ∈ S, α i * r i := by rw [hD]; exact div_mul_cancel₀ _ hBpos.ne'
  have hfD : D * Ld ≤ f * D * Ld := by
    have : 0 ≤ D * Ld := mul_nonneg hD0 hLd0
    nlinarith
  have hLd : ntot * B - S.card ≤ Ld := by linarith
  have : D * (ntot * B - S.card) ≤ D * Ld := mul_le_mul_of_nonneg_left hLd hD0
  have hm0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  nlinarith

/-! ## Large classes: the quota/count invariants as a transition system -/

/-- Counters of one large class: containers `n`, pairs `P`, declared pairs `q`, items `N`. -/
structure LC where
  n : ℕ
  P : ℕ
  q : ℕ
  N : ℕ

/-- The transitions of a large class under the v4 rules (`d = α_2`). -/
inductive LCStep (d : ℝ) : LC → LC → Prop
  /-- a large arrival completes the most recently declared pair -/
  | complete (s : LC) (hq : 0 < s.q) : LCStep d s ⟨s.n, s.P, s.q - 1, s.N + 1⟩
  /-- a large arrival with no declared pair and `P = ⌊dn⌋` forms a singleton -/
  | single (s : LC) (hq : s.q = 0) (hP : s.P = ⌊d * s.n⌋₊) : LCStep d s ⟨s.n + 1, s.P, s.q, s.N + 1⟩
  /-- a large arrival with `P < ⌊dn⌋` creates a new declared pair -/
  | newPair (s : LC) (hq : s.q = 0) (hP : s.P < ⌊d * s.n⌋₊) :
      LCStep d s ⟨s.n + 1, s.P + 1, s.q + 1, s.N + 1⟩
  /-- a large arrival with `P < ⌊dn⌋` promotes a temporary singleton in place -/
  | inplace (s : LC) (hq : s.q = 0) (hP : s.P < ⌊d * s.n⌋₊) :
      LCStep d s ⟨s.n, s.P + 1, s.q, s.N + 1⟩
  /-- a new negative ordinary container promotes a temporary singleton to a declared pair -/
  | promote (s : LC) (hP : s.P < ⌊d * s.n⌋₊) : LCStep d s ⟨s.n, s.P + 1, s.q + 1, s.N⟩
  /-- every other transition leaves the class counters unchanged -/
  | idle (s : LC) : LCStep d s s

/-- Invariants of a large class (PROOF.md: `0 ≤ dn - P ≤ 2`, `N = n + P - q`,
`n ≤ N/(1+d) + 2`). -/
structure LCInv (d : ℝ) (s : LC) : Prop where
  bal : s.N + s.q = s.n + s.P
  lower : s.P ≤ ⌊d * s.n⌋₊
  upper : d * s.n - s.P ≤ 2
  items : (1 + d) * s.n ≤ s.N + 2 * (1 + d)

lemma LCInv.zero {d : ℝ} (hd : 0 ≤ d) : LCInv d ⟨0, 0, 0, 0⟩ := by
  constructor <;> simp; linarith

theorem LCInv.step {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {s s' : LC} (h : LCInv d s)
    (hs : LCStep d s s') : LCInv d s' := by
  have hfl : ∀ n : ℕ, (⌊d * n⌋₊ : ℝ) ≤ d * n := fun n => Nat.floor_le (by positivity)
  have hmono : ∀ n : ℕ, ⌊d * n⌋₊ ≤ ⌊d * (n + 1 : ℕ)⌋₊ := fun n =>
    Nat.floor_le_floor (by push_cast; nlinarith)
  have hPle : (s.P : ℝ) ≤ d * s.n := le_trans (by exact_mod_cast h.lower) (hfl s.n)
  cases hs with
  | complete hq =>
    refine ⟨?_, h.lower, h.upper, ?_⟩
    · have := h.bal; simp only at *; omega
    · have := h.items; simp only at *; push_cast; linarith
  | single hq hP =>
    have hN : (s.N : ℝ) = s.n + s.P := by have := h.bal; rw [hq] at this; exact_mod_cast (by omega)
    have hlt : d * s.n - s.P < 1 := by
      rw [hP]; have := Nat.lt_floor_add_one (d * s.n); linarith
    refine ⟨?_, le_trans h.lower (hmono _), ?_, ?_⟩
    · have := h.bal; simp only at *; omega
    · simp only; push_cast; linarith
    · simp only; push_cast
      have := h.upper
      nlinarith
  | newPair hq hP =>
    have hN : (s.N : ℝ) = s.n + s.P := by have := h.bal; rw [hq] at this; exact_mod_cast (by omega)
    refine ⟨?_, le_trans hP (hmono _), ?_, ?_⟩
    · have := h.bal; simp only at *; omega
    · simp only; push_cast; have := h.upper; linarith
    · simp only; push_cast; have := h.upper; nlinarith
  | inplace hq hP =>
    refine ⟨?_, hP, ?_, ?_⟩
    · have := h.bal; simp only at *; omega
    · simp only; push_cast; have := h.upper; linarith
    · simp only; push_cast; have := h.items; linarith
  | promote hP =>
    refine ⟨?_, hP, ?_, ?_⟩
    · have := h.bal; simp only at *; omega
    · simp only; push_cast; have := h.upper; linarith
    · exact h.items
  | idle => exact h

/-- Consequences: `dn - 2 ≤ P ≤ dn`, `a n ≤ S ≤ a n + 2` for `S = n - P`, and `q ≤ 4`. -/
theorem LCInv.consequences {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {s : LC} (h : LCInv d s) :
    (s.P : ℝ) ≤ d * s.n ∧ d * s.n - 2 ≤ s.P ∧
    (1 - d) * s.n ≤ (s.n : ℝ) - s.P ∧ (s.n : ℝ) - s.P ≤ (1 - d) * s.n + 2 ∧
    (s.n : ℝ) ≤ s.N / (1 + d) + 2 ∧ s.q ≤ 4 := by
  have hPle : (s.P : ℝ) ≤ d * s.n :=
    le_trans (by exact_mod_cast h.lower) (Nat.floor_le (by positivity))
  have hup := h.upper
  have hit := h.items
  refine ⟨hPle, by linarith, by linarith, by linarith, ?_, ?_⟩
  · have : (s.n : ℝ) - 2 ≤ s.N / (1 + d) := by
      rw [le_div_iff₀ (by linarith : (0:ℝ) < 1 + d)]; nlinarith
    linarith
  · have hbal : (s.q : ℝ) = s.n + s.P - s.N := by
      have := h.bal; have : (s.N : ℝ) + s.q = s.n + s.P := by exact_mod_cast this
      linarith
    have : (s.q : ℝ) ≤ 4 := by nlinarith
    exact_mod_cast this

/-- **Basic large-class deficit** (cardinality weights for types 1 and 2):
charge `S r₁ + P r₂ ≤ n (a r₁ + d r₂) + 2`, and the item weights
`z N = (a r₁ + d r₂)/(1 + d) · N ≥ n (a r₁ + d r₂) - 2`, so the deficit is at most `4 ≤ 6`. -/
theorem basic_large_deficit {d r₁ r₂ : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ ≤ 1) {s : LC} (h : LCInv d s) :
    ((s.n : ℝ) - s.P) * r₁ + s.P * r₂ - ((1 - d) * r₁ + d * r₂) / (1 + d) * s.N ≤ 6 := by
  obtain ⟨hPle, hPge, -, -, hn, -⟩ := h.consequences hd0 hd1
  set ρ := (1 - d) * r₁ + d * r₂
  have hρ0 : 0 ≤ ρ := by
    have : 0 ≤ 1 - d := by linarith
    positivity
  have hρ1 : ρ ≤ 1 := by nlinarith
  have hch : ((s.n : ℝ) - s.P) * r₁ + s.P * r₂ ≤ s.n * ρ + 2 := by
    rcases le_total r₁ r₂ with h12 | h12
    · nlinarith
    · nlinarith
  have hpos : (0 : ℝ) < 1 + d := by linarith
  have hw : (s.n : ℝ) * ρ - 2 ≤ ρ / (1 + d) * s.N := by
    have h1 : ((s.n : ℝ) - 2) * (1 + d) ≤ s.N := by
      have := (le_div_iff₀ hpos).1 (by linarith : (s.n : ℝ) - 2 ≤ s.N / (1 + d)); linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    nlinarith
  linarith

end C94
