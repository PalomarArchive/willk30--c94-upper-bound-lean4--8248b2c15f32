/-
Copyright 2026 Will Kirschenman.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# C94 — standard definitions for one-dimensional online bin packing (`C94.Defs`)

Contains the exact `Constant94a` statement definitions shared verbatim with `Challenge.lean`,
plus the helper lemmas and `OnlineAlg.asymptoticRatio_le_of_additive` used across `C94`.
-/

@[expose] public section

open Classical

namespace Constant94a

/-- An item is a real size in `(0, 1]`. -/
def Item : Type := {s : ℝ // 0 < s ∧ s ≤ 1}

namespace Item
/-- The size of an item. -/
def size (x : Item) : ℝ := x.1
lemma le_one (x : Item) : x.size ≤ 1 := x.2.2
end Item

/-- Total size of a list of items. -/
def load (b : List Item) : ℝ := (b.map Item.size).sum

/-- `P` is a valid bin packing of the input `I`. -/
def IsPacking (I : List Item) (P : List (List Item)) : Prop :=
  (∀ b ∈ P, load b ≤ 1) ∧ P.flatten.Perm I

lemma singletons_isPacking (I : List Item) : IsPacking I (I.map (fun x => [x])) := by
  refine ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb
    have hx : load [x] = x.size := by simp [load]
    rw [hx]
    exact x.le_one
  · have : (I.map (fun x => [x])).flatten = I := by
      induction I with
      | nil => rfl
      | cons x I ih => simp [List.flatten_cons, ih]
    rw [this]

lemma exists_packing (I : List Item) : ∃ k, ∃ P, IsPacking I P ∧ P.length = k :=
  ⟨_, _, singletons_isPacking I, rfl⟩

/-- The offline optimum: the minimum number of bins in a valid packing. -/
noncomputable def OPT (I : List Item) : ℕ := Nat.find (exists_packing I)

/-- One online placement step without relocation: the new packing `Q` is (up to the order of
the bins) either `P` with a new bin `[x]`, or `P` with `x` added to exactly one bin, all other
bins unchanged. -/
def NoReloc (P Q : List (List Item)) (x : Item) : Prop :=
  Q.Perm (P ++ [[x]]) ∨
  ∃ pre B post B', P = pre ++ B :: post ∧ Q.Perm (pre ++ B' :: post) ∧ B'.Perm (B ++ [x])

/-- A deterministic online bin packing algorithm, given as a state machine with an invariant.
`step` sees only the current state and the arriving item. -/
structure OnlineAlg where
  σ : Type
  init : σ
  step : σ → Item → σ
  pack : σ → List (List Item)
  inv : σ → Prop
  inv_init : inv init
  inv_step : ∀ s x, inv s → inv (step s x)
  pack_init : pack init = []
  noReloc : ∀ s x, inv s → NoReloc (pack s) (pack (step s x)) x

namespace OnlineAlg
variable (A : OnlineAlg)

/-- Process the input in order. -/
def run (I : List Item) : A.σ := I.foldl A.step A.init

/-- The packing produced on input `I`. -/
def packing (I : List Item) : List (List Item) := A.pack (A.run I)

/-- Number of bins used on input `I`. -/
def cost (I : List Item) : ℕ := (A.packing I).length

/-- The algorithm never overfills a bin. -/
def Feasible : Prop := ∀ I, ∀ b ∈ A.packing I, load b ≤ 1

/-- Additive competitive bound `A(I) ≤ R·OPT(I) + C` for every finite input. -/
def AdditiveBound (R C : ℝ) : Prop := ∀ I, (A.cost I : ℝ) ≤ R * OPT I + C

/-- Worst ratio among inputs with optimum `n`. -/
noncomputable def worstRatio (n : ℕ) : EReal :=
  ⨆ (I : List Item) (_ : OPT I = n), (((A.cost I : ℝ) / n : ℝ) : EReal)

/-- The asymptotic competitive ratio `limsup_{n→∞} sup_{OPT I = n} A(I)/n`. -/
noncomputable def asymptoticRatio : EReal := Filter.limsup A.worstRatio Filter.atTop

end OnlineAlg

/-- **Tao's Optimization constant 94a / Online bin packing asymptotic competitive ratio**:
the infimum of `R_∞(A)` over all feasible deterministic online bin packing algorithms `A`. -/
noncomputable def C94 : EReal := ⨅ (A : OnlineAlg) (_ : A.Feasible), A.asymptoticRatio

/-! ## Helper lemmas on `Constant94a` definitions -/

noncomputable instance : DecidableEq Item := Classical.decEq _

lemma Item.pos (x : Item) : 0 < x.size := x.2.1

@[simp] lemma load_nil : load [] = 0 := by simp [load]
@[simp] lemma load_cons (x : Item) (b : List Item) : load (x :: b) = x.size + load b := by
  simp [load]
@[simp] lemma load_append (b c : List Item) : load (b ++ c) = load b + load c := by
  simp [load]
lemma load_perm {b c : List Item} (h : b.Perm c) : load b = load c :=
  (h.map _).sum_eq
lemma load_nonneg (b : List Item) : 0 ≤ load b := by
  induction b with
  | nil => simp
  | cons x b ih => simp only [load_cons]; linarith [x.pos]

lemma OPT_spec (I : List Item) : ∃ P, IsPacking I P ∧ P.length = OPT I :=
  Nat.find_spec (exists_packing I)

lemma OPT_le {I : List Item} {P : List (List Item)} (h : IsPacking I P) : OPT I ≤ P.length :=
  Nat.find_min' (exists_packing I) ⟨P, h, rfl⟩

lemma load_flatten (P : List (List Item)) : load P.flatten = (P.map load).sum := by
  induction P with
  | nil => simp
  | cons b P ih => simp [List.flatten_cons, ih]

/-- Total volume is a lower bound on the optimum. -/
lemma volume_le_OPT (I : List Item) : load I ≤ OPT I := by
  obtain ⟨P, ⟨hfit, hperm⟩, hlen⟩ := OPT_spec I
  rw [← load_perm hperm, ← hlen, load_flatten]
  have h := List.sum_le_length_nsmul (P.map load) 1 (by
    intro y hy; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy; exact hfit b hb)
  simpa using h

lemma NoReloc.flatten_perm {P Q : List (List Item)} {x : Item} (h : NoReloc P Q x) :
    Q.flatten.Perm (P.flatten ++ [x]) := by
  rcases h with h | ⟨pre, B, post, B', rfl, hQ, hB⟩
  · simpa using h.flatten
  · refine hQ.flatten.trans ?_
    simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine (List.Perm.append_right _ hB).trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    exact List.perm_append_comm

namespace OnlineAlg
variable (A : OnlineAlg)

@[simp] lemma run_nil : A.run [] = A.init := rfl
lemma run_append_single (I : List Item) (x : Item) :
    A.run (I ++ [x]) = A.step (A.run I) x := by
  simp [run, List.foldl_append]

lemma inv_run (I : List Item) : A.inv (A.run I) := by
  induction I using List.reverseRecOn with
  | nil => exact A.inv_init
  | append_singleton I x ih => rw [run_append_single]; exact A.inv_step _ _ ih

lemma pack_perm (I : List Item) : (A.packing I).flatten.Perm I := by
  induction I using List.reverseRecOn with
  | nil => simp [packing, A.pack_init]
  | append_singleton I x ih =>
    unfold packing at *
    rw [run_append_single]
    exact (A.noReloc _ x (A.inv_run I)).flatten_perm.trans (List.Perm.append_right _ ih)

lemma isPacking (hA : A.Feasible) (I : List Item) : IsPacking I (A.packing I) :=
  ⟨hA I, A.pack_perm I⟩

theorem asymptoticRatio_le_of_additive {R C : ℝ} (h : A.AdditiveBound R C) :
    A.asymptoticRatio ≤ (R : EReal) := by
  have key : ∀ ε : ℝ, 0 < ε → A.asymptoticRatio ≤ ((R + ε : ℝ) : EReal) := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (|C| / ε)
    apply Filter.limsup_le_of_le
    · exact Filter.isCoboundedUnder_le_of_le Filter.atTop (fun _ => bot_le)
    rw [Filter.eventually_atTop]
    refine ⟨N + 1, fun n hn => ?_⟩
    apply iSup₂_le
    intro I hI
    rw [EReal.coe_le_coe_iff]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (Nat.le_add_left 1 N) hn)
    have hnpos : (0 : ℝ) < n := by linarith
    have hNn : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have hb := h I
    rw [hI] at hb
    rw [div_le_iff₀ hnpos]
    have hC : C ≤ ε * n := by
      have h1 : |C| < ε * N := by rwa [div_lt_iff₀ hε, mul_comm] at hN
      have h2 : ε * N ≤ ε * n := by
        apply mul_le_mul_of_nonneg_left _ hε.le; linarith
      linarith [le_abs_self C]
    nlinarith
  induction h' : A.asymptoticRatio using EReal.rec with
  | bot => exact bot_le
  | top =>
    have := key 1 one_pos; rw [h'] at this; exact absurd this (not_le.2 (EReal.coe_lt_top _))
  | coe l =>
    rw [EReal.coe_le_coe_iff]
    apply le_of_forall_pos_le_add
    intro ε hε
    have := key ε hε; rw [h', EReal.coe_le_coe_iff] at this; exact this

/-- Existence of an additive constant gives an asymptotic competitive ratio at most `R`. -/
theorem asymptoticRatio_le_of_exists {R : ℝ} (h : ∃ C, A.AdditiveBound R C) :
    A.asymptoticRatio ≤ (R : EReal) :=
  let ⟨_, hC⟩ := h; A.asymptoticRatio_le_of_additive hC

end OnlineAlg

end Constant94a

namespace C94

export Constant94a (Item load load_nil load_cons load_append load_perm load_nonneg IsPacking
  singletons_isPacking exists_packing OPT OPT_spec OPT_le load_flatten volume_le_OPT NoReloc
  OnlineAlg)

namespace Item
export Constant94a.Item (size pos le_one)
end Item

namespace OnlineAlg
export Constant94a.OnlineAlg (run run_nil run_append_single inv_run packing cost pack_perm
  Feasible isPacking AdditiveBound worstRatio asymptoticRatio asymptoticRatio_le_of_additive
  asymptoticRatio_le_of_exists)
end OnlineAlg

end C94
