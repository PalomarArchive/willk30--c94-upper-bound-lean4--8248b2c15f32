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
# Upper bound $C_{94} \le 1.570479158429$ for online bin packing (`Challenge`)

This file states the standard definition of the asymptotic competitive ratio $C_{94}$ for
deterministic one-dimensional online bin packing and the upper bound achieved by the multi-container
Advanced Harmonic algorithm `v4`:

* `Constant94a.c94_le_exact`: $C_{94} \le R_{\mathrm{exact}}$ with
  $R_{\mathrm{exact}} = 201431855117992903200674131547545287965417 / 128261399737095411415305145034022600000000$;
* `Constant94a.c94_le_1570479158429`: the rounded bound $C_{94} \le 1.570479158429$;
* `Constant94a.exists_alg_additive_exact`: explicit witness of a feasible deterministic online
  algorithm satisfying $A(I) \le R_{\mathrm{exact}} \cdot \mathrm{OPT}(I) + 7015$ on every input.

*References:*
- [Tao's optimization constant 94a](https://teorth.github.io/optimizationproblems/constants/94a.html)
- [BBDEL2018] János Balogh, József Békési, György Dósa, Leah Epstein, and Asaf Levin,
  *A new and improved algorithm for online bin packing*, ESA 2018, LIPIcs 112 (2018), 5:1–5:14,
  [arXiv:1707.01728](https://arxiv.org/abs/1707.01728)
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

/-- Exact upper bound
`C94 ≤ 201431855117992903200674131547545287965417 / 128261399737095411415305145034022600000000`
(`≈ 1.5704791584286393...`) on `Constant94a.C94`. -/
theorem c94_le_exact :
    C94 ≤ (((201431855117992903200674131547545287965417 : ℝ) /
      128261399737095411415305145034022600000000 : ℝ) : EReal) := by
  sorry

/-- Rounded upper bound `C94 ≤ 1.570479158429` on `Constant94a.C94`. -/
theorem c94_le_1570479158429 :
    C94 ≤ (((1570479158429 : ℝ) / 1000000000000 : ℝ) : EReal) := by
  sorry

/-- Explicit online algorithm witness establishing `A(I) ≤ R_exact · OPT(I) + 7015` for all
finite inputs `I`. -/
theorem exists_alg_additive_exact :
    ∃ A : OnlineAlg, A.Feasible ∧
      A.AdditiveBound ((201431855117992903200674131547545287965417 : ℝ) /
        128261399737095411415305145034022600000000) 7015 := by
  sorry

end Constant94a
