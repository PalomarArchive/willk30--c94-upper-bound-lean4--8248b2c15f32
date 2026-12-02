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

public import C94

/-!
# Proved Solution (`Solution`)

Proves the three theorems stated in `Challenge.lean`, with the same statements, from
`C94.Cert.c94_le_exact_proof`, `C94.Cert.c94_le_1570479158429_proof`, and
`C94.Cert.c94_additive_exact` in `C94/CertG2.lean`. The proof uses only Lean's standard
axioms (`propext`, `Quot.sound`, `Classical.choice`).
-/

@[expose] public section

namespace Constant94a

/-- Exact upper bound
`C94 ≤ 201431855117992903200674131547545287965417 / 128261399737095411415305145034022600000000`
(`≈ 1.5704791584286393...`) on `Constant94a.C94`. -/
theorem c94_le_exact :
    C94 ≤ (((201431855117992903200674131547545287965417 : ℝ) /
      128261399737095411415305145034022600000000 : ℝ) : EReal) :=
  C94.Cert.c94_le_exact_proof

/-- Rounded upper bound `C94 ≤ 1.570479158429` on `Constant94a.C94`. -/
theorem c94_le_1570479158429 :
    C94 ≤ (((1570479158429 : ℝ) / 1000000000000 : ℝ) : EReal) :=
  C94.Cert.c94_le_1570479158429_proof

/-- Explicit online algorithm witness establishing `A(I) ≤ R_exact · OPT(I) + 7015` for all
finite inputs `I`. -/
theorem exists_alg_additive_exact :
    ∃ A : OnlineAlg, A.Feasible ∧
      A.AdditiveBound ((201431855117992903200674131547545287965417 : ℝ) /
        128261399737095411415305145034022600000000) 7015 :=
  ⟨C94.Cert.c94, C94.Cert.c94_feasible, C94.Cert.c94_additive_exact⟩

end Constant94a
