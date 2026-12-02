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

import Solution

/-!
# Axiom audit (`C94.ProofAudit`)

Not part of the default build. Run `lake build C94.ProofAudit` to print the axioms each
compared theorem and key supporting theorems depend on.
-/

#print axioms Constant94a.c94_le_exact
#print axioms Constant94a.c94_le_1570479158429
#print axioms Constant94a.exists_alg_additive_exact
#print axioms C94.Cert.c94_le_exact_proof
#print axioms C94.Cert.c94_le_1570479158429_proof
#print axioms C94.Cert.c94_additive_exact
#print axioms C94.Cert.checkAllRowsOK_ok
#print axioms C94.Cert.checkEventsOK_ok
#print axioms C94.Cert.evList_eq_data_ok
#print axioms C94.Cert.initSweep_eq_data_ok
#print axioms C94.Cert.s0_0_0_ok
#print axioms C94.Cert.e0_0_ok
#print axioms C94.Cert.s1_0_0_ok
#print axioms C94.Cert.s2_0_0_ok
#print axioms C94.Cert.s3_0_0_ok
#print axioms C94.Cert.s4_0_0_ok
#print axioms C94.Cert.r2321_base_ok
#print axioms C94.Cert.r2321_u_h1_p0
#print axioms C94.Cert.row2321_ok
