# Upper bound `C94 ≤ 1.570479158429` for online bin packing in Lean 4

A standalone Lean 4 (`v4.36.0`) / Mathlib (`v4.36.0`) formalization establishing the upper bound on Terence Tao's [optimization constant 94a](https://teorth.github.io/optimizationproblems/constants/94a.html) (the asymptotic competitive ratio of deterministic one-dimensional online bin packing):

- Exact bound: `C94 ≤ 201431855117992903200674131547545287965417 / 128261399737095411415305145034022600000000` (`≈ 1.5704791584286393...`)
- Rounded bound: `C94 ≤ 1570479158429 / 1000000000000` (`1.570479158429`)
- Explicit finite-input witness: `∃ A : OnlineAlg, A.Feasible ∧ A.AdditiveBound R_exact 7015`

The public problem statement in [`Challenge.lean`](Challenge.lean) imports only Mathlib. [`Solution.lean`](Solution.lean) proves all three theorems using only the standard axioms (`propext`, `Quot.sound`, `Classical.choice`), with zero `sorry` outside `Challenge.lean` and zero `native_decide`.

## Proof architecture

1. **Online algorithm & structural soundness (`C94/Algorithm.lean` – `C94/CertMaster.lean`):** Formalizes the multi-container Advanced Harmonic algorithm `C94.Cert.c94 := v4 tbl tbl_WF`, physical feasibility (`c94_feasible`), quota invariants (`QInv`, `QuotaMachine`), threshold separation (`Separation`), and surplus-accounting reductions (`CertMaster`).
2. **Table & dual certificate data (`C94/CertData.lean`, `C94/CertDuals.lean`):** Stores the 904 interval boundaries, 73 tiny reserve sizes, 26 tiny bands, 561 small-class proportions, 2,322 dual intervals across `[0, 1/2]`, tiny-weight scaling factors, precomputed sweep event/state tables (`evListData`, `initSweepData`), and intermediate sweep checkpoints `chkPt1`..`chkPt5`.
3. **Executable checker & soundness (`C94/PricingExec.lean`, `C94/PricingCert.lean`):** Zero-Mathlib `C94/PricingExec.lean` verifies table/event well-formedness (`checkAllRowsOK`, `checkEventsOK`) and executes integer/exact branch-and-bound knapsack checks, sliced spans (`checkG2Slice`, `checkG2EndPt`), and split-hint decompositions (`bnbGoIntTake`, `checkSingleRowSplitBase`, `checkG2ChunkFast_of_splitParts`). `C94/PricingCert.lean` proves full equivalence and soundness (`checkG2ChunkFast_eq`, `checkG2Chunk_sound`, `G2SliceSpan_of_slice`, `G2Span_of_slices`, `G2Span_of_chunkFast`) showing any verified span establishes `RowValid tbl t rp` and bin-weight bound `weightOf (wt tbl t rp) B ≤ Rn / Rd`.
4. **Parallel kernel evaluation (`C94/CertG2Check0.lean` – `C94/CertG2Check4.lean`):** Zero-Mathlib (`C94.PricingExec`) modules discharging the five outer intervals `[0, 689)`, `[689, 1211)`, `[1211, 1314)`, `[1314, 2161)`, and `[2161, 2322)`, partitioned into 35 sliced regular base spans (`295` `checkG2Slice`/`checkG2EndPt` theorems across rows `0..2320`) plus decomposed row `2321` (`r2321_base_ok`, `bnbGoIntTake` splits via `bnbGoInt_drop_split`, Unit-to-Gap reuse via `checkSplitHint_of_filt_eq`, and `row2321_ok`).
5. **Global assembly (`C94/CertG2.lean`):** Chains all 35 sliced base spans plus decomposed row `2321` via `G2SliceSpan_of_slice`, `G2Span_of_slices`, `G2Span_of_chunkFast`, and `G2Span_trans` across `(0, 1/2) \ excludedSet` and applies `C94.Cert.c94_master`.

## Data verification & building

Lean `v4.36.0` with Mathlib `v4.36.0`:

```sh
lake exe cache get
lake build                              # build C94, Challenge, and Solution
lake build C94.ProofAudit               # print axioms for all three target theorems
python3 -I scripts/check_sources.py     # check module headers, file sizes/counts, and forbidden tokens
python3 -I scripts/verify_data.py --cert-dir /path/to/optimization-certificates/online-bin-packing-v4/certificate
```

To run Lean's comparator with NanoDa, export `Challenge` and `Solution` with the toolchain's `leanexport` (passing `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, the compared theorems and standard axioms, plus Lake's primitive targets) and invoke `lake env lake comparator --config comparator.json --challenge-from-export ... --solution-from-export ...`. Palomar runs this step in its verification workflow automatically.

## Submission

Submit through the [Palomar submission form](https://submit.palomar-registry.org/) with comparator configuration `comparator.json`.

## Provenance

Adapted from [`willk30/optimization-certificates`](https://github.com/willk30/optimization-certificates/tree/5ce59e34645335e3b0a3c98030d94f0182ae010a/online-bin-packing-v4) (`commit 5ce59e34`) into a standalone Lean `v4.36.0` Palomar submission. See [`formalization.yaml`](formalization.yaml) and [`comparator.json`](comparator.json).

Licensed under the Apache License 2.0.
