module

public import C94.CertMaster
public import C94.PricingCert
public import C94.CertG2Check0
public import C94.CertG2Check1
public import C94.CertG2Check2
public import C94.CertG2Check3
public import C94.CertG2Check4

/-!
# C94 G2 Pricing Certificate Assembly (`C94.CertG2`)

Chains 35 sliced regular base spans (295 slices) plus decomposed row 2321
across `C94.CertG2Check0`..`C94.CertG2Check4` via `G2SliceSpan_of_slice`, `G2Span_of_slices`,
`G2Span_of_chunkFast`, and `G2Span_trans` across `(0, 1/2)` outside `excludedSet`, then invokes
`c94_master` to prove the exact and rounded upper bounds on `Constant94a.C94` and the additive
bound for `C94.Cert.c94`.
-/

@[expose] public section

namespace C94.Cert

open Constant94a

def allMidPts : List ChunkPt :=
  midPts0 ++ [chkPt1] ++ midPts1 ++ [chkPt2] ++ midPts2 ++ [chkPt3] ++ midPts3 ++ [chkPt4] ++ midPts4

/-- The finite set of scenario boundary thresholds excluded by G2 across `(0, 1/2)`. -/
noncomputable def excludedSet : Finset ℝ :=
  (dualsList.map (fun r => (r.yn : ℝ) / r.yd)).toFinset ∪
    (allMidPts.map (fun cp => (cp.prevYn : ℝ) / cp.prevYd)).toFinset

/-- The verified G2 certificate covers every `t ∈ (0, 1/2) \ excludedSet` with target
ratio `(Rn : ℝ) / Rd`. -/
theorem hG2_all :
    ∀ t : ℝ, t ∉ excludedSet → 0 < t → t < 1 / 2 →
      ∃ rp : RowParams, RowValid tbl t rp ∧
        ∀ B : List Item, load B ≤ 1 → weightOf (wt tbl t rp) B ≤ (Rn : ℝ) / Rd := by
  have hinv0 := initSweepState_SweepInv checkAllRowsOK_ok checkEventsOK_ok
  have hidx0 : cp0.evIdx ≤ evList.length := by show 0 ≤ evList.length; exact Nat.zero_le _
  have hyd0 : 0 < cp0.prevYd := by show 0 < 1; exact Nat.one_pos
  have hdone0 : ∀ e ∈ evList.take cp0.evIdx, (e.bpn : ℝ) / e.bpd ≤ (cp0.prevYn : ℝ) / cp0.prevYd := by
    intro e he; simp [cp0] at he
  have hduals_mem : ∀ r ∈ dualsList, (r.yn : ℝ) / r.yd ∈ excludedSet := fun r hr =>
    Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem hr))
  have hm_pt : ∀ cp, cp ∈ allMidPts → (cp.prevYn : ℝ) / cp.prevYd ∈ excludedSet := fun cp hcp =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hcp))
  have hm0 : ∀ {cp}, cp ∈ midPts0 → (cp.prevYn : ℝ) / cp.prevYd ∈ excludedSet := fun h =>
    hm_pt _ (by simp only [allMidPts, List.mem_append, h, true_or])
  have hm1 : ∀ {cp}, cp ∈ midPts1 → (cp.prevYn : ℝ) / cp.prevYd ∈ excludedSet := fun h =>
    hm_pt _ (by simp only [allMidPts, List.mem_append, h, true_or, or_true])
  have hm2 : ∀ {cp}, cp ∈ midPts2 → (cp.prevYn : ℝ) / cp.prevYd ∈ excludedSet := fun h =>
    hm_pt _ (by simp only [allMidPts, List.mem_append, h, true_or, or_true])
  have hm3 : ∀ {cp}, cp ∈ midPts3 → (cp.prevYn : ℝ) / cp.prevYd ∈ excludedSet := fun h =>
    hm_pt _ (by simp only [allMidPts, List.mem_append, h, true_or, or_true])
  have hm4 : ∀ {cp}, cp ∈ midPts4 → (cp.prevYn : ℝ) / cp.prevYd ∈ excludedSet := fun h =>
    hm_pt _ (by simp only [allMidPts, List.mem_append, h, or_true])
  have hmc1 : (chkPt1.prevYn : ℝ) / chkPt1.prevYd ∈ excludedSet :=
    hm_pt _ (by simp only [allMidPts, List.mem_append, List.mem_singleton, true_or, or_true])
  have hmc2 : (chkPt2.prevYn : ℝ) / chkPt2.prevYd ∈ excludedSet :=
    hm_pt _ (by simp only [allMidPts, List.mem_append, List.mem_singleton, true_or, or_true])
  have hmc3 : (chkPt3.prevYn : ℝ) / chkPt3.prevYd ∈ excludedSet :=
    hm_pt _ (by simp only [allMidPts, List.mem_append, List.mem_singleton, true_or, or_true])
  have hmc4 : (chkPt4.prevYn : ℝ) / chkPt4.prevYd ∈ excludedSet :=
    hm_pt _ (by simp only [allMidPts, List.mem_append, List.mem_singleton, true_or, or_true])
  have sl : ∀ basePt off count, checkG2Slice basePt off count = true →
      G2SliceSpan excludedSet basePt off (off + count) := fun basePt off count h =>
    G2SliceSpan_of_slice checkAllRowsOK_ok evList_eq_data initSweep_eq_data hduals_mem basePt off count h
  have sT : ∀ {basePt a b c},
      G2SliceSpan excludedSet basePt a b → G2SliceSpan excludedSet basePt b c → 0 < b →
      G2SliceSpan excludedSet basePt a c := fun hab hbc hb =>
    G2SliceSpan_trans hb hduals_mem hab hbc
  have spS : ∀ basePt endPt,
      G2SliceSpan excludedSet basePt 0 (endPt.startIdx - basePt.startIdx) →
      checkG2EndPt basePt endPt = true → G2Span excludedSet basePt endPt := fun basePt endPt hs he =>
    G2Span_of_slices evList_eq_data initSweep_eq_data basePt endPt hs he
  have sp : ∀ a b, checkG2ChunkFast a b = true → G2Span excludedSet a b := fun a b h =>
    G2Span_of_chunkFast checkAllRowsOK_ok evList_eq_data initSweep_eq_data hduals_mem a b h
  have b0_0 : G2Span excludedSet cp0Data cp0_1 :=
    spS cp0Data cp0_1 (sT (sT (sl cp0Data 0 15 s0_0_0_ok) (sT (sl cp0Data 15 15 s0_0_1_ok) (sl cp0Data 30 15 s0_0_2_ok) (by decide)) (by decide)) (sT (sT (sl cp0Data 45 15 s0_0_3_ok) (sl cp0Data 60 15 s0_0_4_ok) (by decide)) (sT (sl cp0Data 75 15 s0_0_5_ok) (sl cp0Data 90 10 s0_0_6_ok) (by decide)) (by decide)) (by decide)) e0_0_ok
  have b0_1 : G2Span excludedSet cp0_1 cp0_2 :=
    spS cp0_1 cp0_2 (sT (sT (sl cp0_1 0 15 s0_1_0_ok) (sT (sl cp0_1 15 15 s0_1_1_ok) (sl cp0_1 30 15 s0_1_2_ok) (by decide)) (by decide)) (sT (sT (sl cp0_1 45 15 s0_1_3_ok) (sl cp0_1 60 15 s0_1_4_ok) (by decide)) (sT (sl cp0_1 75 15 s0_1_5_ok) (sl cp0_1 90 10 s0_1_6_ok) (by decide)) (by decide)) (by decide)) e0_1_ok
  have b0_2 : G2Span excludedSet cp0_2 cp0_3 :=
    spS cp0_2 cp0_3 (sT (sT (sl cp0_2 0 15 s0_2_0_ok) (sT (sl cp0_2 15 15 s0_2_1_ok) (sl cp0_2 30 15 s0_2_2_ok) (by decide)) (by decide)) (sT (sT (sl cp0_2 45 15 s0_2_3_ok) (sl cp0_2 60 15 s0_2_4_ok) (by decide)) (sT (sl cp0_2 75 15 s0_2_5_ok) (sl cp0_2 90 10 s0_2_6_ok) (by decide)) (by decide)) (by decide)) e0_2_ok
  have b0_3 : G2Span excludedSet cp0_3 cp0_4 :=
    spS cp0_3 cp0_4 (sT (sT (sT (sl cp0_3 0 15 s0_3_0_ok) (sl cp0_3 15 15 s0_3_1_ok) (by decide)) (sT (sl cp0_3 30 15 s0_3_2_ok) (sl cp0_3 45 15 s0_3_3_ok) (by decide)) (by decide)) (sT (sT (sl cp0_3 60 14 s0_3_4_ok) (sl cp0_3 74 10 s0_3_5_ok) (by decide)) (sT (sl cp0_3 84 10 s0_3_6_ok) (sl cp0_3 94 6 s0_3_7_ok) (by decide)) (by decide)) (by decide)) e0_3_ok
  have b0_4 : G2Span excludedSet cp0_4 cp0_5 :=
    spS cp0_4 cp0_5 (sT (sT (sT (sl cp0_4 0 10 s0_4_0_ok) (sl cp0_4 10 10 s0_4_1_ok) (by decide)) (sT (sl cp0_4 20 10 s0_4_2_ok) (sT (sl cp0_4 30 10 s0_4_3_ok) (sl cp0_4 40 10 s0_4_4_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl cp0_4 50 10 s0_4_5_ok) (sl cp0_4 60 10 s0_4_6_ok) (by decide)) (sT (sl cp0_4 70 10 s0_4_7_ok) (sT (sl cp0_4 80 10 s0_4_8_ok) (sl cp0_4 90 10 s0_4_9_ok) (by decide)) (by decide)) (by decide)) (by decide)) e0_4_ok
  have b0_5 : G2Span excludedSet cp0_5 cp0_6 :=
    spS cp0_5 cp0_6 (sT (sT (sT (sl cp0_5 0 10 s0_5_0_ok) (sl cp0_5 10 10 s0_5_1_ok) (by decide)) (sT (sl cp0_5 20 10 s0_5_2_ok) (sT (sl cp0_5 30 10 s0_5_3_ok) (sl cp0_5 40 10 s0_5_4_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl cp0_5 50 10 s0_5_5_ok) (sl cp0_5 60 10 s0_5_6_ok) (by decide)) (sT (sl cp0_5 70 10 s0_5_7_ok) (sT (sl cp0_5 80 10 s0_5_8_ok) (sl cp0_5 90 10 s0_5_9_ok) (by decide)) (by decide)) (by decide)) (by decide)) e0_5_ok
  have b0_6 : G2Span excludedSet cp0_6 chkPt1 :=
    spS cp0_6 chkPt1 (sT (sT (sT (sl cp0_6 0 10 s0_6_0_ok) (sl cp0_6 10 10 s0_6_1_ok) (by decide)) (sT (sl cp0_6 20 10 s0_6_2_ok) (sl cp0_6 30 10 s0_6_3_ok) (by decide)) (by decide)) (sT (sT (sl cp0_6 40 10 s0_6_4_ok) (sl cp0_6 50 10 s0_6_5_ok) (by decide)) (sT (sl cp0_6 60 10 s0_6_6_ok) (sT (sl cp0_6 70 10 s0_6_7_ok) (sl cp0_6 80 9 s0_6_8_ok) (by decide)) (by decide)) (by decide)) (by decide)) e0_6_ok
  have h0 : G2Span excludedSet cp0Data chkPt1 :=
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or]))
      b0_0 <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      b0_1 <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      b0_2 <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      b0_3 <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      b0_4 <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      b0_5 b0_6
  rw [cp0Data_eq_cp0 initSweep_eq_data] at h0
  have b1_0 : G2Span excludedSet chkPt1 cp1_1 :=
    spS chkPt1 cp1_1 (sT (sT (sT (sl chkPt1 0 10 s1_0_0_ok) (sl chkPt1 10 10 s1_0_1_ok) (by decide)) (sT (sl chkPt1 20 10 s1_0_2_ok) (sl chkPt1 30 10 s1_0_3_ok) (by decide)) (by decide)) (sT (sT (sl chkPt1 40 15 s1_0_4_ok) (sl chkPt1 55 15 s1_0_5_ok) (by decide)) (sT (sl chkPt1 70 15 s1_0_6_ok) (sl chkPt1 85 15 s1_0_7_ok) (by decide)) (by decide)) (by decide)) e1_0_ok
  have b1_1 : G2Span excludedSet cp1_1 cp1_2 :=
    spS cp1_1 cp1_2 (sT (sT (sl cp1_1 0 15 s1_1_0_ok) (sT (sl cp1_1 15 15 s1_1_1_ok) (sl cp1_1 30 15 s1_1_2_ok) (by decide)) (by decide)) (sT (sT (sl cp1_1 45 15 s1_1_3_ok) (sl cp1_1 60 15 s1_1_4_ok) (by decide)) (sT (sl cp1_1 75 15 s1_1_5_ok) (sl cp1_1 90 10 s1_1_6_ok) (by decide)) (by decide)) (by decide)) e1_1_ok
  have b1_2 : G2Span excludedSet cp1_2 cp1_3 :=
    spS cp1_2 cp1_3 (sT (sT (sl cp1_2 0 15 s1_2_0_ok) (sT (sl cp1_2 15 15 s1_2_1_ok) (sl cp1_2 30 15 s1_2_2_ok) (by decide)) (by decide)) (sT (sT (sl cp1_2 45 15 s1_2_3_ok) (sl cp1_2 60 15 s1_2_4_ok) (by decide)) (sT (sl cp1_2 75 15 s1_2_5_ok) (sl cp1_2 90 10 s1_2_6_ok) (by decide)) (by decide)) (by decide)) e1_2_ok
  have b1_3 : G2Span excludedSet cp1_3 cp1_4 :=
    spS cp1_3 cp1_4 (sT (sT (sl cp1_3 0 15 s1_3_0_ok) (sT (sl cp1_3 15 15 s1_3_1_ok) (sl cp1_3 30 15 s1_3_2_ok) (by decide)) (by decide)) (sT (sT (sl cp1_3 45 15 s1_3_3_ok) (sl cp1_3 60 15 s1_3_4_ok) (by decide)) (sT (sl cp1_3 75 15 s1_3_5_ok) (sl cp1_3 90 10 s1_3_6_ok) (by decide)) (by decide)) (by decide)) e1_3_ok
  have b1_4 : G2Span excludedSet cp1_4 cp1_5 :=
    spS cp1_4 cp1_5 (sT (sT (sT (sl cp1_4 0 15 s1_4_0_ok) (sl cp1_4 15 15 s1_4_1_ok) (by decide)) (sT (sl cp1_4 30 15 s1_4_2_ok) (sl cp1_4 45 15 s1_4_3_ok) (by decide)) (by decide)) (sT (sT (sl cp1_4 60 15 s1_4_4_ok) (sl cp1_4 75 15 s1_4_5_ok) (by decide)) (sT (sl cp1_4 90 5 s1_4_6_ok) (sl cp1_4 95 5 s1_4_7_ok) (by decide)) (by decide)) (by decide)) e1_4_ok
  have b1_5 : G2Span excludedSet cp1_5 cp1_6 :=
    spS cp1_5 cp1_6 (sT (sT (sT (sl cp1_5 0 4 s1_5_0_ok) (sl cp1_5 4 2 s1_5_1_ok) (by decide)) (sT (sl cp1_5 6 1 s1_5_2_ok) (sT (sl cp1_5 7 1 s1_5_3_ok) (sl cp1_5 8 1 s1_5_4_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl cp1_5 9 1 s1_5_5_ok) (sT (sl cp1_5 10 1 s1_5_6_ok) (sl cp1_5 11 1 s1_5_7_ok) (by decide)) (by decide)) (sT (sl cp1_5 12 1 s1_5_8_ok) (sT (sl cp1_5 13 1 s1_5_9_ok) (sl cp1_5 14 1 s1_5_10_ok) (by decide)) (by decide)) (by decide)) (by decide)) e1_5_ok
  have b1_6 : G2Span excludedSet cp1_6 cp1_7 :=
    spS cp1_6 cp1_7 (sT (sT (sl cp1_6 0 1 s1_6_0_ok) (sT (sl cp1_6 1 1 s1_6_1_ok) (sl cp1_6 2 1 s1_6_2_ok) (by decide)) (by decide)) (sT (sl cp1_6 3 1 s1_6_3_ok) (sT (sl cp1_6 4 1 s1_6_4_ok) (sl cp1_6 5 1 s1_6_5_ok) (by decide)) (by decide)) (by decide)) e1_6_ok
  have b1_7 : G2Span excludedSet cp1_7 chkPt2 :=
    spS cp1_7 chkPt2 (sl cp1_7 0 1 s1_7_0_ok) e1_7_ok
  have h1 : G2Span excludedSet chkPt1 chkPt2 :=
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or]))
      b1_0 <|
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or, or_true]))
      b1_1 <|
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or, or_true]))
      b1_2 <|
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or, or_true]))
      b1_3 <|
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or, or_true]))
      b1_4 <|
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or, or_true]))
      b1_5 <|
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or, or_true]))
      b1_6 b1_7
  have b2_0 : G2Span excludedSet chkPt2 cp2_1 :=
    spS chkPt2 cp2_1 (sT (sT (sl chkPt2 0 1 s2_0_0_ok) (sl chkPt2 1 1 s2_0_1_ok) (by decide)) (sT (sl chkPt2 2 1 s2_0_2_ok) (sT (sl chkPt2 3 1 s2_0_3_ok) (sl chkPt2 4 1 s2_0_4_ok) (by decide)) (by decide)) (by decide)) e2_0_ok
  have b2_1 : G2Span excludedSet cp2_1 cp2_2 :=
    spS cp2_1 cp2_2 (sT (sT (sT (sl cp2_1 0 1 s2_1_0_ok) (sl cp2_1 1 1 s2_1_1_ok) (by decide)) (sT (sl cp2_1 2 1 s2_1_2_ok) (sl cp2_1 3 1 s2_1_3_ok) (by decide)) (by decide)) (sT (sT (sl cp2_1 4 2 s2_1_4_ok) (sl cp2_1 6 8 s2_1_5_ok) (by decide)) (sT (sl cp2_1 14 15 s2_1_6_ok) (sT (sl cp2_1 29 3 s2_1_7_ok) (sl cp2_1 32 2 s2_1_8_ok) (by decide)) (by decide)) (by decide)) (by decide)) e2_1_ok
  have b2_2 : G2Span excludedSet cp2_2 cp2_3 :=
    spS cp2_2 cp2_3 (sT (sT (sT (sl cp2_2 0 3 s2_2_0_ok) (sl cp2_2 3 2 s2_2_1_ok) (by decide)) (sT (sl cp2_2 5 2 s2_2_2_ok) (sT (sl cp2_2 7 1 s2_2_3_ok) (sl cp2_2 8 1 s2_2_4_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl cp2_2 9 1 s2_2_5_ok) (sl cp2_2 10 1 s2_2_6_ok) (by decide)) (sT (sl cp2_2 11 1 s2_2_7_ok) (sT (sl cp2_2 12 1 s2_2_8_ok) (sl cp2_2 13 1 s2_2_9_ok) (by decide)) (by decide)) (by decide)) (by decide)) e2_2_ok
  have b2_3 : G2Span excludedSet cp2_3 cp2_4 :=
    spS cp2_3 cp2_4 (sT (sT (sl cp2_3 0 1 s2_3_0_ok) (sT (sl cp2_3 1 1 s2_3_1_ok) (sl cp2_3 2 1 s2_3_2_ok) (by decide)) (by decide)) (sT (sl cp2_3 3 1 s2_3_3_ok) (sT (sl cp2_3 4 1 s2_3_4_ok) (sl cp2_3 5 1 s2_3_5_ok) (by decide)) (by decide)) (by decide)) e2_3_ok
  have b2_4 : G2Span excludedSet cp2_4 cp2_5 :=
    spS cp2_4 cp2_5 (sT (sT (sl cp2_4 0 1 s2_4_0_ok) (sT (sl cp2_4 1 1 s2_4_1_ok) (sl cp2_4 2 1 s2_4_2_ok) (by decide)) (by decide)) (sT (sl cp2_4 3 1 s2_4_3_ok) (sT (sl cp2_4 4 1 s2_4_4_ok) (sl cp2_4 5 1 s2_4_5_ok) (by decide)) (by decide)) (by decide)) e2_4_ok
  have b2_5 : G2Span excludedSet cp2_5 chkPt3 :=
    spS cp2_5 chkPt3 (sT (sT (sl cp2_5 0 1 s2_5_0_ok) (sT (sl cp2_5 1 1 s2_5_1_ok) (sl cp2_5 2 1 s2_5_2_ok) (by decide)) (by decide)) (sT (sl cp2_5 3 15 s2_5_3_ok) (sT (sl cp2_5 18 15 s2_5_4_ok) (sl cp2_5 33 5 s2_5_5_ok) (by decide)) (by decide)) (by decide)) e2_5_ok
  have h2 : G2Span excludedSet chkPt2 chkPt3 :=
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or]))
      b2_0 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_1 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_2 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_3 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_4 b2_5
  have b3_0 : G2Span excludedSet chkPt3 cp3_1 :=
    spS chkPt3 cp3_1 (sT (sT (sT (sl chkPt3 0 6 s3_0_0_ok) (sl chkPt3 6 1 s3_0_1_ok) (by decide)) (sT (sl chkPt3 7 1 s3_0_2_ok) (sT (sl chkPt3 8 15 s3_0_3_ok) (sl chkPt3 23 15 s3_0_4_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl chkPt3 38 15 s3_0_5_ok) (sl chkPt3 53 15 s3_0_6_ok) (by decide)) (sT (sl chkPt3 68 15 s3_0_7_ok) (sT (sl chkPt3 83 15 s3_0_8_ok) (sl chkPt3 98 2 s3_0_9_ok) (by decide)) (by decide)) (by decide)) (by decide)) e3_0_ok
  have b3_1 : G2Span excludedSet cp3_1 cp3_2 :=
    spS cp3_1 cp3_2 (sT (sT (sl cp3_1 0 15 s3_1_0_ok) (sT (sl cp3_1 15 15 s3_1_1_ok) (sl cp3_1 30 15 s3_1_2_ok) (by decide)) (by decide)) (sT (sT (sl cp3_1 45 15 s3_1_3_ok) (sl cp3_1 60 15 s3_1_4_ok) (by decide)) (sT (sl cp3_1 75 15 s3_1_5_ok) (sl cp3_1 90 10 s3_1_6_ok) (by decide)) (by decide)) (by decide)) e3_1_ok
  have b3_2 : G2Span excludedSet cp3_2 cp3_3 :=
    spS cp3_2 cp3_3 (sT (sT (sl cp3_2 0 15 s3_2_0_ok) (sT (sl cp3_2 15 15 s3_2_1_ok) (sl cp3_2 30 15 s3_2_2_ok) (by decide)) (by decide)) (sT (sT (sl cp3_2 45 15 s3_2_3_ok) (sl cp3_2 60 15 s3_2_4_ok) (by decide)) (sT (sl cp3_2 75 15 s3_2_5_ok) (sl cp3_2 90 10 s3_2_6_ok) (by decide)) (by decide)) (by decide)) e3_2_ok
  have b3_3 : G2Span excludedSet cp3_3 cp3_4 :=
    spS cp3_3 cp3_4 (sT (sT (sl cp3_3 0 15 s3_3_0_ok) (sT (sl cp3_3 15 15 s3_3_1_ok) (sl cp3_3 30 15 s3_3_2_ok) (by decide)) (by decide)) (sT (sT (sl cp3_3 45 15 s3_3_3_ok) (sl cp3_3 60 15 s3_3_4_ok) (by decide)) (sT (sl cp3_3 75 15 s3_3_5_ok) (sl cp3_3 90 10 s3_3_6_ok) (by decide)) (by decide)) (by decide)) e3_3_ok
  have b3_4 : G2Span excludedSet cp3_4 cp3_5 :=
    spS cp3_4 cp3_5 (sT (sT (sl cp3_4 0 15 s3_4_0_ok) (sT (sl cp3_4 15 15 s3_4_1_ok) (sl cp3_4 30 15 s3_4_2_ok) (by decide)) (by decide)) (sT (sT (sl cp3_4 45 15 s3_4_3_ok) (sl cp3_4 60 15 s3_4_4_ok) (by decide)) (sT (sl cp3_4 75 15 s3_4_5_ok) (sl cp3_4 90 10 s3_4_6_ok) (by decide)) (by decide)) (by decide)) e3_4_ok
  have b3_5 : G2Span excludedSet cp3_5 cp3_6 :=
    spS cp3_5 cp3_6 (sT (sT (sl cp3_5 0 15 s3_5_0_ok) (sT (sl cp3_5 15 15 s3_5_1_ok) (sl cp3_5 30 15 s3_5_2_ok) (by decide)) (by decide)) (sT (sT (sl cp3_5 45 15 s3_5_3_ok) (sl cp3_5 60 15 s3_5_4_ok) (by decide)) (sT (sl cp3_5 75 15 s3_5_5_ok) (sl cp3_5 90 10 s3_5_6_ok) (by decide)) (by decide)) (by decide)) e3_5_ok
  have b3_6 : G2Span excludedSet cp3_6 cp3_7 :=
    spS cp3_6 cp3_7 (sT (sT (sl cp3_6 0 15 s3_6_0_ok) (sT (sl cp3_6 15 15 s3_6_1_ok) (sl cp3_6 30 15 s3_6_2_ok) (by decide)) (by decide)) (sT (sT (sl cp3_6 45 15 s3_6_3_ok) (sl cp3_6 60 15 s3_6_4_ok) (by decide)) (sT (sl cp3_6 75 15 s3_6_5_ok) (sl cp3_6 90 10 s3_6_6_ok) (by decide)) (by decide)) (by decide)) e3_6_ok
  have b3_7 : G2Span excludedSet cp3_7 cp3_8 :=
    spS cp3_7 cp3_8 (sT (sT (sl cp3_7 0 15 s3_7_0_ok) (sT (sl cp3_7 15 15 s3_7_1_ok) (sl cp3_7 30 15 s3_7_2_ok) (by decide)) (by decide)) (sT (sT (sl cp3_7 45 15 s3_7_3_ok) (sl cp3_7 60 15 s3_7_4_ok) (by decide)) (sT (sl cp3_7 75 15 s3_7_5_ok) (sl cp3_7 90 10 s3_7_6_ok) (by decide)) (by decide)) (by decide)) e3_7_ok
  have b3_8 : G2Span excludedSet cp3_8 chkPt4 :=
    spS cp3_8 chkPt4 (sT (sT (sl cp3_8 0 15 s3_8_0_ok) (sl cp3_8 15 15 s3_8_1_ok) (by decide)) (sT (sl cp3_8 30 15 s3_8_2_ok) (sl cp3_8 45 2 s3_8_3_ok) (by decide)) (by decide)) e3_8_ok
  have h3 : G2Span excludedSet chkPt3 chkPt4 :=
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or]))
      b3_0 <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      b3_1 <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      b3_2 <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      b3_3 <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      b3_4 <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      b3_5 <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      b3_6 <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      b3_7 b3_8
  have b4_0 : G2Span excludedSet chkPt4 cp4_1 :=
    spS chkPt4 cp4_1 (sT (sT (sT (sl chkPt4 0 15 s4_0_0_ok) (sl chkPt4 15 15 s4_0_1_ok) (by decide)) (sT (sl chkPt4 30 15 s4_0_2_ok) (sl chkPt4 45 15 s4_0_3_ok) (by decide)) (by decide)) (sT (sT (sl chkPt4 60 8 s4_0_4_ok) (sl chkPt4 68 6 s4_0_5_ok) (by decide)) (sT (sl chkPt4 74 4 s4_0_6_ok) (sl chkPt4 78 2 s4_0_7_ok) (by decide)) (by decide)) (by decide)) e4_0_ok
  have b4_1 : G2Span excludedSet cp4_1 cp4_2 :=
    spS cp4_1 cp4_2 (sT (sT (sT (sT (sl cp4_1 0 3 s4_1_0_ok) (sl cp4_1 3 3 s4_1_1_ok) (by decide)) (sT (sl cp4_1 6 3 s4_1_2_ok) (sT (sl cp4_1 9 3 s4_1_3_ok) (sl cp4_1 12 2 s4_1_4_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl cp4_1 14 2 s4_1_5_ok) (sT (sl cp4_1 16 2 s4_1_6_ok) (sl cp4_1 18 1 s4_1_7_ok) (by decide)) (by decide)) (sT (sl cp4_1 19 1 s4_1_8_ok) (sT (sl cp4_1 20 1 s4_1_9_ok) (sl cp4_1 21 1 s4_1_10_ok) (by decide)) (by decide)) (by decide)) (by decide)) (sT (sT (sT (sl cp4_1 22 1 s4_1_11_ok) (sl cp4_1 23 1 s4_1_12_ok) (by decide)) (sT (sl cp4_1 24 1 s4_1_13_ok) (sT (sl cp4_1 25 1 s4_1_14_ok) (sl cp4_1 26 1 s4_1_15_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl cp4_1 27 1 s4_1_16_ok) (sT (sl cp4_1 28 1 s4_1_17_ok) (sl cp4_1 29 1 s4_1_18_ok) (by decide)) (by decide)) (sT (sl cp4_1 30 1 s4_1_19_ok) (sT (sl cp4_1 31 1 s4_1_20_ok) (sl cp4_1 32 1 s4_1_21_ok) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) e4_1_ok
  have b4_2 : G2Span excludedSet cp4_2 cp4_3 :=
    spS cp4_2 cp4_3 (sT (sT (sT (sl cp4_2 0 1 s4_2_0_ok) (sl cp4_2 1 1 s4_2_1_ok) (by decide)) (sT (sl cp4_2 2 1 s4_2_2_ok) (sT (sl cp4_2 3 1 s4_2_3_ok) (sl cp4_2 4 1 s4_2_4_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl cp4_2 5 1 s4_2_5_ok) (sT (sl cp4_2 6 1 s4_2_6_ok) (sl cp4_2 7 1 s4_2_7_ok) (by decide)) (by decide)) (sT (sl cp4_2 8 1 s4_2_8_ok) (sT (sl cp4_2 9 1 s4_2_9_ok) (sl cp4_2 10 1 s4_2_10_ok) (by decide)) (by decide)) (by decide)) (by decide)) e4_2_ok
  have b4_3 : G2Span excludedSet cp4_3 cp4_4 :=
    spS cp4_3 cp4_4 (sT (sT (sT (sT (sl cp4_3 0 1 s4_3_0_ok) (sl cp4_3 1 1 s4_3_1_ok) (by decide)) (sT (sl cp4_3 2 1 s4_3_2_ok) (sT (sl cp4_3 3 1 s4_3_3_ok) (sl cp4_3 4 1 s4_3_4_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl cp4_3 5 1 s4_3_5_ok) (sl cp4_3 6 1 s4_3_6_ok) (by decide)) (sT (sl cp4_3 7 1 s4_3_7_ok) (sT (sl cp4_3 8 1 s4_3_8_ok) (sl cp4_3 9 1 s4_3_9_ok) (by decide)) (by decide)) (by decide)) (by decide)) (sT (sT (sT (sl cp4_3 10 1 s4_3_10_ok) (sl cp4_3 11 1 s4_3_11_ok) (by decide)) (sT (sl cp4_3 12 1 s4_3_12_ok) (sT (sl cp4_3 13 1 s4_3_13_ok) (sl cp4_3 14 1 s4_3_14_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl cp4_3 15 1 s4_3_15_ok) (sT (sl cp4_3 16 1 s4_3_16_ok) (sl cp4_3 17 1 s4_3_17_ok) (by decide)) (by decide)) (sT (sl cp4_3 18 1 s4_3_18_ok) (sT (sl cp4_3 19 1 s4_3_19_ok) (sl cp4_3 20 1 s4_3_20_ok) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) e4_3_ok
  have b4_4 : G2Span excludedSet cp4_4 cp4_last :=
    spS cp4_4 cp4_last (sT (sT (sT (sl cp4_4 0 1 s4_4_0_ok) (sT (sl cp4_4 1 1 s4_4_1_ok) (sl cp4_4 2 1 s4_4_2_ok) (by decide)) (by decide)) (sT (sT (sl cp4_4 3 1 s4_4_3_ok) (sl cp4_4 4 1 s4_4_4_ok) (by decide)) (sT (sl cp4_4 5 1 s4_4_5_ok) (sl cp4_4 6 1 s4_4_6_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sT (sl cp4_4 7 1 s4_4_7_ok) (sl cp4_4 8 1 s4_4_8_ok) (by decide)) (sT (sl cp4_4 9 1 s4_4_9_ok) (sl cp4_4 10 1 s4_4_10_ok) (by decide)) (by decide)) (sT (sT (sl cp4_4 11 1 s4_4_11_ok) (sl cp4_4 12 1 s4_4_12_ok) (by decide)) (sT (sl cp4_4 13 1 s4_4_13_ok) (sl cp4_4 14 1 s4_4_14_ok) (by decide)) (by decide)) (by decide)) (by decide)) e4_4_ok
  have b4_last : G2Span excludedSet cp4_last chkPt5 := sp _ _ row2321_ok
  have h4 : G2Span excludedSet chkPt4 chkPt5 :=
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or]))
      b4_0 <|
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or, or_true]))
      b4_1 <|
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or, or_true]))
      b4_2 <|
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or, or_true]))
      b4_3 <|
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or, or_true]))
      b4_4 b4_last
  have hAll : G2Span excludedSet cp0 chkPt5 :=
    G2Span_trans hmc1 h0 <|
    G2Span_trans hmc2 h1 <|
    G2Span_trans hmc3 h2 <|
    G2Span_trans hmc4 h3 h4
  obtain ⟨_, _, _, _, _, _, hcov⟩ := hAll initSweepState applyChunkPt_cp0 hinv0 hidx0 hyd0 hdone0
  have hcp0_y : (cp0.prevYn : ℝ) / cp0.prevYd = 0 := by
    show ((0 : Nat) : ℝ) / (1 : Nat) = 0; norm_num
  have hcp5_y : (chkPt5.prevYn : ℝ) / chkPt5.prevYd = 1 / 2 := by
    show ((1 : Nat) : ℝ) / (2 : Nat) = 1 / 2; norm_num
  intro t htE ht0 ht12
  exact hcov t (by rw [hcp0_y]; exact ht0) (by rw [hcp5_y]; exact ht12) htE

private lemma Rn_Rd_eq :
    (Rn : ℝ) / Rd =
      (201431855117992903200674131547545287965417 : ℝ) /
        128261399737095411415305145034022600000000 := by
  unfold Rn Rd; norm_num

theorem c94_additive_exact :
    c94.AdditiveBound
      ((201431855117992903200674131547545287965417 : ℝ) /
        128261399737095411415305145034022600000000) 7015 := by
  have h := (c94_master excludedSet ((Rn : ℝ) / Rd) hG2_all).2.1
  rwa [Rn_Rd_eq] at h

theorem c94_le_exact_proof :
    C94 ≤ (((201431855117992903200674131547545287965417 : ℝ) /
      128261399737095411415305145034022600000000 : ℝ) : EReal) := by
  have h := (c94_master excludedSet ((Rn : ℝ) / Rd) hG2_all).2.2
  rw [Rn_Rd_eq] at h
  exact le_trans (iInf₂_le c94 c94_feasible) h

theorem c94_le_1570479158429_proof :
    C94 ≤ (((1570479158429 : ℝ) / 1000000000000 : ℝ) : EReal) := by
  refine le_trans c94_le_exact_proof ?_
  exact EReal.coe_le_coe_iff.mpr (by norm_num)

end C94.Cert
