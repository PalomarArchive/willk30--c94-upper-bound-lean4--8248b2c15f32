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

Chains the 37 kernel-checked pricing sub-chunks across `C94.CertG2Check0`..`C94.CertG2Check4` via
`G2Span_of_chunkFast` and `G2Span_trans` across `(0, 1/2)` outside `excludedSet`, then invokes `c94_master`
to prove the exact and rounded upper bounds on `Constant94a.C94` and the additive bound
for `C94.Cert.c94`.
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
  have sp : ∀ a b, checkG2ChunkFast a b = true → G2Span excludedSet a b := fun a b h =>
    G2Span_of_chunkFast checkAllRowsOK_ok evList_eq_data initSweep_eq_data hduals_mem a b h
  have h0 : G2Span excludedSet cp0Data chkPt1 :=
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or]))
      (sp _ _ sub0_0_ok) <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      (sp _ _ sub0_1_ok) <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      (sp _ _ sub0_2_ok) <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      (sp _ _ sub0_3_ok) <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      (sp _ _ sub0_4_ok) <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      (sp _ _ sub0_5_ok) <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      (sp _ _ sub0_6_ok) <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      (sp _ _ sub0_7_ok) <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      (sp _ _ sub0_8_ok) (sp _ _ sub0_9_ok)
  rw [cp0Data_eq_cp0 initSweep_eq_data] at h0
  have h1 : G2Span excludedSet chkPt1 chkPt2 :=
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or]))
      (sp _ _ sub1_0_ok) <|
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or, or_true]))
      (sp _ _ sub1_1_ok) <|
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or, or_true]))
      (sp _ _ sub1_2_ok) <|
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or, or_true]))
      (sp _ _ sub1_3_ok) <|
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or, or_true]))
      (sp _ _ sub1_4_ok) <|
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or, or_true]))
      (sp _ _ sub1_5_ok) <|
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or, or_true]))
      (sp _ _ sub1_6_ok) (sp _ _ sub1_7_ok)
  have h2 : G2Span excludedSet chkPt2 chkPt3 :=
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or]))
      (sp _ _ sub2_0_ok) <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      (sp _ _ sub2_1_ok) <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      (sp _ _ sub2_2_ok) (sp _ _ sub2_3_ok)
  have h3 : G2Span excludedSet chkPt3 chkPt4 :=
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or]))
      (sp _ _ sub3_0_ok) <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      (sp _ _ sub3_1_ok) <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      (sp _ _ sub3_2_ok) <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      (sp _ _ sub3_3_ok) <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      (sp _ _ sub3_4_ok) <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      (sp _ _ sub3_5_ok) <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      (sp _ _ sub3_6_ok) <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      (sp _ _ sub3_7_ok) <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      (sp _ _ sub3_8_ok) (sp _ _ sub3_9_ok)
  have h4 : G2Span excludedSet chkPt4 chkPt5 :=
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or]))
      (sp _ _ sub4_0_ok) <|
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or, or_true]))
      (sp _ _ sub4_1_ok) <|
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or, or_true]))
      (sp _ _ sub4_2_ok) <|
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or, or_true]))
      (sp _ _ sub4_3_ok) (sp _ _ sub4_4_ok)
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
