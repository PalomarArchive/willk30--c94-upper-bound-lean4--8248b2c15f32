module

public import C94.CertMaster
public import C94.CertDuals

/-!
# C94 — high-speed G2 pricing checker and soundness proofs

This module provides the kernel-fast executable verifier for the published G2 certificate
(`C94/CertDuals.lean`, `2,322` dual rows partitioning `(0, 1/2)` and `3,046` breakpoint events),
using 40-bit integer weight/density upper bounds (`wLo/wHi`, `Dint`), 30-block event sweep,
zero `@[irreducible]` table lookups in the inner loop, and exact rational fallback on zero-slack
rows, along with its complete soundness proof.
-/

@[expose] public section

namespace C94.Cert

set_option maxRecDepth 200000

/-! ## Constants -/

def Rn : Nat := 201431855117992903200674131547545287965417
def Rd : Nat := 128261399737095411415305145034022600000000
def Bn : Nat := 1476182660244665564303158
def Bd : Nat := 2318291742624454596892229
def SV : Nat := 1099511627776

def fracRed (n d : Nat) : Nat × Nat :=
  let g := Nat.gcd n d
  (n / g, d / g)

/-! ## Table validation & O(N) blocked sweep construction -/

def checkUnitFrac (p : Nat × Nat) : Bool :=
  Nat.blt 0 p.2 && Nat.blt 0 p.1 && Nat.ble p.1 p.2

def checkAllRowsAux (bPrev : Nat × Nat) :
    Nat → List (Nat × Nat × List (Nat × Nat × Nat × Nat)) → List (Nat × Nat) → Bool
  | 904, [(jg, D, items)], [] =>
    Nat.beq jg 904 && rowOK (D, items) && !items.isEmpty &&
    items.all (fun e => Nat.ble 1 e.1 && Nat.ble e.1 resL.length)
  | j, (jg, D, items) :: pRest, bCurr :: bRest =>
    Nat.beq j jg && Nat.ble j 903 && rowOK (D, items) && !items.isEmpty &&
    items.all (fun e => Nat.blt 0 e.1 && Nat.ble (e.1 * bPrev.1) bPrev.2) &&
    (match Nat.ble j 342 with
     | true => items.all (fun e => Nat.beq e.1 1 || Nat.beq e.1 2) &&
               items.any (fun e => Nat.beq e.1 2)
     | false => true) &&
    checkAllRowsAux bCurr (j + 1) pRest bRest
  | _, _, _ => false

def checkAllRowsOK : Bool :=
  Nat.beq bL.length 904 &&
  bL.all checkUnitFrac &&
  antiB bL &&
  Nat.beq resL.length 73 &&
  resL.all checkUnitFrac &&
  match bL with
  | _b0 :: b1 :: bRest => checkAllRowsAux b1 2 propL bRest
  | _ => false

def dNumOfItems : List (Nat × Nat × Nat × Nat) → Nat
  | [] => 0
  | e :: rest => match Nat.beq e.1 2 with | true => e.2.2.2 | false => dNumOfItems rest

def mkClassSt (j : Nat) (bj bp : Nat × Nat) (D : Nat)
    (items : List (Nat × Nat × Nat × Nat)) : ClassSt :=
  let M := items.foldl (fun acc e => acc + e.1 * e.2.2.2) 0
  let PQ := items.foldl (fun (pq : Nat × Nat) e =>
    let vn := e.1 * bp.1
    match Nat.blt bp.2 (2 * vn) with
    | true => (pq.1, pq.2 + e.2.2.2)
    | false => (pq.1 + e.2.2.2, pq.2 + e.2.2.2)) (0, 0)
  let (dn, dd) := match Nat.ble j 342 with | true => (dNumOfItems items, D) | false => (0, 1)
  { j := j, bjn := bj.1, bjd := bj.2, ubn := bp.1, ubd := bp.2,
    dn := dn, dd := dd, M := M, P := PQ.1, Q := PQ.2 }

def mkTinySt (D : Nat) (items : List (Nat × Nat × Nat × Nat)) : ClassSt :=
  let PQ := items.foldl (fun (pq : Nat × Nat) e =>
    let vr := resL.getD (e.1 - 1) (0, 1)
    match Nat.blt vr.2 (2 * vr.1) with
    | true => (pq.1, pq.2 + e.2.2.2)
    | false => (pq.1 + e.2.2.2, pq.2 + e.2.2.2)) (0, 0)
  { j := 904, bjn := 0, bjd := 1, ubn := 0, ubd := 1,
    dn := 0, dd := 1, M := D, P := PQ.1, Q := PQ.2 }

def splitBlocksAux : Nat → List ClassSt → List ClassSt → List (Nat × List ClassSt)
  | _, [], [] => []
  | _, cur@(c :: _), [] => [(c.j, cur.reverse)]
  | 0, cur@(c :: _), c' :: rest => (c.j, cur.reverse) :: splitBlocksAux 29 [c'] rest
  | 0, [], c :: rest => splitBlocksAux 29 [c] rest
  | n + 1, cur, c :: rest => splitBlocksAux n (c :: cur) rest

def initSweepAux (bPrev : Nat × Nat) (acc : List ClassSt) :
    List (Nat × Nat × List (Nat × Nat × Nat × Nat)) → List (Nat × Nat) → SweepState
  | [(_j, D, items)], [] =>
    { blocks := splitBlocksAux 30 [] acc, tiny := mkTinySt D items }
  | (j, D, items) :: pRest, bCurr :: bRest =>
    initSweepAux bCurr (mkClassSt j bCurr bPrev D items :: acc) pRest bRest
  | _, _ =>
    { blocks := []
      tiny := { j := 904, bjn := 0, bjd := 1, ubn := 0, ubd := 1, dn := 0, dd := 1, M := 1, P := 0, Q := 0 } }

def initSweepState : SweepState :=
  match bL with
  | _b0 :: b1 :: bRest => initSweepAux b1 [] propL bRest
  | _ => { blocks := [], tiny := { j := 904, bjn := 0, bjd := 1, ubn := 0, ubd := 1, dn := 0, dd := 1, M := 1, P := 0, Q := 0 } }

/-! ## Structural Nat.ble bottom-up mergeSort -/

def mergeAux {α : Type} (le : α → α → Bool) (x : α) (xs : List α)
    (ms : List α → List α) : List α → List α
  | [] => x :: xs
  | y :: ys =>
    match le x y with
    | true => x :: ms (y :: ys)
    | false => y :: mergeAux le x xs ms ys

def mergeSorted {α : Type} (le : α → α → Bool) : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => mergeAux le x xs (mergeSorted le xs) ys

def mergePairs {α : Type} (le : α → α → Bool) : List (List α) → List (List α)
  | a :: b :: rest => mergeSorted le a b :: mergePairs le rest
  | xs => xs

def mergeAll {α : Type} (le : α → α → Bool) : Nat → List (List α) → List α
  | _, [] => []
  | _, [a] => a
  | 0, ls => ls.flatten
  | fuel + 1, ls => mergeAll le fuel (mergePairs le ls)

def fastSort {α : Type} (le : α → α → Bool) (fuel : Nat) (xs : List α) : List α :=
  mergeAll le fuel (xs.map (fun x => [x]))

/-! ## Event reconstruction & validation -/

def evItemEq (a b : EvItem) : Bool :=
  Nat.beq a.bpn b.bpn && Nat.beq a.bpd b.bpd && Nat.beq a.j b.j && Nat.beq a.s b.s &&
  Bool.beq a.isSub b.isSub

theorem evItemEq_eq (a b : EvItem) (h : evItemEq a b = true) : a = b := by
  rcases a with ⟨abpn, abpd, aj, as_, ais⟩
  rcases b with ⟨bbpn, bbpd, bj, bs, bis⟩
  unfold evItemEq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  have e1 := Nat.eq_of_beq_eq_true h1
  have e2 := Nat.eq_of_beq_eq_true h2
  have e3 := Nat.eq_of_beq_eq_true h3
  have e4 := Nat.eq_of_beq_eq_true h4
  have e5 : ais = bis := by cases ais <;> cases bis <;> first | rfl | exact absurd h5 (by decide)
  subst e1; subst e2; subst e3; subst e4; subst e5; rfl

def evListEq : List EvItem → List EvItem → Bool
  | [], [] => true
  | a :: l₁, b :: l₂ => evItemEq a b && evListEq l₁ l₂
  | _, _ => false

theorem evListEq_eq : ∀ a b : List EvItem, evListEq a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [evListEq] at h
  | [], _ :: _, h => by simp [evListEq] at h
  | a :: l₁, b :: l₂, h => by
    unfold evListEq at h
    simp only [Bool.and_eq_true] at h
    rw [evItemEq_eq a b h.1, evListEq_eq l₁ l₂ h.2]

def classStEq (a b : ClassSt) : Bool :=
  Nat.beq a.j b.j && Nat.beq a.bjn b.bjn && Nat.beq a.bjd b.bjd &&
  Nat.beq a.ubn b.ubn && Nat.beq a.ubd b.ubd && Nat.beq a.dn b.dn &&
  Nat.beq a.dd b.dd && Nat.beq a.M b.M && Nat.beq a.P b.P && Nat.beq a.Q b.Q

theorem classStEq_eq (a b : ClassSt) (h : classStEq a b = true) : a = b := by
  rcases a with ⟨aj, abjn, abjd, aubn, aubd, adn, add, aM, aP, aQ⟩
  rcases b with ⟨bj, bbjn, bbjd, bubn, bubd, bdn, bdd, bM, bP, bQ⟩
  unfold classStEq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  have e1 := Nat.eq_of_beq_eq_true h1
  have e2 := Nat.eq_of_beq_eq_true h2
  have e3 := Nat.eq_of_beq_eq_true h3
  have e4 := Nat.eq_of_beq_eq_true h4
  have e5 := Nat.eq_of_beq_eq_true h5
  have e6 := Nat.eq_of_beq_eq_true h6
  have e7 := Nat.eq_of_beq_eq_true h7
  have e8 := Nat.eq_of_beq_eq_true h8
  have e9 := Nat.eq_of_beq_eq_true h9
  have e10 := Nat.eq_of_beq_eq_true h10
  subst e1; subst e2; subst e3; subst e4; subst e5
  subst e6; subst e7; subst e8; subst e9; subst e10; rfl

def classStListEq : List ClassSt → List ClassSt → Bool
  | [], [] => true
  | a :: l₁, b :: l₂ => classStEq a b && classStListEq l₁ l₂
  | _, _ => false

theorem classStListEq_eq : ∀ a b : List ClassSt, classStListEq a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [classStListEq] at h
  | [], _ :: _, h => by simp [classStListEq] at h
  | a :: l₁, b :: l₂, h => by
    unfold classStListEq at h
    simp only [Bool.and_eq_true] at h
    rw [classStEq_eq a b h.1, classStListEq_eq l₁ l₂ h.2]

def blocksEq : List (Nat × List ClassSt) → List (Nat × List ClassSt) → Bool
  | [], [] => true
  | (m₁, cs₁) :: l₁, (m₂, cs₂) :: l₂ =>
    Nat.beq m₁ m₂ && classStListEq cs₁ cs₂ && blocksEq l₁ l₂
  | _, _ => false

theorem blocksEq_eq : ∀ a b : List (Nat × List ClassSt), blocksEq a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [blocksEq] at h
  | [], _ :: _, h => by simp [blocksEq] at h
  | (m₁, cs₁) :: l₁, (m₂, cs₂) :: l₂, h => by
    unfold blocksEq at h
    simp only [Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1.1, classStListEq_eq cs₁ cs₂ h.1.2, blocksEq_eq l₁ l₂ h.2]

def sweepStateEq (a b : SweepState) : Bool :=
  blocksEq a.blocks b.blocks && classStEq a.tiny b.tiny

theorem sweepStateEq_eq (a b : SweepState) (h : sweepStateEq a b = true) : a = b := by
  rcases a with ⟨ab, at_⟩
  rcases b with ⟨bb, bt⟩
  unfold sweepStateEq at h
  simp only [Bool.and_eq_true] at h
  congr 1
  · exact blocksEq_eq ab bb h.1
  · exact classStEq_eq at_ bt h.2

def mkVolEv (j : Nat) (vol : Nat × Nat) (s : Nat) : EvItem :=
  match Nat.blt vol.2 (2 * vol.1) with
  | true => { bpn := vol.2 - vol.1, bpd := vol.2, j := j, s := s, isSub := false }
  | false => { bpn := vol.1, bpd := vol.2, j := j, s := s, isSub := true }

def rowEvsAux (j : Nat) (bp : Nat × Nat) (idx : Nat) :
    List (Nat × Nat × Nat × Nat) → List (EvItem × Nat × Nat) → List (EvItem × Nat × Nat)
  | [], acc => acc
  | e :: rest, acc =>
    let vol := match Nat.beq j 904 with
      | true => resL.getD (e.1 - 1) (0, 1)
      | false => (e.1 * bp.1, bp.2)
    rowEvsAux j bp (idx + 1) rest ((mkVolEv j vol e.2.2.2, j, idx) :: acc)

def canonEvsAux (bPrev : Nat × Nat) (acc : List (EvItem × Nat × Nat)) :
    List (Nat × Nat × List (Nat × Nat × Nat × Nat)) → List (Nat × Nat) → List (EvItem × Nat × Nat)
  | [(j, _D, items)], [] => rowEvsAux j (0, 1) 0 items acc
  | (j, _D, items) :: pRest, bCurr :: bRest =>
    canonEvsAux bCurr (rowEvsAux j bPrev 0 items acc) pRest bRest
  | _, _ => acc

def canonEvs : List (EvItem × Nat × Nat) :=
  (match bL with
   | _b0 :: b1 :: bRest => canonEvsAux b1 [] propL bRest
   | _ => []).reverse

def evKeyLe (a b : EvItem × Nat × Nat) : Bool :=
  let lhs := a.1.bpn * b.1.bpd
  let rhs := b.1.bpn * a.1.bpd
  Nat.blt lhs rhs ||
  (Nat.beq lhs rhs && (Nat.blt a.2.1 b.2.1 || (Nat.beq a.2.1 b.2.1 && Nat.ble a.2.2 b.2.2)))

def evList : List EvItem :=
  (fastSort evKeyLe 14 canonEvs).map (·.1)

def bpsNondecr : List EvItem → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.ble (a.bpn * b.bpd) (b.bpn * a.bpd) && bpsNondecr (b :: rest)

def checkEventsOK : Bool :=
  evList.all (fun e => Nat.blt 0 e.bpd && Nat.ble e.bpn e.bpd) &&
  bpsNondecr evList

/-! ## Blocked sweep state transitions (tail-recursive) -/

def applyEvClsAux (j : Nat) (isSub : Bool) (s : Nat) (acc : List ClassSt) :
    List ClassSt → Option (List ClassSt)
  | [] => none
  | c :: rest =>
    match Nat.beq c.j j with
    | true =>
      match isSub with
      | true =>
        match Nat.ble s c.Q with
        | true => some (acc.reverseAux ({ c with Q := c.Q - s } :: rest))
        | false => none
      | false =>
        some (acc.reverseAux ({ c with P := c.P + s } :: rest))
    | false =>
      applyEvClsAux j isSub s (c :: acc) rest

def applyEvBlocksAux (j : Nat) (isSub : Bool) (s : Nat) (acc : List (Nat × List ClassSt)) :
    List (Nat × List ClassSt) → Option (List (Nat × List ClassSt))
  | [] => none
  | (minJ, cs) :: rest =>
    match Nat.blt j minJ with
    | true => applyEvBlocksAux j isSub s ((minJ, cs) :: acc) rest
    | false =>
      match applyEvClsAux j isSub s [] cs with
      | some cs' => some (acc.reverseAux ((minJ, cs') :: rest))
      | none => none

def applyEv (st : SweepState) (ev : EvItem) : Option SweepState :=
  match Nat.beq ev.j 904 with
  | true =>
    let c := st.tiny
    match ev.isSub with
    | true =>
      match Nat.ble ev.s c.Q with
      | true => some { st with tiny := { c with Q := c.Q - ev.s } }
      | false => none
    | false =>
      some { st with tiny := { c with P := c.P + ev.s } }
  | false =>
    match applyEvBlocksAux ev.j ev.isSub ev.s [] st.blocks with
    | some blocks' => some { st with blocks := blocks' }
    | none => none

def consumeEvs (xn xd : Nat) :
    SweepState → List EvItem → Nat → Option (SweepState × List EvItem × Nat)
  | st, [], evIdx => some (st, [], evIdx)
  | st, ev :: rest, evIdx =>
    match Nat.ble (ev.bpn * xd) (xn * ev.bpd) with
    | true =>
      match applyEv st ev with
      | some st' => consumeEvs xn xd st' rest (evIdx + 1)
      | none => none
    | false =>
      some (st, ev :: rest, evIdx)

def applyPQListAux (acc : List ClassSt) :
    List ClassSt → List (Nat × Nat) → Option (List ClassSt × List (Nat × Nat))
  | [], pqs => some (acc.reverse, pqs)
  | c :: cs, (p, qv) :: pqs => applyPQListAux ({ c with P := p, Q := qv } :: acc) cs pqs
  | _ :: _, [] => none

def applyPQBlocksAux (acc : List (Nat × List ClassSt)) :
    List (Nat × List ClassSt) → List (Nat × Nat) → Option (List (Nat × List ClassSt))
  | [], [] => some (acc.reverse)
  | (minJ, cs) :: rest, pqs =>
    match applyPQListAux [] cs pqs with
    | some (cs', pqs') => applyPQBlocksAux ((minJ, cs') :: acc) rest pqs'
    | none => none
  | [], _ :: _ => none

def applyChunkPt (cp : ChunkPt) : Option SweepState :=
  match applyPQBlocksAux [] initSweepState.blocks cp.clsPQ with
  | some blocks' =>
    some { blocks := blocks', tiny := { initSweepState.tiny with P := cp.tinyPQ.1, Q := cp.tinyPQ.2 } }
  | none => none

def applyChunkPtFast (cp : ChunkPt) : Option SweepState :=
  match applyPQBlocksAux [] initSweepData.blocks cp.clsPQ with
  | some blocks' =>
    some { blocks := blocks', tiny := { initSweepData.tiny with P := cp.tinyPQ.1, Q := cp.tinyPQ.2 } }
  | none => none

def extractClsPQ : List (Nat × List ClassSt) → List (Nat × Nat)
  | [] => []
  | (_, cs) :: rest => cs.map (fun c => (c.P, c.Q)) ++ extractClsPQ rest

def cp0 : ChunkPt where
  startIdx := 0
  evIdx := 0
  prevYn := 0
  prevYd := 1
  clsPQ := extractClsPQ initSweepState.blocks
  tinyPQ := (initSweepState.tiny.P, initSweepState.tiny.Q)

def cp0Data : ChunkPt where
  startIdx := 0
  evIdx := 0
  prevYn := 0
  prevYd := 1
  clsPQ := extractClsPQ initSweepData.blocks
  tinyPQ := (initSweepData.tiny.P, initSweepData.tiny.Q)

theorem cp0Data_eq_cp0 (hinit : initSweepState = initSweepData) : cp0Data = cp0 := by
  unfold cp0Data cp0
  rw [hinit]

/-! ## Pure structural knapsack checkers -/

def bnbLoop (step : Nat → Bool) : Nat → Bool
  | 0 => true
  | c + 1 => step (c + 1) && bnbLoop step c

def bnbGoInt (entries : List (Nat × Nat × Nat)) (rn rd bRem : Nat) : Bool :=
  match entries with
  | [] => true
  | (sn, sd, v) :: rest =>
    let rnSd := rn * sd
    let snRd := sn * rd
    match Nat.ble (rnSd * v) (bRem * snRd) with
    | true => true
    | false =>
      match Nat.ble rnSd snRd with
      | true => bnbGoInt rest rn rd bRem
      | false =>
        let rdSd := rd * sd
        let cmax := (rnSd - 1) / snRd
        match Nat.beq cmax 1 with
        | true =>
          Nat.ble v bRem &&
          bnbGoInt rest (rnSd - snRd) rdSd (bRem - v) &&
          bnbGoInt rest rn rd bRem
        | false =>
          bnbLoop (fun c =>
            let cv := c * v
            Nat.ble cv bRem && bnbGoInt rest (rnSd - c * snRd) rdSd (bRem - cv)) cmax &&
          bnbGoInt rest rn rd bRem

def bnbGoExact (entries : List (Nat × Nat × Nat × Nat)) (rn rd bn bd : Nat) : Bool :=
  match entries with
  | [] => true
  | (sn, sd, hn, hd) :: rest =>
    match Nat.ble (rn * hn * bd * sd) (bn * hd * sn * rd) with
    | true => true
    | false =>
      match Nat.ble (rn * sd) (sn * rd) with
      | true => bnbGoExact rest rn rd bn bd
      | false =>
        let cmax := (rn * sd - 1) / (rd * sn)
        bnbLoop (fun c =>
          let ch := c * hn * bd
          Nat.ble ch (bn * hd) &&
            bnbGoExact rest (rn * sd - c * sn * rd) (rd * sd) (bn * hd - ch) (bd * hd)) cmax &&
        bnbGoExact rest rn rd bn bd

def isHeadEntry (capN capD : Nat) (e : Nat × Nat × Nat) : Bool :=
  Nat.ble (e.2.1 * capN) (3 * e.1 * capD)

def remComboOK (tail hints : List (Nat × Nat × Nat)) (rn rd bRem : Nat) : Bool :=
  match tail with
  | [] => true
  | (t0n, t0d, t0v) :: _ =>
    Nat.ble (rn * t0v * t0d) (bRem * t0n * rd) ||
    hints.any (fun (hrn, hrd, hbud) => Nat.ble (rn * hrd) (hrn * rd) && Nat.ble hbud bRem)

def splitPairsOK (tail hints : List (Nat × Nat × Nat)) (capN capD bud s1n s1d v1 : Nat) :
    List (Nat × Nat × Nat) → Bool
  | [] => true
  | (s2n, s2d, v2) :: rest =>
    let ok2 :=
      match Nat.blt (s1n * s2d * capD + s2n * s1d * capD) (capN * s1d * s2d) with
      | true =>
        Nat.ble (v1 + v2) bud &&
        remComboOK tail hints
          (capN * s1d * s2d - (s1n * s2d + s2n * s1d) * capD)
          (capD * s1d * s2d)
          (bud - (v1 + v2))
      | false => true
    ok2 && splitPairsOK tail hints capN capD bud s1n s1d v1 rest

def splitCombosOK (tail hints : List (Nat × Nat × Nat)) (capN capD bud : Nat) :
    List (Nat × Nat × Nat) → Bool
  | [] => remComboOK tail hints capN capD bud
  | (s1n, s1d, v1) :: rest =>
    let ok1 :=
      match Nat.blt (s1n * capD) (capN * s1d) with
      | true =>
        Nat.ble v1 bud &&
        remComboOK tail hints (capN * s1d - s1n * capD) (capD * s1d) (bud - v1) &&
        splitPairsOK tail hints capN capD bud s1n s1d v1 ((s1n, s1d, v1) :: rest)
      | false => true
    ok1 && splitCombosOK tail hints capN capD bud rest

def rateIntLe (a b : Nat × Nat × Nat) : Bool :=
  Nat.ble (b.2.2 * b.2.1 * a.1) (a.2.2 * a.2.1 * b.1)

def checkDescInt : List (Nat × Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => rateIntLe a b && checkDescInt (b :: rest)

def rateExLe (a b : Nat × Nat × Nat × Nat) : Bool :=
  Nat.ble (b.2.2.1 * b.2.1 * a.2.2.2 * a.1) (a.2.2.1 * a.2.1 * b.2.2.2 * b.1)

def checkDescEx : List (Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => rateExLe a b && checkDescEx (b :: rest)

def splitTailCheck (entries : List (Nat × Nat × Nat)) (capN capD bud : Nat)
    (hints : List (Nat × Nat × Nat)) : Bool :=
  let head := entries.filter (isHeadEntry capN capD)
  let tail := entries.filter (fun e => !(isHeadEntry capN capD e))
  hints.all (fun (hrn, hrd, hbud) =>
    Nat.blt 0 hrd &&
    bnbGoInt (tail.filter (fun (sn, sd, _) => Nat.blt (sn * hrd) (hrn * sd))) hrn hrd hbud) &&
  remComboOK tail hints capN capD bud &&
  splitCombosOK tail hints capN capD bud head

/-! ## High-speed 40-bit integer scan & validation (zero classRow/bL lookups) -/

def checkBasicRow (r : DualRow) (prevYn prevYd fn fd : Nat) (todo : List EvItem) : Bool :=
  Nat.blt 0 r.xd && Nat.blt 0 r.yd && Nat.blt 0 r.ud && Nat.blt 0 r.vd && Nat.blt 0 r.wd && Nat.blt 0 fd &&
  Nat.blt (r.xn * r.yd) (r.yn * r.xd) &&
  Nat.beq (r.xn * prevYd) (prevYn * r.xd) &&
  Nat.ble (2 * r.yn) r.yd &&
  Nat.ble (r.un * r.vd) (r.vn * r.ud) &&
  Nat.ble r.vn r.vd &&
  Nat.ble r.wn r.wd &&
  Nat.ble fd fn &&
  (match todo with | [] => true | ev :: _ => Nat.ble (r.yn * ev.bpd) (ev.bpn * r.yd)) &&
  (match Nat.beq r.k 904 with
   | true => true
   | false => Nat.ble 2 r.k && Nat.ble r.k 903) &&
  (match Nat.blt 0 r.anc with
   | true => Nat.ble 2 r.anc && Nat.ble r.anc 342 && Nat.blt r.anc r.k && Nat.ble (3 * r.yn) r.yd
   | false => true)

def checkThrClass (r : DualRow) (c : ClassSt) : Bool :=
  Nat.ble (c.bjn * r.xd) (r.xn * c.bjd) &&
  Nat.ble (r.yn * c.ubd) (c.ubn * r.yd) &&
  (match Nat.ble r.k 342 with
   | false => true
   | true =>
     Nat.blt 0 c.dd && Nat.ble c.dn c.dd &&
     Nat.ble (c.dd * r.ud * r.wd) ((c.dd + c.dn) * r.un * r.wd + (c.dd - c.dn) * r.wn * r.ud) &&
     Nat.ble (c.dd * r.ud * r.vd) (c.dn * r.un * r.vd + c.dd * r.vn * r.ud) &&
     Nat.ble (c.dd * r.vd * r.ud * r.wd)
       ((c.dd - c.dn) * r.vn * r.ud * r.wd + 2 * c.dn * r.un * r.vd * r.wd +
         c.dn * (r.wd - r.wn) * r.vd * r.ud))

def checkAncClass (r : DualRow) (c : ClassSt) : Bool :=
  Nat.ble (r.yn * c.bjd) (c.bjn * r.yd) &&
  Nat.ble (r.yn * c.ubd + c.ubn * r.yd) (r.yd * c.ubd) &&
  Nat.ble (r.xd * c.ubd) (r.xn * c.ubd + 2 * c.ubn * r.xd) &&
  Nat.blt 0 c.dd && Nat.ble c.dn c.dd &&
  let gn := r.yd * c.ubd - r.yn * c.ubd - c.ubn * r.yd
  let gd := r.yd * c.ubd
  Nat.blt (c.bjn * gd) (gn * c.bjd) &&
  Nat.blt (gn * c.ubd) (c.ubn * gd) &&
  Nat.ble (c.dn * ((r.wd - r.wn) * (gn * c.bjd - c.bjn * gd))) (c.dd * (r.wd * gd * c.bjd))

def pushInt1 (Dint sn sd pNum pDen bestV : Nat) (acc : List (Nat × Nat × Nat)) :
    Nat × List (Nat × Nat × Nat) :=
  match Nat.ble (pNum * sd) (pDen * (bestV * sd + Dint * sn)) with
  | true => (bestV, acc)
  | false =>
    let md := pDen * sd
    let vNew := (pNum * sd - pDen * Dint * sn + md - 1) / md
    (vNew, (sn, sd, vNew) :: acc)

def pushIntCap (capN capD Dint sn sd pNum pDen bestV : Nat) (acc : List (Nat × Nat × Nat)) :
    Nat × List (Nat × Nat × Nat) :=
  match Nat.blt (sn * capD) (capN * sd) with
  | true => pushInt1 Dint sn sd pNum pDen bestV acc
  | false => (bestV, acc)

/-- Scan all classes `j = 903 .. 2` in a single pass, sharing `j > k` prefix between unit and gap,
    and validating `k` and `anc` metadata in-place. -/
def scanClsInt (r : DualRow) (wLo wHi Dint : Nat) :
    List ClassSt → Nat → List (Nat × Nat × Nat) → Nat → List (Nat × Nat × Nat) →
    Bool → Bool → (Bool × Bool × Nat × List (Nat × Nat × Nat) × List (Nat × Nat × Nat))
  | [], bestU, accU, _bestG, accG, seenK, seenAnc =>
    let (_, accU') := pushInt1 Dint 1 2 wHi 1 bestU accU
    (seenK, seenAnc, bestU, accU', accG)
  | ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩ :: rest, bestU, accU, bestG, accG, seenK, seenAnc =>
    let wUse := match Nat.ble P Q with | true => wHi | false => wLo
    let num := P * (SV - wUse) + Q * wUse
    match Nat.blt r.k j with
    | true =>
      -- j > r.k: shared prefix! (Note r.anc < r.k so j ≠ r.anc; b_j < b_k ≤ x_r < y_r)
      match Nat.blt (bjn * r.yd) (r.yn * bjd) with
      | false => (false, false, 0, [], [])
      | true =>
        let (bestU', accU') := pushInt1 Dint bjn bjd num M bestU accU
        scanClsInt r wLo wHi Dint rest bestU' accU' bestU' accU' seenK seenAnc
    | false =>
      match Nat.beq j r.k with
      | true =>
        let c : ClassSt := ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩
        match checkThrClass r c with
        | false => (false, false, 0, [], [])
        | true =>
          match Nat.ble r.k 342 with
          | true =>
            let (bestU', accU') :=
              match Nat.beq (bjn * r.xd) (r.xn * bjd) with
              | true => pushInt1 Dint bjn bjd (SV * r.vn) r.vd bestU accU
              | false =>
                let (b1, a1) := pushInt1 Dint bjn bjd (SV * r.un) r.ud bestU accU
                pushInt1 Dint r.xn r.xd (SV * r.vn) r.vd b1 a1
            let (_, accG') := pushIntCap r.yn r.yd Dint bjn bjd (SV * r.un) r.ud bestG accG
            scanClsInt r wLo wHi Dint rest bestU' accU' 0 accG' true seenAnc
          | false =>
            let (bestU', accU') := pushInt1 Dint bjn bjd num M bestU accU
            let (_, accG') := pushIntCap r.yn r.yd Dint bjn bjd num M bestG accG
            scanClsInt r wLo wHi Dint rest bestU' accU' 0 accG' true seenAnc
      | false =>
        -- j < r.k: only unit updates (anc may match here)
        match Nat.blt 0 r.anc && Nat.beq j r.anc with
        | true =>
          let c : ClassSt := ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩
          match checkAncClass r c with
          | false => (false, false, 0, [], [])
          | true =>
            let gn := r.yd * ubd - r.yn * ubd - ubn * r.yd
            let gd := r.yd * ubd
            let bnNum := (r.wd - r.wn) * (gn * bjd - bjn * gd)
            let bnDen := r.wd * gd * bjd
            let ancD := (dd + dn) * bnDen
            let lowN := dd * bnDen - dn * bnNum
            let hiN := dd * bnDen + dd * bnNum
            let (b1, a1) := pushInt1 Dint bjn bjd (SV * lowN) ancD bestU accU
            let (bestU', accU') := pushInt1 Dint gn gd (SV * hiN) ancD b1 a1
            scanClsInt r wLo wHi Dint rest bestU' accU' bestG accG seenK true
        | false =>
          let (bestU', accU') := pushInt1 Dint bjn bjd num M bestU accU
          scanClsInt r wLo wHi Dint rest bestU' accU' bestG accG seenK seenAnc

def scanBlockInt (r : DualRow) (wLo wHi Dint : Nat) :
    List ClassSt → Nat → List (Nat × Nat × Nat) → Nat → List (Nat × Nat × Nat) →
    Bool → Bool → (Bool × Bool × Nat × List (Nat × Nat × Nat) × Nat × List (Nat × Nat × Nat))
  | [], bU, aU, bG, aG, sK, sA => (sK, sA, bU, aU, bG, aG)
  | ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩ :: cRest, bU, aU, bG, aG, sK, sA =>
    let wUse := match Nat.ble P Q with | true => wHi | false => wLo
    let num := P * (SV - wUse) + Q * wUse
    match Nat.blt r.k j with
    | true =>
      match Nat.blt (bjn * r.yd) (r.yn * bjd) with
      | false => (false, false, 0, [], 0, [])
      | true =>
        let (bU', aU') := pushInt1 Dint bjn bjd num M bU aU
        scanBlockInt r wLo wHi Dint cRest bU' aU' bU' aU' sK sA
    | false =>
      match Nat.beq j r.k with
      | true =>
        let c : ClassSt := ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩
        match checkThrClass r c with
        | false => (false, false, 0, [], 0, [])
        | true =>
          match Nat.ble r.k 342 with
          | true =>
            let (bU', aU') :=
              match Nat.beq (bjn * r.xd) (r.xn * bjd) with
              | true => pushInt1 Dint bjn bjd (SV * r.vn) r.vd bU aU
              | false =>
                let (b1, a1) := pushInt1 Dint bjn bjd (SV * r.un) r.ud bU aU
                pushInt1 Dint r.xn r.xd (SV * r.vn) r.vd b1 a1
            let (_, aG') := pushIntCap r.yn r.yd Dint bjn bjd (SV * r.un) r.ud bG aG
            scanBlockInt r wLo wHi Dint cRest bU' aU' 0 aG' true sA
          | false =>
            let (bU', aU') := pushInt1 Dint bjn bjd num M bU aU
            let (_, aG') := pushIntCap r.yn r.yd Dint bjn bjd num M bG aG
            scanBlockInt r wLo wHi Dint cRest bU' aU' 0 aG' true sA
      | false =>
        match Nat.blt 0 r.anc && Nat.beq j r.anc with
        | true =>
          let c : ClassSt := ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩
          match checkAncClass r c with
          | false => (false, false, 0, [], 0, [])
          | true =>
            let gn := r.yd * ubd - r.yn * ubd - ubn * r.yd
            let gd := r.yd * ubd
            let bnNum := (r.wd - r.wn) * (gn * bjd - bjn * gd)
            let bnDen := r.wd * gd * bjd
            let ancD := (dd + dn) * bnDen
            let lowN := dd * bnDen - dn * bnNum
            let hiN := dd * bnDen + dd * bnNum
            let (b1, a1) := pushInt1 Dint bjn bjd (SV * lowN) ancD bU aU
            let (bU', aU') := pushInt1 Dint gn gd (SV * hiN) ancD b1 a1
            scanBlockInt r wLo wHi Dint cRest bU' aU' bG aG sK true
        | false =>
          let (bU', aU') := pushInt1 Dint bjn bjd num M bU aU
          scanBlockInt r wLo wHi Dint cRest bU' aU' bG aG sK sA

def scanBlocksInt (r : DualRow) (wLo wHi Dint : Nat) :
    List (Nat × List ClassSt) → Nat → List (Nat × Nat × Nat) → Nat → List (Nat × Nat × Nat) →
    Bool → Bool → (Bool × Bool × List (Nat × Nat × Nat) × List (Nat × Nat × Nat))
  | [], bestU, accU, _bestG, accG, seenK, seenAnc =>
    let (_, accU') := pushInt1 Dint 1 2 wHi 1 bestU accU
    (seenK, seenAnc, accU'.reverse, accG.reverse)
  | (_, cs) :: rest, bestU, accU, bestG, accG, seenK, seenAnc =>
    let (sK', sA', bU', aU', bG', aG') :=
      scanBlockInt r wLo wHi Dint cs bestU accU bestG accG seenK seenAnc
    scanBlocksInt r wLo wHi Dint rest bU' aU' bG' aG' sK' sA'

def scanBlockPlain (wLo wHi swLo swHi Dint : Nat) :
    List ClassSt → Nat → List (Nat × Nat × Nat) → Nat × List (Nat × Nat × Nat)
  | [], bU, aU => (bU, aU)
  | ⟨_, bjn, bjd, _, _, _, _, M, P, Q⟩ :: rest, bU, aU =>
    let num :=
      match Nat.beq P Q with
      | true => P * SV
      | false =>
        match Nat.ble P Q with
        | true => P * swHi + Q * wHi
        | false => P * swLo + Q * wLo
    match Nat.ble (num * bjd) (M * (bU * bjd + Dint * bjn)) with
    | true => scanBlockPlain wLo wHi swLo swHi Dint rest bU aU
    | false =>
      let md := M * bjd
      let vNew := (num * bjd - M * Dint * bjn + md - 1) / md
      scanBlockPlain wLo wHi swLo swHi Dint rest vNew ((bjn, bjd, vNew) :: aU)

def scanBlocksOpt (r : DualRow) (wLo wHi swLo swHi Dint : Nat) :
    List (Nat × List ClassSt) → Nat → List (Nat × Nat × Nat) → Nat → List (Nat × Nat × Nat) →
    Bool → Bool → (Bool × Bool × List (Nat × Nat × Nat) × List (Nat × Nat × Nat))
  | [], bestU, accU, _bestG, accG, seenK, seenAnc =>
    let (_, accU') := pushInt1 Dint 1 2 wHi 1 bestU accU
    (seenK, seenAnc, accU'.reverse, accG.reverse)
  | (minJ, cs) :: rest, bestU, accU, bestG, accG, seenK, seenAnc =>
    match Nat.blt r.k minJ with
    | true =>
      let (bU', aU') := scanBlockPlain wLo wHi swLo swHi Dint cs bestU accU
      scanBlocksOpt r wLo wHi swLo swHi Dint rest bU' aU' bU' aU' seenK seenAnc
    | false =>
      match seenK && seenAnc with
      | true =>
        let (bU', aU') := scanBlockPlain wLo wHi swLo swHi Dint cs bestU accU
        scanBlocksOpt r wLo wHi swLo swHi Dint rest bU' aU' bestG accG true true
      | false =>
        let (sK', sA', bU', aU', bG', aG') :=
          scanBlockInt r wLo wHi Dint cs bestU accU bestG accG seenK seenAnc
        scanBlocksOpt r wLo wHi swLo swHi Dint rest bU' aU' bG' aG' sK' sA'

/-! ## Exact rational scan (only called on the <= 367 zero-slack calls) -/

def pushSurpEx (capN capD Dn Dd sn sd hn hd : Nat)
    (accSt : Nat × Nat × List (Nat × Nat × Nat × Nat)) :
    Nat × Nat × List (Nat × Nat × Nat × Nat) :=
  let (bestN, bestD, acc) := accSt
  match Nat.blt (sn * capD) (capN * sd) && Nat.blt (sn * hd * Dn) (hn * sd * Dd) with
  | true =>
    let surpN := hn * sd * Dd - sn * hd * Dn
    let surpD := hd * sd * Dd
    match Nat.blt (bestN * surpD) (surpN * bestD) with
    | true => (surpN, surpD, (sn, sd, surpN, surpD) :: acc)
    | false => accSt
  | false => accSt

def scanUnitExCls (r : DualRow) (Dn Dd wLo wHi swLo swHi Dlo : Nat) :
    List ClassSt → Nat × Nat × List (Nat × Nat × Nat × Nat) →
    Nat × Nat × List (Nat × Nat × Nat × Nat)
  | [], accSt => accSt
  | c :: rest, accSt =>
    let accSt' :=
      match Nat.beq c.j r.k && Nat.ble r.k 342 with
      | true =>
        match Nat.beq (c.bjn * r.xd) (r.xn * c.bjd) with
        | true => pushSurpEx 1 1 Dn Dd c.bjn c.bjd r.vn r.vd accSt
        | false =>
          let a1 := pushSurpEx 1 1 Dn Dd c.bjn c.bjd r.un r.ud accSt
          pushSurpEx 1 1 Dn Dd r.xn r.xd r.vn r.vd a1
      | false =>
        match Nat.blt 0 r.anc && Nat.beq c.j r.anc with
        | true =>
          let gn := r.yd * c.ubd - r.yn * c.ubd - c.ubn * r.yd
          let gd := r.yd * c.ubd
          let bnNum := (r.wd - r.wn) * (gn * c.bjd - c.bjn * gd)
          let bnDen := r.wd * gd * c.bjd
          let ancD := (c.dd + c.dn) * bnDen
          let lowN := c.dd * bnDen - c.dn * bnNum
          let hiN := c.dd * bnDen + c.dd * bnNum
          let a1 := pushSurpEx 1 1 Dn Dd c.bjn c.bjd lowN ancD accSt
          pushSurpEx 1 1 Dn Dd gn gd hiN ancD a1
        | false =>
          let num :=
            match Nat.beq c.P c.Q with
            | true => c.P * SV
            | false =>
              match Nat.ble c.P c.Q with
              | true => c.P * swHi + c.Q * wHi
              | false => c.P * swLo + c.Q * wLo
          match Nat.ble (num * c.bjd) (c.M * Dlo * c.bjn) with
          | true => accSt
          | false =>
            pushSurpEx 1 1 Dn Dd c.bjn c.bjd (c.P * (r.wd - r.wn) + c.Q * r.wn) (c.M * r.wd) accSt
    scanUnitExCls r Dn Dd wLo wHi swLo swHi Dlo rest accSt'

def scanUnitExBlocks (r : DualRow) (Dn Dd wLo wHi swLo swHi Dlo : Nat) :
    List (Nat × List ClassSt) → Nat × Nat × List (Nat × Nat × Nat × Nat) →
    List (Nat × Nat × Nat × Nat)
  | [], accSt => (pushSurpEx 1 1 Dn Dd 1 2 r.wn r.wd accSt).2.2.reverse
  | (_, cs) :: rest, accSt =>
    scanUnitExBlocks r Dn Dd wLo wHi swLo swHi Dlo rest
      (scanUnitExCls r Dn Dd wLo wHi swLo swHi Dlo cs accSt)

def scanGapExCls (r : DualRow) (Dn Dd : Nat) :
    List ClassSt → Nat × Nat × List (Nat × Nat × Nat × Nat) →
    Nat × Nat × List (Nat × Nat × Nat × Nat)
  | [], accSt => accSt
  | c :: rest, accSt =>
    let accSt' :=
      match Nat.blt c.j r.k with
      | true => accSt
      | false =>
        match Nat.beq c.j r.k && Nat.ble r.k 342 with
        | true => pushSurpEx r.yn r.yd Dn Dd c.bjn c.bjd r.un r.ud accSt
        | false =>
          pushSurpEx r.yn r.yd Dn Dd c.bjn c.bjd (c.P * (r.wd - r.wn) + c.Q * r.wn) (c.M * r.wd) accSt
    scanGapExCls r Dn Dd rest accSt'

def scanGapExBlocks (r : DualRow) (Dn Dd : Nat) :
    List (Nat × List ClassSt) → Nat × Nat × List (Nat × Nat × Nat × Nat) →
    List (Nat × Nat × Nat × Nat)
  | [], accSt => accSt.2.2.reverse
  | (_, cs) :: rest, accSt => scanGapExBlocks r Dn Dd rest (scanGapExCls r Dn Dd cs accSt)

/-! ## Row checking & chunk runner -/

def allLpOK (capN capD budInt : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (sn, sd, v) :: rest =>
    Nat.ble (capN * v * sd) (budInt * sn * capD) && allLpOK capN capD budInt rest

def solveIntList (entsRaw : List (Nat × Nat × Nat)) (capN capD budInt : Nat)
    (splitHints? : Option (List (Nat × Nat × Nat))) : Bool :=
  match entsRaw with
  | [] => true
  | _ =>
    match allLpOK capN capD budInt entsRaw with
    | true => true
    | false =>
      let ents := fastSort rateIntLe 9 entsRaw
      checkDescInt ents &&
      match splitHints? with
      | some hints => splitTailCheck ents capN capD budInt hints
      | none => bnbGoInt ents capN capD budInt

def solveExactList (kept : List (Nat × Nat × Nat × Nat)) (capN capD budN budD : Nat) : Bool :=
  match kept with
  | [] => true
  | _ =>
    let sorted := fastSort rateExLe 9 kept
    checkDescEx sorted && bnbGoExact sorted capN capD budN budD

def popHint (idx : Nat) (isGap : Bool)
    (exC : List (Nat × Bool)) (spC : List (Nat × Bool × List (Nat × Nat × Nat))) :
    Bool × Option (List (Nat × Nat × Nat)) × List (Nat × Bool) ×
      List (Nat × Bool × List (Nat × Nat × Nat)) :=
  match exC with
  | (ei, eg) :: exRest =>
    match Nat.beq ei idx && Bool.beq eg isGap with
    | true => (true, none, exRest, spC)
    | false =>
      match spC with
      | (si, sg, hs) :: spRest =>
        match Nat.beq si idx && Bool.beq sg isGap with
        | true => (false, some hs, exC, spRest)
        | false => (false, none, exC, spC)
      | [] => (false, none, exC, [])
  | [] =>
    match spC with
    | (si, sg, hs) :: spRest =>
      match Nat.beq si idx && Bool.beq sg isGap with
      | true => (false, some hs, [], spRest)
      | false => (false, none, [], spC)
    | [] => (false, none, [], [])

def checkRowG2Core (r : DualRow) (st' : SweepState) (fn fd : Nat)
    (exU : Bool) (spU : Option (List (Nat × Nat × Nat)))
    (exG : Bool) (spG : Option (List (Nat × Nat × Nat))) : Bool :=
  let tnRaw := fn * (st'.tiny.P * (r.wd - r.wn) + st'.tiny.Q * r.wn) * Bd
  let tdRaw := fd * st'.tiny.M * r.wd * Bn
  let Dint := (SV * tnRaw + tdRaw - 1) / tdRaw
  let wLo := (SV * r.wn) / r.wd
  let wHi := (SV * r.wn + r.wd - 1) / r.wd
  let swLo := SV - wLo
  let swHi := SV - wHi
  -- Check y ≤ b_903 if r.k == 904 using st'.blocks head!
  let k904OK :=
    match Nat.beq r.k 904 with
    | false => true
    | true =>
      match st'.blocks with
      | (_, c0 :: _) :: _ => Nat.beq c0.j 903 && Nat.ble (r.yn * c0.bjd) (c0.bjn * r.yd)
      | _ => false
  k904OK &&
  Nat.ble (Dint * Rd) (Rn * SV) &&
  Nat.ble ((r.yd * SV + r.yn * Dint) * Rd) (Rn * r.yd * SV) &&
  let initSeenK := Nat.beq r.k 904
  let initSeenAnc := Nat.beq r.anc 0
  let (seenK, seenAnc, unitEnts, gapEnts) :=
    scanBlocksOpt r wLo wHi swLo swHi Dint st'.blocks 0 [] 0 [] initSeenK initSeenAnc
  seenK && seenAnc &&
  (match exU || exG with
   | false =>
     let budU := (Rn * SV - Dint * Rd) / Rd
     let budG := (Rn * r.yd * SV - (r.yd * SV + r.yn * Dint) * Rd) / (Rd * r.yd)
     solveIntList unitEnts 1 1 budU spU &&
     (Nat.beq r.k 904 || solveIntList gapEnts r.yn r.yd budG spG)
   | true =>
     let (Dn, Dd) := fracRed tnRaw tdRaw
     Nat.blt 0 Dd &&
     Nat.ble (Dn * Rd) (Rn * Dd) &&
     Nat.ble ((r.yd * Dd + r.yn * Dn) * Rd) (Rn * r.yd * Dd) &&
     let uOK :=
       match exU with
       | true =>
         let Dlo := (SV * Dn) / Dd
         let uEx := scanUnitExBlocks r Dn Dd wLo wHi swLo swHi Dlo st'.blocks (0, 1, [])
         solveExactList uEx 1 1 (Rn * Dd - Dn * Rd) (Rd * Dd)
       | false =>
         solveIntList unitEnts 1 1 ((Rn * SV - Dint * Rd) / Rd) spU
     let gOK :=
       Nat.beq r.k 904 ||
       match exG with
       | true =>
         let gEx := scanGapExBlocks r Dn Dd st'.blocks (0, 1, [])
         solveExactList gEx r.yn r.yd (Rn * r.yd * Dd - (r.yd * Dd + r.yn * Dn) * Rd) (Rd * r.yd * Dd)
       | false =>
         solveIntList gapEnts r.yn r.yd ((Rn * r.yd * SV - (r.yd * SV + r.yn * Dint) * Rd) / (Rd * r.yd)) spG
     uOK && gOK)

def checkG2ChunkAux :
    Nat → List DualRow → SweepState → List EvItem → Nat → Nat → Nat →
    List (Nat × Nat × Nat) → List (Nat × Bool) → List (Nat × Bool × List (Nat × Nat × Nat)) →
    Option (Nat × SweepState × Nat × Nat × Nat)
  | idx, [], st, _evs, evIdx, prevYn, prevYd, _tinyC, _exC, _spC =>
    some (idx, st, evIdx, prevYn, prevYd)
  | idx, r :: rest, st, evs, evIdx, prevYn, prevYd, tinyC, exC, spC =>
    let (fn, fd, tinyC') :=
      match tinyC with
      | (ti, fn', fd') :: tr => match Nat.beq ti idx with | true => (fn', fd', tr) | false => (1, 1, tinyC)
      | [] => (1, 1, [])
    match consumeEvs r.xn r.xd st evs evIdx with
    | none => none
    | some (st', todo', evIdx') =>
      match checkBasicRow r prevYn prevYd fn fd todo' with
      | false => none
      | true =>
        let (exU, spU, ex1, sp1) := popHint idx false exC spC
        let (exG, spG, ex2, sp2) :=
          match Nat.beq r.k 904 with | true => (false, none, ex1, sp1) | false => popHint idx true ex1 sp1
        match checkRowG2Core r st' fn fd exU spU exG spG with
        | false => none
        | true => checkG2ChunkAux (idx + 1) rest st' todo' evIdx' r.yn r.yd tinyC' ex2 sp2

def checkG2Chunk (startPt endPt : ChunkPt) : Bool :=
  match applyChunkPt startPt with
  | none => false
  | some st0 =>
    let rows := (dualsList.drop startPt.startIdx).take (endPt.startIdx - startPt.startIdx)
    let tinyC := tinyFList.dropWhile (fun t => Nat.blt t.1 startPt.startIdx)
    let exC := exactCalls.dropWhile (fun t => Nat.blt t.1 startPt.startIdx)
    let spC := splitHintsList.dropWhile (fun t => Nat.blt t.1 startPt.startIdx)
    match checkG2ChunkAux startPt.startIdx rows st0 (evList.drop startPt.evIdx) startPt.evIdx
        startPt.prevYn startPt.prevYd tinyC exC spC with
    | none => false
    | some (endIdx, stEnd, evIdxEnd, ynEnd, ydEnd) =>
      Nat.beq endIdx endPt.startIdx &&
      Nat.beq evIdxEnd endPt.evIdx &&
      Nat.beq ynEnd endPt.prevYn &&
      Nat.beq ydEnd endPt.prevYd &&
      (extractClsPQ stEnd.blocks == endPt.clsPQ) &&
      (stEnd.tiny.P == endPt.tinyPQ.1 && stEnd.tiny.Q == endPt.tinyPQ.2)

def checkG2ChunkFast (startPt endPt : ChunkPt) : Bool :=
  match applyChunkPtFast startPt with
  | none => false
  | some st0 =>
    let rows := (dualsList.drop startPt.startIdx).take (endPt.startIdx - startPt.startIdx)
    let tinyC := tinyFList.dropWhile (fun t => Nat.blt t.1 startPt.startIdx)
    let exC := exactCalls.dropWhile (fun t => Nat.blt t.1 startPt.startIdx)
    let spC := splitHintsList.dropWhile (fun t => Nat.blt t.1 startPt.startIdx)
    match checkG2ChunkAux startPt.startIdx rows st0 (evListData.drop startPt.evIdx) startPt.evIdx
        startPt.prevYn startPt.prevYd tinyC exC spC with
    | none => false
    | some (endIdx, stEnd, evIdxEnd, ynEnd, ydEnd) =>
      Nat.beq endIdx endPt.startIdx &&
      Nat.beq evIdxEnd endPt.evIdx &&
      Nat.beq ynEnd endPt.prevYn &&
      Nat.beq ydEnd endPt.prevYd &&
      (extractClsPQ stEnd.blocks == endPt.clsPQ) &&
      (stEnd.tiny.P == endPt.tinyPQ.1 && stEnd.tiny.Q == endPt.tinyPQ.2)

theorem checkG2ChunkFast_eq (hevs : evList = evListData) (hinit : initSweepState = initSweepData)
    (startPt endPt : ChunkPt) :
    checkG2ChunkFast startPt endPt = checkG2Chunk startPt endPt := by
  unfold checkG2ChunkFast checkG2Chunk applyChunkPtFast applyChunkPt
  rw [← hevs, ← hinit]

/-! ## Section 1: Surplus-based Pricing Reduction -/

open Classical Finset

theorem pricing_core_surp {ι : Type*} [DecidableEq ι] (Ty : Finset ι)
    (ps sv : ι → ℝ) (prox : Item → Option ι) (D : ℝ) (wt : Item → ℝ)
    (htiny : ∀ x, prox x = none → wt x ≤ D * x.size)
    (hdisc : ∀ x j, prox x = some j → j ∈ Ty ∧ ps j < x.size ∧ wt x - D * x.size ≤ sv j)
    (B : List Item) :
    weightOf wt B ≤ D * load B + ∑ j ∈ Ty, (proxyCount prox B j : ℝ) * sv j ∧
    (∑ j ∈ Ty, (proxyCount prox B j : ℝ) * ps j) ≤ load B ∧
    ((∃ x ∈ B, (prox x).isSome) → (∑ j ∈ Ty, (proxyCount prox B j : ℝ) * ps j) < load B) := by
  induction B with
  | nil => simp [weightOf, proxyCount]
  | cons x B ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have hsplit : ∀ f : ι → ℝ, ∑ j ∈ Ty, (proxyCount prox (x :: B) j : ℝ) * f j =
        ∑ j ∈ Ty, (proxyCount prox B j : ℝ) * f j +
          ∑ j ∈ Ty, (if prox x = some j then f j else 0) := by
      intro f
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [proxyCount_cons]; split_ifs <;> push_cast <;> ring
    rw [hsplit, hsplit]
    simp only [weightOf, List.map_cons, List.sum_cons, load_cons] at ih1 ⊢
    have hxpos := x.pos
    cases hpx : prox x with
    | none =>
      simp only [reduceCtorEq, ite_false, Finset.sum_const_zero, add_zero]
      have := htiny x hpx
      refine ⟨by nlinarith, by linarith, ?_⟩
      rintro ⟨y, hy, hys⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [hpx] at hys; simp at hys
      · have := ih3 ⟨y, hy, hys⟩; linarith
    | some j₀ =>
      obtain ⟨hj₀, hps, hwt⟩ := hdisc x j₀ hpx
      have hsum : ∀ f : ι → ℝ, ∑ j ∈ Ty, (if some j₀ = some j then f j else 0) = f j₀ := by
        intro f
        simp only [Option.some.injEq]
        rw [Finset.sum_ite_eq Ty j₀ f, ite_eq_left hj₀]
      rw [hsum, hsum]
      refine ⟨?_, by linarith, fun _ => by linarith⟩
      linarith

theorem pricing_bound_surp {ι : Type*} [DecidableEq ι] (Ty : Finset ι)
    (ps sv : ι → ℝ) (prox : Item → Option ι) (D c K : ℝ) (wt : Item → ℝ) (hD : 0 ≤ D)
    (htiny : ∀ x, prox x = none → wt x ≤ D * x.size)
    (hdisc : ∀ x j, prox x = some j → j ∈ Ty ∧ ps j < x.size ∧ wt x - D * x.size ≤ sv j)
    (hknap : ∀ m : ι → ℕ, ((∀ j ∈ Ty, m j = 0) ∨ (∑ j ∈ Ty, (m j : ℝ) * ps j) < c) →
      ∑ j ∈ Ty, (m j : ℝ) * sv j ≤ K)
    (B : List Item) (hB : load B ≤ c) :
    weightOf wt B ≤ c * D + K := by
  obtain ⟨h1, -, h3⟩ := pricing_core_surp Ty ps sv prox D wt htiny hdisc B
  have hfeas : (∀ j ∈ Ty, proxyCount prox B j = 0) ∨
      (∑ j ∈ Ty, (proxyCount prox B j : ℝ) * ps j) < c := by
    by_cases hany : ∃ x ∈ B, (prox x).isSome
    · exact Or.inr (lt_of_lt_of_le (h3 hany) hB)
    · left
      intro j _
      unfold proxyCount
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx hpx
      exact hany ⟨x, hx, by simp at hpx; simp [hpx]⟩
  have hK := hknap (proxyCount prox B) hfeas
  have : D * load B ≤ D * c := mul_le_mul_of_nonneg_left hB hD
  linarith

theorem bin_weight_le_of_pricing_surp {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (wt : Item → ℝ) (t y D₁ D₂ R : ℝ) (_hty : t < y) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (Ty₁ : Finset ι₁) (ps₁ sv₁ : ι₁ → ℝ) (prox₁ : Item → Option ι₁) (K₁ : ℝ)
    (htiny₁ : ∀ x, x.size < 1 - t → prox₁ x = none → wt x ≤ D₁ * x.size)
    (hdisc₁ : ∀ x j, x.size < 1 - t → prox₁ x = some j →
      j ∈ Ty₁ ∧ ps₁ j < x.size ∧ wt x - D₁ * x.size ≤ sv₁ j)
    (hknap₁ : ∀ m : ι₁ → ℕ, ((∀ j ∈ Ty₁, m j = 0) ∨ (∑ j ∈ Ty₁, (m j : ℝ) * ps₁ j) < 1) →
      ∑ j ∈ Ty₁, (m j : ℝ) * sv₁ j ≤ K₁)
    (hR₁ : D₁ + K₁ ≤ R)
    (hbig : ∀ x, 1 - t ≤ x.size → wt x ≤ 1)
    (Ty₂ : Finset ι₂) (ps₂ sv₂ : ι₂ → ℝ) (prox₂ : Item → Option ι₂) (K₂ : ℝ)
    (htiny₂ : ∀ x, x.size ≤ t → prox₂ x = none → wt x ≤ D₂ * x.size)
    (hdisc₂ : ∀ x j, x.size ≤ t → prox₂ x = some j →
      j ∈ Ty₂ ∧ ps₂ j < x.size ∧ wt x - D₂ * x.size ≤ sv₂ j)
    (hknap₂ : ∀ m : ι₂ → ℕ, ((∀ j ∈ Ty₂, m j = 0) ∨ (∑ j ∈ Ty₂, (m j : ℝ) * ps₂ j) < y) →
      ∑ j ∈ Ty₂, (m j : ℝ) * sv₂ j ≤ K₂)
    (hR₂ : 1 + y * D₂ + K₂ ≤ R)
    (B : List Item) (hB : load B ≤ 1) : weightOf wt B ≤ R := by
  by_cases hx : ∃ x₀ ∈ B, 1 - t ≤ x₀.size
  · obtain ⟨x₀, hx₀, hbig₀⟩ := hx
    have hperm := List.perm_cons_erase hx₀
    have hrest : load (B.erase x₀) ≤ t := by
      have := load_perm hperm; rw [load_cons] at this; linarith
    have hsmall : ∀ x ∈ B.erase x₀, x.size ≤ t := by
      intro x hx'
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hx'
      have : x.size ≤ load (B.erase x₀) := by
        rw [hsplit]; simp only [load_append, load_cons]
        linarith [load_nonneg pre, load_nonneg post]
      linarith
    let prox₂' : Item → Option ι₂ := fun x => if x.size ≤ t then prox₂ x else none
    let wt' : Item → ℝ := fun x => if x.size ≤ t then wt x else D₂ * x.size
    have hrestw := pricing_bound_surp Ty₂ ps₂ sv₂ prox₂' D₂ y K₂ wt' hD₂
      (fun x hx' => by
        simp only [prox₂', wt'] at hx' ⊢
        split_ifs at hx' ⊢ with h
        · exact htiny₂ x h hx'
        · exact le_rfl)
      (fun x j hx' => by
        simp only [prox₂', wt'] at hx' ⊢
        split_ifs at hx' ⊢ with h
        have hd := hdisc₂ x j h hx'
        exact ⟨hd.1, hd.2.1, hd.2.2⟩)
      hknap₂ (B.erase x₀) (by linarith)
    have heq : weightOf wt' (B.erase x₀) = weightOf wt (B.erase x₀) := by
      unfold weightOf; congr 1
      apply List.map_congr_left
      intro x hx'; simp only [wt', ite_eq_left (hsmall x hx')]
    rw [weightOf_perm wt hperm]
    simp only [weightOf, List.map_cons, List.sum_cons]
    have := hbig x₀ hbig₀
    unfold weightOf at heq hrestw
    linarith
  · push Not at hx
    let prox₁' : Item → Option ι₁ := fun x => if x.size < 1 - t then prox₁ x else none
    let wt' : Item → ℝ := fun x => if x.size < 1 - t then wt x else D₁ * x.size
    have h := pricing_bound_surp Ty₁ ps₁ sv₁ prox₁' D₁ 1 K₁ wt' hD₁
      (fun x hx' => by
        simp only [prox₁', wt'] at hx' ⊢
        split_ifs at hx' ⊢ with h
        · exact htiny₁ x h hx'
        · exact le_rfl)
      (fun x j hx' => by
        simp only [prox₁', wt'] at hx' ⊢
        split_ifs at hx' ⊢ with h
        have hd := hdisc₁ x j h hx'
        exact ⟨hd.1, hd.2.1, hd.2.2⟩)
      hknap₁ B hB
    have heq : weightOf wt' B = weightOf wt B := by
      unfold weightOf; congr 1
      apply List.map_congr_left
      intro x hx'; simp only [wt', ite_eq_left (hx x hx')]
    unfold weightOf at heq h ⊢
    linarith

/-! ## Section 2: Sort, Knapsack & Split-Tail Soundness -/

lemma mergeAux_perm {α : Type} (le : α → α → Bool) (x : α) (xs : List α)
    (ms : List α → List α) (hms : ∀ ys, (ms ys).Perm (xs ++ ys)) :
    ∀ ys, (mergeAux le x xs ms ys).Perm (x :: xs ++ ys)
  | [] => by simp [mergeAux]
  | y :: ys => by
    unfold mergeAux
    cases h : le x y
    · exact ((mergeAux_perm le x xs ms hms ys).cons y).trans List.perm_middle.symm
    · exact (hms (y :: ys)).cons x

lemma mergeSorted_perm {α : Type} (le : α → α → Bool) :
    ∀ xs ys, (mergeSorted le xs ys).Perm (xs ++ ys)
  | [], ys => by simp [mergeSorted]
  | x :: xs, ys => mergeAux_perm le x xs (mergeSorted le xs) (mergeSorted_perm le xs) ys

lemma mergePairs_perm {α : Type} (le : α → α → Bool) :
    ∀ ls : List (List α), (mergePairs le ls).flatten.Perm ls.flatten
  | [] => by simp [mergePairs]
  | [a] => by simp [mergePairs]
  | a :: b :: rest => by
    simp only [mergePairs, List.flatten_cons]
    rw [← List.append_assoc]
    exact (mergeSorted_perm le a b).append (mergePairs_perm le rest)

lemma mergeAll_perm {α : Type} (le : α → α → Bool) :
    ∀ fuel (ls : List (List α)), (mergeAll le fuel ls).Perm ls.flatten
  | _, [] => by simp [mergeAll]
  | _, [a] => by simp [mergeAll]
  | 0, a :: b :: rest => by simp [mergeAll]
  | fuel + 1, a :: b :: rest =>
    (mergeAll_perm le fuel _).trans (mergePairs_perm le (a :: b :: rest))

lemma flatten_map_singleton {α : Type} : ∀ xs : List α, (xs.map (fun x => [x])).flatten = xs
  | [] => rfl
  | x :: xs => by simp [flatten_map_singleton xs]

theorem fastSort_perm {α : Type} (le : α → α → Bool) (fuel : Nat) (xs : List α) :
    (fastSort le fuel xs).Perm xs := by
  unfold fastSort
  simpa [flatten_map_singleton] using mergeAll_perm le fuel (xs.map (fun x => [x]))

theorem bnbLoop_spec (step : Nat → Bool) :
    ∀ n, bnbLoop step n = true → ∀ c, 1 ≤ c → c ≤ n → step c = true
  | 0, _, _, _, hc0 => by omega
  | n + 1, h, c, hc1, hcn => by
    simp only [bnbLoop, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le hcn with hlt | rfl
    · exact bnbLoop_spec step n h.2 c hc1 (by omega)
    · exact h.1

noncomputable def listCapInt (entries : List (Nat × Nat × Nat)) (ms : List Nat) : ℝ :=
  match entries, ms with
  | (sn, sd, _) :: es, m :: ms' => (m : ℝ) * ((sn : ℝ) / sd) + listCapInt es ms'
  | _, _ => 0

def listValNat (entries : List (Nat × Nat × Nat)) (ms : List Nat) : Nat :=
  match entries, ms with
  | (_, _, v) :: es, m :: ms' => m * v + listValNat es ms'
  | _, _ => 0

lemma listCapInt_nonneg : ∀ es ms, 0 ≤ listCapInt es ms
  | [], _ => by simp [listCapInt]
  | _ :: _, [] => by simp [listCapInt]
  | (_, _, _) :: es, _ :: ms' => by
    unfold listCapInt; have := listCapInt_nonneg es ms'; positivity

lemma listValNat_zero_of_all_zero : ∀ es ms, (∀ m ∈ ms, m = 0) → listValNat es ms = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | (_, _, _) :: es, m :: ms', hm => by
    have hm0 := hm m (by simp)
    subst hm0
    simp [listValNat, listValNat_zero_of_all_zero es ms' (fun m' hm' => hm m' (by simp [hm']))]

lemma listVal_lp_le (sn sd v : Nat) (hsn : 0 < sn) (hsd : 0 < sd) :
    ∀ es ms, (∀ e ∈ es, 0 < e.1 ∧ 0 < e.2.1 ∧ rateIntLe (sn, sd, v) e = true) →
    (listValNat es ms : ℝ) ≤ listCapInt es ms * ((v : ℝ) * sd / sn)
  | [], _ => by simp [listValNat, listCapInt]
  | _ :: _, [] => by simp [listValNat, listCapInt]
  | (s', d', v') :: es, m :: ms' => by
    intro h
    have he := h (s', d', v') (by simp)
    have ih := listVal_lp_le sn sd v hsn hsd es ms' (fun e he' => h e (by simp [he']))
    simp only [listValNat, listCapInt, Nat.cast_add, Nat.cast_mul, add_mul]
    have hr : rateIntLe (sn, sd, v) (s', d', v') = true := he.2.2
    unfold rateIntLe at hr
    simp only [Nat.ble_eq] at hr
    have h1 : (v' : ℝ) ≤ ((s' : ℝ) / d') * ((v : ℝ) * sd / sn) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast he.2.1)]
      have hcast : (v' : ℝ) * (d' : ℝ) * (sn : ℝ) ≤ (v : ℝ) * (sd : ℝ) * (s' : ℝ) := by exact_mod_cast hr
      nlinarith
    have h2 : (m : ℝ) * (v' : ℝ) ≤ (m : ℝ) * ((s' : ℝ) / d') * ((v : ℝ) * sd / sn) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
    linarith

lemma checkDescInt_pairwise : ∀ l : List (Nat × Nat × Nat),
    checkDescInt l = true →
    (∀ x y z, rateIntLe x y = true → rateIntLe y z = true → 0 < y.1 → 0 < y.2.1 →
      0 < x.1 → 0 < z.1 → rateIntLe x z = true) →
    (∀ e ∈ l, 0 < e.1 ∧ 0 < e.2.1) →
    l.Pairwise (fun a b => rateIntLe a b = true)
  | [], _, _, _ => List.Pairwise.nil
  | [x], _, _, _ => List.pairwise_singleton _ x
  | a :: b :: rest, h, htrans, hpos => by
    simp only [checkDescInt, Bool.and_eq_true] at h
    have ih := checkDescInt_pairwise (b :: rest) h.2 htrans (fun e he => hpos e (by simp [he]))
    refine List.pairwise_cons.2 ⟨?_, ih⟩
    have ih' := List.pairwise_cons.1 ih
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact h.1
    · have ha := hpos a (by simp)
      have hb := hpos b (by simp)
      have hcr := hpos c (by simp [hc'])
      exact htrans a b c h.1 (ih'.1 c hc') hb.1 hb.2 ha.1 hcr.1

lemma rateIntLe_trans (x y z : Nat × Nat × Nat)
    (hxy : rateIntLe x y = true) (hyz : rateIntLe y z = true)
    (hy1 : 0 < y.1) (hy2 : 0 < y.2.1) (_hx1 : 0 < x.1) (_hz1 : 0 < z.1) :
    rateIntLe x z = true := by
  unfold rateIntLe at hxy hyz ⊢
  simp only [Nat.ble_eq] at hxy hyz ⊢
  by_cases hy3 : y.2.2 = 0
  · simp only [hy3, Nat.zero_mul, Nat.le_zero, Nat.mul_eq_zero] at hyz
    rcases hyz with (h | h) | h
    · simp [h]
    · simp [h]
    · omega
  · have hy3p : 0 < y.2.2 := Nat.pos_of_ne_zero hy3
    have h1 : z.2.2 * z.2.1 * y.1 * (y.2.2 * y.2.1 * x.1) ≤
        y.2.2 * y.2.1 * z.1 * (y.2.2 * y.2.1 * x.1) := Nat.mul_le_mul_right _ hyz
    have h2 : y.2.2 * y.2.1 * z.1 * (y.2.2 * y.2.1 * x.1) ≤
        y.2.2 * y.2.1 * z.1 * (x.2.2 * x.2.1 * y.1) := Nat.mul_le_mul_left _ hxy
    have h3 : z.2.2 * z.2.1 * x.1 * (y.2.2 * y.2.1 * y.1) ≤
        x.2.2 * x.2.1 * z.1 * (y.2.2 * y.2.1 * y.1) := by
      calc
        z.2.2 * z.2.1 * x.1 * (y.2.2 * y.2.1 * y.1)
          = z.2.2 * z.2.1 * y.1 * (y.2.2 * y.2.1 * x.1) := by ring
        _ ≤ y.2.2 * y.2.1 * z.1 * (x.2.2 * x.2.1 * y.1) := le_trans h1 h2
        _ = x.2.2 * x.2.1 * z.1 * (y.2.2 * y.2.1 * y.1) := by ring
    exact Nat.le_of_mul_le_mul_right h3 (Nat.mul_pos (Nat.mul_pos hy3p hy2) hy1)

lemma allLpOK_mem (capN capD budInt : Nat) :
    ∀ es, allLpOK capN capD budInt es = true →
      ∀ e ∈ es, capN * e.2.2 * e.2.1 ≤ budInt * e.1 * capD
  | [], _, _, he => by simp at he
  | (sn, sd, v) :: es, hok, e, he => by
    simp only [allLpOK, Bool.and_eq_true, Nat.ble_eq] at hok
    rcases List.mem_cons.1 he with rfl | he'
    · exact hok.1
    · exact allLpOK_mem capN capD budInt es hok.2 e he'

lemma listValNat_allLp_le (capN capD budInt : Nat) (hcapN : 0 < capN) :
    ∀ es ms, (∀ e ∈ es, 0 < e.1 ∧ 0 < e.2.1 ∧ capN * e.2.2 * e.2.1 ≤ budInt * e.1 * capD) →
    (listValNat es ms : ℝ) ≤ listCapInt es ms * ((budInt : ℝ) * capD / capN)
  | [], _, _ => by simp [listValNat, listCapInt]
  | _ :: _, [], _ => by simp [listValNat, listCapInt]
  | (sn', sd', v') :: es', m' :: ms'', hrest => by
    have h1 := hrest (sn', sd', v') (by simp)
    have hih := listValNat_allLp_le capN capD budInt hcapN es' ms'' (fun e he' => hrest e (by simp [he']))
    simp only [listValNat, listCapInt, Nat.cast_add, Nat.cast_mul, add_mul]
    have hsd' : 0 < (sd' : ℝ) := by exact_mod_cast h1.2.1
    have hcN : 0 < (capN : ℝ) := by exact_mod_cast hcapN
    have hle : (v' : ℝ) ≤ ((sn' : ℝ) / sd') * ((budInt : ℝ) * capD / capN) := by
      field_simp
      have hcast : (capN : ℝ) * v' * sd' ≤ (budInt : ℝ) * sn' * capD := by exact_mod_cast h1.2.2
      linarith
    have hle2 : (m' : ℝ) * v' ≤ (m' : ℝ) * ((sn' : ℝ) / sd') * ((budInt : ℝ) * capD / capN) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg m')
    linarith

theorem allLpOK_sound (capN capD budInt : Nat) (hcapD : 0 < capD) :
    ∀ es ms, (∀ e ∈ es, 0 < e.1 ∧ 0 < e.2.1) →
    allLpOK capN capD budInt es = true →
    listCapInt es ms < (capN : ℝ) / capD →
    listValNat es ms ≤ budInt
  | [], _, _, _, _ => by simp [listValNat]
  | _ :: _, [], _, _, _ => by simp [listValNat]
  | (sn, sd, v) :: es, m :: ms', hpos, hok, hcap => by
    have hcapN : 0 < capN := by
      by_contra h0
      have hcz : capN = 0 := by omega
      subst hcz
      have := listCapInt_nonneg ((sn, sd, v) :: es) (m :: ms')
      simp at hcap; linarith
    have hmem := allLpOK_mem capN capD budInt ((sn, sd, v) :: es) hok
    have hsum := listValNat_allLp_le capN capD budInt hcapN ((sn, sd, v) :: es) (m :: ms')
      (fun e he => ⟨(hpos e he).1, (hpos e he).2, hmem e he⟩)
    have hrhs : listCapInt ((sn, sd, v) :: es) (m :: ms') * ((budInt : ℝ) * capD / capN) ≤ budInt := by
      have hm := mul_le_mul_of_nonneg_right hcap.le (by positivity : 0 ≤ (budInt : ℝ) * capD / capN)
      have heq : ((capN : ℝ) / capD) * ((budInt : ℝ) * capD / capN) = budInt := by
        have hcN : (capN : ℝ) ≠ 0 := by exact_mod_cast hcapN.ne'
        have hcD : (capD : ℝ) ≠ 0 := by exact_mod_cast hcapD.ne'
        field_simp
      linarith
    have hfin : (listValNat ((sn, sd, v) :: es) (m :: ms') : ℝ) ≤ budInt := le_trans hsum hrhs
    exact_mod_cast hfin

theorem bnbGoInt_sound : ∀ entries rn rd bRem,
    0 < rd →
    entries.Pairwise (fun a b => rateIntLe a b = true) →
    (∀ e ∈ entries, 0 < e.1 ∧ 0 < e.2.1) →
    bnbGoInt entries rn rd bRem = true →
    ∀ ms, listCapInt entries ms < (rn : ℝ) / rd →
    listValNat entries ms ≤ bRem
  | [], _, _, _, _, _, _, _, _ => by simp [listValNat]
  | (sn, sd, v) :: rest, rn, rd, bRem, hrd, hpair, hpos, hok, ms => by
    intro hcap
    cases ms with
    | nil => simp [listValNat]
    | cons m ms' =>
      have he := hpos (sn, sd, v) (by simp)
      have hpr := (List.pairwise_cons.1 hpair)
      have hrest_pos : ∀ e ∈ rest, 0 < e.1 ∧ 0 < e.2.1 := fun e he' => hpos e (by simp [he'])
      unfold bnbGoInt at hok
      dsimp only at hok
      have hm_lt_of : (m : ℝ) * ((sn : ℝ) / sd) < (rn : ℝ) / rd → m * (sn * rd) < rn * sd := by
        intro hlt
        have h' : (m : ℝ) * (sn : ℝ) * (rd : ℝ) < (rn : ℝ) * (sd : ℝ) := by
          rw [lt_div_iff₀ (by exact_mod_cast hrd)] at hlt
          rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ (by exact_mod_cast he.2)] at hlt
          exact hlt
        have h'' : ((m * (sn * rd) : ℕ) : ℝ) < ((rn * sd : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h''
      cases hlp : Nat.ble (rn * sd * v) (bRem * (sn * rd))
      · rw [hlp] at hok; dsimp only at hok
        cases hle : Nat.ble (rn * sd) (sn * rd)
        · rw [hle] at hok; dsimp only at hok
          have hm_lt : m * (sn * rd) < rn * sd := hm_lt_of (by
            unfold listCapInt at hcap; have := listCapInt_nonneg rest ms'; linarith)
          have hm_le : m ≤ (rn * sd - 1) / (sn * rd) := by
            rw [Nat.le_div_iff_mul_le (Nat.mul_pos he.1 hrd)]
            exact Nat.le_sub_one_of_lt hm_lt
          have hsub_cap : listCapInt rest ms' < ((rn * sd - m * (sn * rd) : ℕ) : ℝ) / ((rd * sd : ℕ) : ℝ) := by
            unfold listCapInt at hcap
            rw [Nat.cast_sub (by omega), lt_div_iff₀ (by exact_mod_cast Nat.mul_pos hrd he.2)]
            have hdiv : ((m : ℝ) * ((sn : ℝ) / sd) + listCapInt rest ms') * ((rd * sd : ℕ) : ℝ) <
                ((rn : ℝ) / rd) * ((rd * sd : ℕ) : ℝ) :=
              mul_lt_mul_of_pos_right hcap (by exact_mod_cast Nat.mul_pos hrd he.2)
            have hL : ((m : ℝ) * ((sn : ℝ) / sd) + listCapInt rest ms') * ((rd * sd : ℕ) : ℝ) =
                (m : ℝ) * (sn : ℝ) * (rd : ℝ) + listCapInt rest ms' * ((rd * sd : ℕ) : ℝ) := by
              have hsd0 : (sd : ℝ) ≠ 0 := by exact_mod_cast he.2.ne'
              push_cast; field_simp
            have hR : ((rn : ℝ) / rd) * ((rd * sd : ℕ) : ℝ) = (rn : ℝ) * (sd : ℝ) := by
              have hrd0 : (rd : ℝ) ≠ 0 := by exact_mod_cast hrd.ne'
              push_cast; field_simp
            rw [hL, hR] at hdiv
            push_cast at hdiv ⊢; linarith
          cases hc1 : Nat.beq ((rn * sd - 1) / (sn * rd)) 1
          · simp only [hc1, Bool.and_eq_true] at hok
            rcases Nat.eq_zero_or_pos m with rfl | hmpos
            · simp only [listValNat, Nat.zero_mul, Nat.zero_add]
              apply bnbGoInt_sound rest rn rd bRem hrd hpr.2 hrest_pos hok.2 ms'
              simpa [listCapInt] using hcap
            · have hstep := bnbLoop_spec _ _ hok.1 m hmpos hm_le
              simp only [Bool.and_eq_true, Nat.ble_eq] at hstep
              have ih := bnbGoInt_sound rest (rn * sd - m * (sn * rd)) (rd * sd) (bRem - m * v)
                (Nat.mul_pos hrd he.2) hpr.2 hrest_pos hstep.2 ms' hsub_cap
              simp only [listValNat]; omega
          · simp only [hc1, Bool.and_eq_true, Nat.ble_eq] at hok
            have hcm1 : (rn * sd - 1) / (sn * rd) = 1 := Nat.eq_of_beq_eq_true hc1
            rw [hcm1] at hm_le
            rcases Nat.eq_zero_or_pos m with rfl | hmpos
            · simp only [listValNat, Nat.zero_mul, Nat.zero_add]
              apply bnbGoInt_sound rest rn rd bRem hrd hpr.2 hrest_pos hok.2 ms'
              simpa [listCapInt] using hcap
            · have hm1 : m = 1 := by omega
              subst hm1
              have ih := bnbGoInt_sound rest (rn * sd - sn * rd) (rd * sd) (bRem - v)
                (Nat.mul_pos hrd he.2) hpr.2 hrest_pos hok.1.2 ms' (by simpa using hsub_cap)
              simp only [listValNat, Nat.one_mul]; omega
        · have hle' : rn * sd ≤ sn * rd := by simpa [Nat.ble_eq] using hle
          have hm0 : m = 0 := by
            by_contra hm
            have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
            have hnat := hm_lt_of (by unfold listCapInt at hcap; have := listCapInt_nonneg rest ms'; linarith)
            have hmul_le : 1 * (sn * rd) ≤ m * (sn * rd) := Nat.mul_le_mul_right _ hm1
            omega
          subst hm0
          rw [hle] at hok; dsimp only at hok
          simp only [listValNat, Nat.zero_mul, Nat.zero_add]
          apply bnbGoInt_sound rest rn rd bRem hrd hpr.2 hrest_pos hok ms'
          simpa [listCapInt] using hcap
      · have hlp' : rn * sd * v ≤ bRem * (sn * rd) := by simpa [Nat.ble_eq] using hlp
        have hle_lp := listVal_lp_le sn sd v he.1 he.2 ((sn, sd, v) :: rest) (m :: ms') (by
          intro e he'
          rcases List.mem_cons.1 he' with rfl | he''
          · refine ⟨he.1, he.2, ?_⟩; unfold rateIntLe; simp
          · exact ⟨(hrest_pos e he'').1, (hrest_pos e he'').2, hpr.1 e he''⟩)
        have hreal : (listValNat ((sn, sd, v) :: rest) (m :: ms') : ℝ) ≤ bRem := by
          have hv : 0 ≤ (v : ℝ) * sd / sn := by positivity
          have hmul : listCapInt ((sn, sd, v) :: rest) (m :: ms') * ((v : ℝ) * sd / sn) ≤
              ((rn : ℝ) / rd) * ((v : ℝ) * sd / sn) := mul_le_mul_of_nonneg_right hcap.le hv
          have hrhs : ((rn : ℝ) / rd) * ((v : ℝ) * sd / sn) ≤ bRem := by
            rw [div_mul_div_comm, div_le_iff₀ (by exact_mod_cast Nat.mul_pos hrd he.1)]
            have hcast : (rn : ℝ) * sd * v ≤ (bRem : ℝ) * (sn * rd) := by exact_mod_cast hlp'
            linarith
          linarith
        exact_mod_cast hreal

noncomputable def listCapEx (entries : List (Nat × Nat × Nat × Nat)) (ms : List Nat) : ℝ :=
  match entries, ms with
  | (sn, sd, _, _) :: es, m :: ms' => (m : ℝ) * ((sn : ℝ) / sd) + listCapEx es ms'
  | _, _ => 0

noncomputable def listValEx (entries : List (Nat × Nat × Nat × Nat)) (ms : List Nat) : ℝ :=
  match entries, ms with
  | (_, _, hn, hd) :: es, m :: ms' => (m : ℝ) * ((hn : ℝ) / hd) + listValEx es ms'
  | _, _ => 0

lemma listCapEx_nonneg : ∀ es ms, 0 ≤ listCapEx es ms
  | [], _ => by simp [listCapEx]
  | _ :: _, [] => by simp [listCapEx]
  | _ :: es, _ :: ms' => by unfold listCapEx; have := listCapEx_nonneg es ms'; positivity

lemma listValEx_lp_le (sn sd hn hd : Nat) (hsn : 0 < sn) (hsd : 0 < sd) (hhd : 0 < hd) :
    ∀ es ms, (∀ e ∈ es, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ rateExLe (sn, sd, hn, hd) e = true) →
    listValEx es ms ≤ listCapEx es ms * (((hn : ℝ) / hd) * sd / sn)
  | [], _ => by simp [listValEx, listCapEx]
  | _ :: _, [] => by simp [listValEx, listCapEx]
  | (s', d', hn', hd') :: es, m :: ms' => by
    intro h
    have he := h (s', d', hn', hd') (by simp)
    have ih := listValEx_lp_le sn sd hn hd hsn hsd hhd es ms' (fun e he' => h e (by simp [he']))
    simp only [listValEx, listCapEx, add_mul]
    have hr : rateExLe (sn, sd, hn, hd) (s', d', hn', hd') = true := he.2.2.2
    unfold rateExLe at hr
    simp only [Nat.ble_eq] at hr
    have h1 : (hn' : ℝ) / hd' ≤ ((s' : ℝ) / d') * (((hn : ℝ) / hd) * sd / sn) := by
      have hd'p : 0 < (d' : ℝ) := by exact_mod_cast he.2.1
      have hhd'p : 0 < (hd' : ℝ) := by exact_mod_cast he.2.2.1
      have hhd0 : 0 < (hd : ℝ) := by exact_mod_cast hhd
      have hsn0 : 0 < (sn : ℝ) := by exact_mod_cast hsn
      field_simp
      have hcast : (hn' : ℝ) * d' * hd * sn ≤ (hn : ℝ) * sd * hd' * s' := by exact_mod_cast hr
      nlinarith
    have h2 : (m : ℝ) * ((hn' : ℝ) / hd') ≤ (m : ℝ) * ((s' : ℝ) / d') * (((hn : ℝ) / hd) * sd / sn) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
    linarith

lemma rateExLe_trans (x y z : Nat × Nat × Nat × Nat)
    (hxy : rateExLe x y = true) (hyz : rateExLe y z = true)
    (hy1 : 0 < y.1) (_hy2 : 0 < y.2.1) (hy4 : 0 < y.2.2.2) :
    rateExLe x z = true := by
  unfold rateExLe at hxy hyz ⊢
  simp only [Nat.ble_eq] at hxy hyz ⊢
  have h1 : z.2.2.1 * z.2.1 * y.2.2.2 * y.1 * (y.2.2.1 * y.2.1 * x.2.2.2 * x.1) ≤
      y.2.2.1 * y.2.1 * z.2.2.2 * z.1 * (y.2.2.1 * y.2.1 * x.2.2.2 * x.1) :=
    Nat.mul_le_mul_right _ hyz
  have h2 : y.2.2.1 * y.2.1 * z.2.2.2 * z.1 * (y.2.2.1 * y.2.1 * x.2.2.2 * x.1) ≤
      y.2.2.1 * y.2.1 * z.2.2.2 * z.1 * (x.2.2.1 * x.2.1 * y.2.2.2 * y.1) :=
    Nat.mul_le_mul_left _ hxy
  have h3 : z.2.2.1 * z.2.1 * x.2.2.2 * x.1 * (y.2.2.1 * y.2.1 * y.2.2.2 * y.1) ≤
      x.2.2.1 * x.2.1 * z.2.2.2 * z.1 * (y.2.2.1 * y.2.1 * y.2.2.2 * y.1) := by
    calc
      z.2.2.1 * z.2.1 * x.2.2.2 * x.1 * (y.2.2.1 * y.2.1 * y.2.2.2 * y.1)
        = z.2.2.1 * z.2.1 * y.2.2.2 * y.1 * (y.2.2.1 * y.2.1 * x.2.2.2 * x.1) := by ring
      _ ≤ y.2.2.1 * y.2.1 * z.2.2.2 * z.1 * (x.2.2.1 * x.2.1 * y.2.2.2 * y.1) := le_trans h1 h2
      _ = x.2.2.1 * x.2.1 * z.2.2.2 * z.1 * (y.2.2.1 * y.2.1 * y.2.2.2 * y.1) := by ring
  by_cases hy3 : y.2.2.1 * y.2.1 = 0
  · rcases Nat.mul_eq_zero.1 hy3 with h0 | h0
    · simp only [h0, Nat.zero_mul, Nat.le_zero, Nat.mul_eq_zero] at hyz
      rcases hyz with ((h | h) | h) | h
      · simp [h]
      · simp [h]
      · omega
      · omega
    · omega
  · have hpos : 0 < y.2.2.1 * y.2.1 * y.2.2.2 * y.1 :=
      Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hy3) hy4) hy1
    exact Nat.le_of_mul_le_mul_right h3 hpos

lemma checkDescEx_pairwise : ∀ l : List (Nat × Nat × Nat × Nat),
    checkDescEx l = true →
    (∀ e ∈ l, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2) →
    l.Pairwise (fun a b => rateExLe a b = true)
  | [], _, _ => List.Pairwise.nil
  | [x], _, _ => List.pairwise_singleton _ x
  | a :: b :: rest, h, hpos => by
    simp only [checkDescEx, Bool.and_eq_true] at h
    have ih := checkDescEx_pairwise (b :: rest) h.2 (fun e he => hpos e (by simp [he]))
    refine List.pairwise_cons.2 ⟨?_, ih⟩
    have ih' := List.pairwise_cons.1 ih
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact h.1
    · have hb := hpos b (by simp)
      exact rateExLe_trans a b c h.1 (ih'.1 c hc') hb.1 hb.2.1 hb.2.2

theorem bnbGoExact_sound : ∀ entries rn rd bn bd,
    0 < rd → 0 < bd →
    entries.Pairwise (fun a b => rateExLe a b = true) →
    (∀ e ∈ entries, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2) →
    bnbGoExact entries rn rd bn bd = true →
    ∀ ms, listCapEx entries ms < (rn : ℝ) / rd →
    listValEx entries ms ≤ (bn : ℝ) / bd
  | [], _, _, bn, bd, _, _hbd, _, _, _, _ => by
    intro _; simp only [listValEx]; exact div_nonneg (Nat.cast_nonneg (α := ℝ) bn) (Nat.cast_nonneg (α := ℝ) bd)
  | (sn, sd, hn, hd) :: rest, rn, rd, bn, bd, hrd, hbd, hpair, hpos, hok, ms => by
    intro hcap
    cases ms with
    | nil => simp only [listValEx]; exact div_nonneg (Nat.cast_nonneg (α := ℝ) bn) (Nat.cast_nonneg (α := ℝ) bd)
    | cons m ms' =>
      have he := hpos (sn, sd, hn, hd) (by simp)
      have hpr := (List.pairwise_cons.1 hpair)
      have hrest_pos : ∀ e ∈ rest, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 := fun e he' => hpos e (by simp [he'])
      unfold bnbGoExact at hok; dsimp only at hok
      have hm_lt_of : (m : ℝ) * ((sn : ℝ) / sd) < (rn : ℝ) / rd → m * (sn * rd) < rn * sd := by
        intro hlt
        have h' : (m : ℝ) * (sn : ℝ) * (rd : ℝ) < (rn : ℝ) * (sd : ℝ) := by
          rw [lt_div_iff₀ (by exact_mod_cast hrd), mul_div_assoc', div_mul_eq_mul_div,
              div_lt_iff₀ (by exact_mod_cast he.2.1)] at hlt
          exact hlt
        have h'' : ((m * (sn * rd) : ℕ) : ℝ) < ((rn * sd : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h''
      cases hlp : Nat.ble (rn * hn * bd * sd) (bn * hd * sn * rd)
      · rw [hlp] at hok; dsimp only at hok
        cases hle : Nat.ble (rn * sd) (sn * rd)
        · rw [hle] at hok; dsimp only at hok
          have hm_lt : m * (sn * rd) < rn * sd := hm_lt_of (by
            unfold listCapEx at hcap; have := listCapEx_nonneg rest ms'; linarith)
          have hm_le : m ≤ (rn * sd - 1) / (rd * sn) := by
            rw [Nat.le_div_iff_mul_le (Nat.mul_pos hrd he.1)]
            nlinarith [Nat.le_sub_one_of_lt hm_lt]
          simp only [Bool.and_eq_true] at hok
          rcases Nat.eq_zero_or_pos m with rfl | hmpos
          · simp only [listValEx, Nat.cast_zero, zero_mul, zero_add]
            apply bnbGoExact_sound rest rn rd bn bd hrd hbd hpr.2 hrest_pos hok.2 ms'
            simpa [listCapEx] using hcap
          · have hstep := bnbLoop_spec _ _ hok.1 m hmpos hm_le
            simp only [Bool.and_eq_true, Nat.ble_eq] at hstep
            have hsub_cap : listCapEx rest ms' < ((rn * sd - m * sn * rd : ℕ) : ℝ) / ((rd * sd : ℕ) : ℝ) := by
              unfold listCapEx at hcap
              have hsub_nat : m * sn * rd ≤ rn * sd := by nlinarith
              rw [Nat.cast_sub hsub_nat, lt_div_iff₀ (by exact_mod_cast Nat.mul_pos hrd he.2.1)]
              have hdiv : ((m : ℝ) * ((sn : ℝ) / sd) + listCapEx rest ms') * ((rd * sd : ℕ) : ℝ) <
                  ((rn : ℝ) / rd) * ((rd * sd : ℕ) : ℝ) :=
                mul_lt_mul_of_pos_right hcap (by exact_mod_cast Nat.mul_pos hrd he.2.1)
              have hsd0 : (sd : ℝ) ≠ 0 := by exact_mod_cast he.2.1.ne'
              have hrd0 : (rd : ℝ) ≠ 0 := by exact_mod_cast hrd.ne'
              have hL : ((m : ℝ) * ((sn : ℝ) / sd) + listCapEx rest ms') * ((rd * sd : ℕ) : ℝ) =
                  (m : ℝ) * (sn : ℝ) * (rd : ℝ) + listCapEx rest ms' * ((rd * sd : ℕ) : ℝ) := by
                push_cast; field_simp
              have hR : ((rn : ℝ) / rd) * ((rd * sd : ℕ) : ℝ) = (rn : ℝ) * (sd : ℝ) := by
                push_cast; field_simp
              rw [hL, hR] at hdiv; push_cast at hdiv ⊢; linarith
            have ih := bnbGoExact_sound rest (rn * sd - m * sn * rd) (rd * sd) (bn * hd - m * hn * bd) (bd * hd)
              (Nat.mul_pos hrd he.2.1) (Nat.mul_pos hbd he.2.2) hpr.2 hrest_pos hstep.2 ms' hsub_cap
            simp only [listValEx]
            have hsub_val : m * hn * bd ≤ bn * hd := hstep.1
            have hbd0 : (bd : ℝ) ≠ 0 := by exact_mod_cast hbd.ne'
            have hhd0 : (hd : ℝ) ≠ 0 := by exact_mod_cast he.2.2.ne'
            rw [Nat.cast_sub hsub_val] at ih
            push_cast at ih ⊢
            have hsum_eq : (m : ℝ) * ((hn : ℝ) / hd) + ((bn : ℝ) * hd - m * hn * bd) / ((bd : ℝ) * hd) = bn / bd := by
              field_simp; ring
            linarith
        · have hle' : rn * sd ≤ sn * rd := by simpa [Nat.ble_eq] using hle
          have hm0 : m = 0 := by
            by_contra hm
            have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
            have hnat := hm_lt_of (by unfold listCapEx at hcap; have := listCapEx_nonneg rest ms'; linarith)
            have hmul_le : 1 * (sn * rd) ≤ m * (sn * rd) := Nat.mul_le_mul_right _ hm1
            omega
          subst hm0
          rw [hle] at hok; dsimp only at hok
          simp only [listValEx, Nat.cast_zero, zero_mul, zero_add]
          apply bnbGoExact_sound rest rn rd bn bd hrd hbd hpr.2 hrest_pos hok ms'
          simpa [listCapEx] using hcap
      · have hlp' : rn * hn * bd * sd ≤ bn * hd * sn * rd := by simpa [Nat.ble_eq] using hlp
        have hle_lp := listValEx_lp_le sn sd hn hd he.1 he.2.1 he.2.2 ((sn, sd, hn, hd) :: rest) (m :: ms') (by
          intro e he'
          rcases List.mem_cons.1 he' with rfl | he''
          · refine ⟨he.1, he.2.1, he.2.2, ?_⟩; unfold rateExLe; simp
          · exact ⟨(hrest_pos e he'').1, (hrest_pos e he'').2.1, (hrest_pos e he'').2.2, hpr.1 e he''⟩)
        have hv : 0 ≤ ((hn : ℝ) / hd) * sd / sn := by positivity
        have hmul : listCapEx ((sn, sd, hn, hd) :: rest) (m :: ms') * (((hn : ℝ) / hd) * sd / sn) ≤
            ((rn : ℝ) / rd) * (((hn : ℝ) / hd) * sd / sn) := mul_le_mul_of_nonneg_right hcap.le hv
        have hrhs : ((rn : ℝ) / rd) * (((hn : ℝ) / hd) * sd / sn) ≤ (bn : ℝ) / bd := by
          have hrd0 : 0 < (rd : ℝ) := by exact_mod_cast hrd
          have hhd0 : 0 < (hd : ℝ) := by exact_mod_cast he.2.2
          have hsn0 : 0 < (sn : ℝ) := by exact_mod_cast he.1
          have hbd0 : 0 < (bd : ℝ) := by exact_mod_cast hbd
          field_simp
          have hcast : (rn : ℝ) * hn * bd * sd ≤ (bn : ℝ) * hd * sn * rd := by exact_mod_cast hlp'
          nlinarith
        linarith

lemma listCapInt_nil_ms : ∀ es, listCapInt es [] = 0
  | [] => rfl
  | _ :: _ => rfl

lemma listValNat_nil_ms : ∀ es, listValNat es [] = 0
  | [] => rfl
  | _ :: _ => rfl

lemma listCapEx_nil_ms : ∀ es, listCapEx es [] = 0
  | [] => rfl
  | _ :: _ => rfl

lemma listValEx_nil_ms : ∀ es, listValEx es [] = 0
  | [] => rfl
  | _ :: _ => rfl

lemma perm_capValInt {es₁ es₂ : List (Nat × Nat × Nat)} (h : es₁.Perm es₂) :
    ∀ ms₂, ∃ ms₁, listCapInt es₁ ms₁ = listCapInt es₂ ms₂ ∧ listValNat es₁ ms₁ = listValNat es₂ ms₂ := by
  induction h with
  | nil => intro _; exact ⟨[], rfl, rfl⟩
  | cons x _ ih =>
    intro ms₂
    cases ms₂ with
    | nil => exact ⟨[], listCapInt_nil_ms _, listValNat_nil_ms _⟩
    | cons m ms' =>
      obtain ⟨ms₁, h1, h2⟩ := ih ms'
      exact ⟨m :: ms₁, by simp only [listCapInt, h1], by simp only [listValNat, h2]⟩
  | swap x y l =>
    intro ms₂
    cases ms₂ with
    | nil => exact ⟨[], listCapInt_nil_ms _, listValNat_nil_ms _⟩
    | cons m1 ms' =>
      cases ms' with
      | nil => exact ⟨[0, m1], by simp [listCapInt, listCapInt_nil_ms], by simp [listValNat, listValNat_nil_ms]⟩
      | cons m2 ms'' =>
        exact ⟨m2 :: m1 :: ms'', by simp only [listCapInt]; ring, by simp only [listValNat]; ring⟩
  | trans _ _ ih1 ih2 =>
    intro ms₃
    obtain ⟨ms₂, h2a, h2b⟩ := ih2 ms₃
    obtain ⟨ms₁, h1a, h1b⟩ := ih1 ms₂
    exact ⟨ms₁, h1a.trans h2a, h1b.trans h2b⟩

lemma perm_capValEx {es₁ es₂ : List (Nat × Nat × Nat × Nat)} (h : es₁.Perm es₂) :
    ∀ ms₂, ∃ ms₁, listCapEx es₁ ms₁ = listCapEx es₂ ms₂ ∧ listValEx es₁ ms₁ = listValEx es₂ ms₂ := by
  induction h with
  | nil => intro _; exact ⟨[], rfl, rfl⟩
  | cons x _ ih =>
    intro ms₂
    cases ms₂ with
    | nil => exact ⟨[], listCapEx_nil_ms _, listValEx_nil_ms _⟩
    | cons m ms' =>
      obtain ⟨ms₁, h1, h2⟩ := ih ms'
      exact ⟨m :: ms₁, by simp only [listCapEx, h1], by simp only [listValEx, h2]⟩
  | swap x y l =>
    intro ms₂
    cases ms₂ with
    | nil => exact ⟨[], listCapEx_nil_ms _, listValEx_nil_ms _⟩
    | cons m1 ms' =>
      cases ms' with
      | nil => exact ⟨[0, m1], by simp [listCapEx, listCapEx_nil_ms], by simp [listValEx, listValEx_nil_ms]⟩
      | cons m2 ms'' =>
        exact ⟨m2 :: m1 :: ms'', by simp only [listCapEx]; ring, by simp only [listValEx]; ring⟩
  | trans _ _ ih1 ih2 =>
    intro ms₃
    obtain ⟨ms₂, h2a, h2b⟩ := ih2 ms₃
    obtain ⟨ms₁, h1a, h1b⟩ := ih1 ms₂
    exact ⟨ms₁, h1a.trans h2a, h1b.trans h2b⟩

lemma splitFilter_capVal (p : Nat × Nat × Nat → Bool) : ∀ es ms,
    ∃ msH msT,
      listCapInt (es.filter p) msH + listCapInt (es.filter (fun e => !p e)) msT = listCapInt es ms ∧
      listValNat (es.filter p) msH + listValNat (es.filter (fun e => !p e)) msT = listValNat es ms
  | [], _ => ⟨[], [], by simp [listCapInt], by simp [listValNat]⟩
  | e :: es, [] =>
    ⟨[], [], by simp [listCapInt, listCapInt_nil_ms], by simp [listValNat, listValNat_nil_ms]⟩
  | e :: es, m :: ms => by
    obtain ⟨msH, msT, hc, hv⟩ := splitFilter_capVal p es ms
    cases hp : p e
    · refine ⟨msH, m :: msT, ?_, ?_⟩
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false, listCapInt]
        linarith
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false, listValNat]
        omega
    · refine ⟨m :: msH, msT, ?_, ?_⟩
      · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, listCapInt]
        linarith
      · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, listValNat]
        omega

def usedSum : List (Nat × Nat × Nat) → List Nat → Nat
  | _ :: es, m :: ms => m + usedSum es ms
  | _, _ => 0

lemma usedSum_eq_zero : ∀ es ms, usedSum es ms = 0 →
    listCapInt es ms = 0 ∧ listValNat es ms = 0
  | [], _, _ => ⟨by simp [listCapInt], by simp [listValNat]⟩
  | _ :: _, [], _ => ⟨by simp [listCapInt], by simp [listValNat]⟩
  | (_, _, _) :: es, m :: ms, h => by
    simp only [usedSum] at h
    have hm : m = 0 := by omega
    have hrest := usedSum_eq_zero es ms (by omega)
    subst hm
    simp [listCapInt, listValNat, hrest.1, hrest.2]

lemma usedSum_eq_one : ∀ es ms, usedSum es ms = 1 →
    ∃ e ∈ es, listCapInt es ms = (e.1 : ℝ) / e.2.1 ∧ listValNat es ms = e.2.2
  | [], _, h => by simp [usedSum] at h
  | _ :: _, [], h => by simp [usedSum] at h
  | e :: es, m :: ms, h => by
    simp only [usedSum] at h
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · obtain ⟨e', he', hc, hv⟩ := usedSum_eq_one es ms (by omega)
      exact ⟨e', by simp [he'], by simpa [listCapInt] using hc, by simpa [listValNat] using hv⟩
    · have hm1 : m = 1 := by omega
      have hrest := usedSum_eq_zero es ms (by omega)
      subst hm1
      exact ⟨e, by simp, by simp [listCapInt, hrest.1], by simp [listValNat, hrest.2]⟩

lemma usedSum_eq_two : ∀ es ms, usedSum es ms = 2 →
    ∃ pre e1 rest, es = pre ++ e1 :: rest ∧ ∃ e2 ∈ e1 :: rest,
      listCapInt es ms = (e1.1 : ℝ) / e1.2.1 + (e2.1 : ℝ) / e2.2.1 ∧
      listValNat es ms = e1.2.2 + e2.2.2
  | [], _, h => by simp [usedSum] at h
  | _ :: _, [], h => by simp [usedSum] at h
  | e :: es, m :: ms, h => by
    simp only [usedSum] at h
    rcases eq_or_ne m 0 with rfl | hm0
    · obtain ⟨pre, e1, rest, hsp, e2, he2, hc, hv⟩ := usedSum_eq_two es ms (by omega)
      refine ⟨e :: pre, e1, rest, by simp [hsp], e2, he2, ?_, ?_⟩
      · simp only [listCapInt, Nat.cast_zero, zero_mul, zero_add]; exact hc
      · simp only [listValNat, Nat.zero_mul, Nat.zero_add]; exact hv
    · rcases eq_or_ne m 1 with rfl | hm1
      · obtain ⟨e2, he2, hc, hv⟩ := usedSum_eq_one es ms (by omega)
        refine ⟨[], e, es, rfl, e2, by simp [he2], ?_, ?_⟩
        · simp only [listCapInt, Nat.cast_one, one_mul, hc]
        · simp only [listValNat, Nat.one_mul, hv]
      · have hm2 : m = 2 := by omega
        have hrest := usedSum_eq_zero es ms (by omega)
        subst hm2
        refine ⟨[], e, es, rfl, e, by simp, ?_, ?_⟩
        · simp only [listCapInt, Nat.cast_ofNat, hrest.1, add_zero]; ring
        · simp only [listValNat, hrest.2, add_zero, Nat.two_mul]

lemma head_cap_lb (capN capD : Nat) (hcapD : 0 < capD) : ∀ hs ms,
    (∀ e ∈ hs, 0 < e.1 ∧ 0 < e.2.1 ∧ isHeadEntry capN capD e = true) →
    (usedSum hs ms : ℝ) * ((capN : ℝ) / (3 * capD)) ≤ listCapInt hs ms
  | [], _, _ => by simp [usedSum, listCapInt]
  | _ :: _, [], _ => by simp [usedSum, listCapInt]
  | e :: hs, m :: ms, h => by
    have he := h e (by simp)
    have ih := head_cap_lb capN capD hcapD hs ms (fun e' he' => h e' (by simp [he']))
    have hhd : isHeadEntry capN capD e = true := he.2.2
    unfold isHeadEntry at hhd
    simp only [Nat.ble_eq] at hhd
    have hc : (capN : ℝ) / (3 * capD) ≤ (e.1 : ℝ) / e.2.1 := by
      rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast he.2.1)]
      have hcast : (e.2.1 : ℝ) * capN ≤ 3 * e.1 * capD := by exact_mod_cast hhd
      linarith
    have hm := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m)
    simp only [usedSum, listCapInt, Nat.cast_add, add_mul]
    linarith

lemma head_count_le_two (capN capD : Nat) (hcapD : 0 < capD) (hs ms)
    (h : ∀ e ∈ hs, 0 < e.1 ∧ 0 < e.2.1 ∧ isHeadEntry capN capD e = true)
    (hcap : listCapInt hs ms < (capN : ℝ) / capD) : usedSum hs ms ≤ 2 := by
  have hcapN : 0 < capN := by
    by_contra h0
    have hcz : capN = 0 := by omega
    subst hcz
    have := listCapInt_nonneg hs ms
    simp at hcap; linarith
  have hlb := head_cap_lb capN capD hcapD hs ms h
  have hunit : (0 : ℝ) < (capN : ℝ) / (3 * capD) := by positivity
  have hlt : (usedSum hs ms : ℝ) * ((capN : ℝ) / (3 * capD)) < 3 * ((capN : ℝ) / (3 * capD)) := by
    have heq : 3 * ((capN : ℝ) / (3 * capD)) = (capN : ℝ) / capD := by ring
    linarith
  have hlt' : (usedSum hs ms : ℝ) < 3 := lt_of_mul_lt_mul_right hlt hunit.le
  have hnat : usedSum hs ms < 3 := by exact_mod_cast hlt'
  omega

lemma filter_fit_capVal (hrn hrd : Nat) (hhrd : 0 < hrd) : ∀ l ms,
    (∀ e ∈ l, 0 < e.1 ∧ 0 < e.2.1) →
    listCapInt l ms < (hrn : ℝ) / hrd →
    ∃ ms',
      listCapInt (l.filter (fun e => Nat.blt (e.1 * hrd) (hrn * e.2.1))) ms' = listCapInt l ms ∧
      listValNat (l.filter (fun e => Nat.blt (e.1 * hrd) (hrn * e.2.1))) ms' = listValNat l ms
  | [], _, _, _ => ⟨[], by simp [listCapInt], by simp [listValNat]⟩
  | _ :: _, [], _, _ => ⟨[], by simp [listCapInt_nil_ms], by simp [listValNat_nil_ms]⟩
  | e :: l, m :: ms, hpos, hcap => by
    have he := hpos e (by simp)
    have hl : ∀ e' ∈ l, 0 < e'.1 ∧ 0 < e'.2.1 := fun e' he' => hpos e' (by simp [he'])
    cases hfit : Nat.blt (e.1 * hrd) (hrn * e.2.1)
    · have hge : hrn * e.2.1 ≤ e.1 * hrd := by
        have hnot : ¬ (e.1 * hrd + 1 ≤ hrn * e.2.1) := fun h => by
          have : Nat.blt (e.1 * hrd) (hrn * e.2.1) = true := Nat.ble_eq.mpr h
          rw [hfit] at this; cases this
        omega
      have hm0 : m = 0 := by
        by_contra hm
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
        have h1 : (hrn : ℝ) / hrd ≤ (e.1 : ℝ) / e.2.1 := by
          rw [div_le_div_iff₀ (by exact_mod_cast hhrd) (by exact_mod_cast he.2)]
          exact_mod_cast hge
        have h2 : (e.1 : ℝ) / e.2.1 ≤ (m : ℝ) * ((e.1 : ℝ) / e.2.1) := by
          have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
          have : 0 ≤ (e.1 : ℝ) / e.2.1 := by positivity
          nlinarith
        have h3 := listCapInt_nonneg l ms
        unfold listCapInt at hcap
        linarith
      subst hm0
      have hcap' : listCapInt l ms < (hrn : ℝ) / hrd := by simpa [listCapInt] using hcap
      obtain ⟨ms', hc, hv⟩ := filter_fit_capVal hrn hrd hhrd l ms hl hcap'
      exact ⟨ms', by simp [hfit, listCapInt, hc],
                   by simp [hfit, listValNat, hv]⟩
    · have hcap' : listCapInt l ms < (hrn : ℝ) / hrd := by
        have hnn : 0 ≤ (m : ℝ) * ((e.1 : ℝ) / e.2.1) := by positivity
        unfold listCapInt at hcap; linarith
      obtain ⟨ms', hc, hv⟩ := filter_fit_capVal hrn hrd hhrd l ms hl hcap'
      exact ⟨m :: ms', by simp [hfit, listCapInt, hc],
                        by simp [hfit, listValNat, hv]⟩

theorem remComboOK_sound (tail hints : List (Nat × Nat × Nat)) (rn rd bRem : Nat)
    (hrd : 0 < rd) (hpair : tail.Pairwise (fun a b => rateIntLe a b = true))
    (hpos : ∀ e ∈ tail, 0 < e.1 ∧ 0 < e.2.1)
    (hhints : ∀ h ∈ hints, 0 < h.2.1 ∧
      bnbGoInt (tail.filter (fun (sn, sd, _) => Nat.blt (sn * h.2.1) (h.1 * sd))) h.1 h.2.1 h.2.2 = true)
    (hok : remComboOK tail hints rn rd bRem = true) :
    ∀ msT, listCapInt tail msT < (rn : ℝ) / rd → listValNat tail msT ≤ bRem := by
  intro msT hcap
  cases tail with
  | nil => simp [listValNat]
  | cons t0 tailRest =>
    rcases t0 with ⟨t0n, t0d, t0v⟩
    simp only [remComboOK, Bool.or_eq_true, Nat.ble_eq, List.any_eq_true] at hok
    rcases hok with hlp | ⟨⟨hrn, hrd', hbud⟩, hmem, hle⟩
    · have he0 := hpos (t0n, t0d, t0v) (by simp)
      have hpr := (List.pairwise_cons.1 hpair).1
      have hle_lp := listVal_lp_le t0n t0d t0v he0.1 he0.2 ((t0n, t0d, t0v) :: tailRest) msT (by
        intro e he
        rcases List.mem_cons.1 he with rfl | he'
        · refine ⟨he0.1, he0.2, ?_⟩; unfold rateIntLe; simp
        · exact ⟨(hpos e (by simp [he'])).1, (hpos e (by simp [he'])).2, hpr e he'⟩)
      have hreal : (listValNat ((t0n, t0d, t0v) :: tailRest) msT : ℝ) ≤ bRem := by
        have hv : 0 ≤ (t0v : ℝ) * t0d / t0n := by positivity
        have hmul := mul_le_mul_of_nonneg_right hcap.le hv
        have hrhs : ((rn : ℝ) / rd) * ((t0v : ℝ) * t0d / t0n) ≤ bRem := by
          rw [div_mul_div_comm, div_le_iff₀ (by exact_mod_cast Nat.mul_pos hrd he0.1)]
          have hcast : (rn : ℝ) * t0v * t0d ≤ (bRem : ℝ) * t0n * rd := by exact_mod_cast hlp
          linarith
        linarith
      exact_mod_cast hreal
    · simp only [Bool.and_eq_true, Nat.ble_eq] at hle
      obtain ⟨hhrd', hbnb⟩ := hhints (hrn, hrd', hbud) hmem
      have hcap' : listCapInt ((t0n, t0d, t0v) :: tailRest) msT < (hrn : ℝ) / hrd' := by
        have hq : (rn : ℝ) / rd ≤ (hrn : ℝ) / hrd' := by
          rw [div_le_div_iff₀ (by exact_mod_cast hrd) (by exact_mod_cast hhrd')]
          exact_mod_cast hle.1
        linarith
      obtain ⟨ms', hc, hv⟩ := filter_fit_capVal hrn hrd' hhrd' ((t0n, t0d, t0v) :: tailRest) msT hpos hcap'
      rw [← hv]
      have hsub := bnbGoInt_sound (((t0n, t0d, t0v) :: tailRest).filter
          (fun e => Nat.blt (e.1 * hrd') (hrn * e.2.1))) hrn hrd' hbud hhrd'
        (hpair.filter _)
        (fun e he => hpos e (List.mem_of_mem_filter he))
        hbnb ms' (by rw [hc]; exact hcap')
      exact Nat.le_trans hsub hle.2

lemma splitPairsOK_sound (tail hints : List (Nat × Nat × Nat)) (capN capD bud s1n s1d v1 : Nat)
    (hcapD : 0 < capD) (hs1 : 0 < s1n ∧ 0 < s1d)
    (hpair : tail.Pairwise (fun a b => rateIntLe a b = true))
    (hpos : ∀ e ∈ tail, 0 < e.1 ∧ 0 < e.2.1)
    (hhints : ∀ h ∈ hints, 0 < h.2.1 ∧
      bnbGoInt (tail.filter (fun (sn, sd, _) => Nat.blt (sn * h.2.1) (h.1 * sd))) h.1 h.2.1 h.2.2 = true) :
    ∀ l₂, (∀ e ∈ l₂, 0 < e.1 ∧ 0 < e.2.1) →
    splitPairsOK tail hints capN capD bud s1n s1d v1 l₂ = true →
    ∀ e2 ∈ l₂, ∀ msT,
      (s1n : ℝ) / s1d + (e2.1 : ℝ) / e2.2.1 + listCapInt tail msT < (capN : ℝ) / capD →
      v1 + e2.2.2 + listValNat tail msT ≤ bud
  | [], _, _, _, he2, _, _ => by simp at he2
  | (s2n, s2d, v2) :: rest, hl₂, hok, e2, he2, msT, hcap => by
    simp only [splitPairsOK, Bool.and_eq_true] at hok
    rcases List.mem_cons.1 he2 with rfl | he2'
    · have hs2 := hl₂ (s2n, s2d, v2) (by simp)
      have hnn := listCapInt_nonneg tail msT
      have hfitR : (s1n : ℝ) / s1d + (s2n : ℝ) / s2d < (capN : ℝ) / capD := by linarith
      have hfitN : s1n * s2d * capD + s2n * s1d * capD < capN * s1d * s2d := by
        have hs1d0 : 0 < (s1d : ℝ) := by exact_mod_cast hs1.2
        have hs2d0 : 0 < (s2d : ℝ) := by exact_mod_cast hs2.2
        have hcD0 : 0 < (capD : ℝ) := by exact_mod_cast hcapD
        have : ((s1n * s2d * capD + s2n * s1d * capD : ℕ) : ℝ) < ((capN * s1d * s2d : ℕ) : ℝ) := by
          push_cast
          have := mul_lt_mul_of_pos_right hfitR (mul_pos (mul_pos hs1d0 hs2d0) hcD0)
          field_simp at this
          linarith
        exact_mod_cast this
      have hblt : Nat.blt (s1n * s2d * capD + s2n * s1d * capD) (capN * s1d * s2d) = true := by
        simpa [Nat.blt] using hfitN
      have hok1 := hok.1
      rw [hblt] at hok1
      simp only [Bool.and_eq_true, Nat.ble_eq] at hok1
      have hcapT : listCapInt tail msT <
          ((capN * s1d * s2d - (s1n * s2d + s2n * s1d) * capD : ℕ) : ℝ) / ((capD * s1d * s2d : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by nlinarith)]
        have hs1d0 : 0 < (s1d : ℝ) := by exact_mod_cast hs1.2
        have hs2d0 : 0 < (s2d : ℝ) := by exact_mod_cast hs2.2
        have hcD0 : 0 < (capD : ℝ) := by exact_mod_cast hcapD
        rw [lt_div_iff₀ (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hcapD hs1.2) hs2.2)]
        have hmul := mul_lt_mul_of_pos_right hcap (mul_pos (mul_pos hcD0 hs1d0) hs2d0)
        field_simp at hmul
        push_cast; linarith
      have htail := remComboOK_sound tail hints
        (capN * s1d * s2d - (s1n * s2d + s2n * s1d) * capD) (capD * s1d * s2d) (bud - (v1 + v2))
        (Nat.mul_pos (Nat.mul_pos hcapD hs1.2) hs2.2) hpair hpos hhints hok1.2 msT hcapT
      dsimp only at *; omega
    · exact splitPairsOK_sound tail hints capN capD bud s1n s1d v1 hcapD hs1 hpair hpos hhints
        rest (fun e he => hl₂ e (by simp [he])) hok.2 e2 he2' msT hcap

lemma splitCombosOK_sound1 (tail hints : List (Nat × Nat × Nat)) (capN capD bud : Nat)
    (hcapD : 0 < capD)
    (hpair : tail.Pairwise (fun a b => rateIntLe a b = true))
    (hpos : ∀ e ∈ tail, 0 < e.1 ∧ 0 < e.2.1)
    (hhints : ∀ h ∈ hints, 0 < h.2.1 ∧
      bnbGoInt (tail.filter (fun (sn, sd, _) => Nat.blt (sn * h.2.1) (h.1 * sd))) h.1 h.2.1 h.2.2 = true) :
    ∀ l₁, (∀ e ∈ l₁, 0 < e.1 ∧ 0 < e.2.1) →
    splitCombosOK tail hints capN capD bud l₁ = true →
    ∀ e1 ∈ l₁, ∀ msT,
      (e1.1 : ℝ) / e1.2.1 + listCapInt tail msT < (capN : ℝ) / capD →
      e1.2.2 + listValNat tail msT ≤ bud
  | [], _, _, _, he1, _, _ => by simp at he1
  | (s1n, s1d, v1) :: rest, hl₁, hok, e1, he1, msT, hcap => by
    simp only [splitCombosOK, Bool.and_eq_true] at hok
    rcases List.mem_cons.1 he1 with rfl | he1'
    · have hs1 := hl₁ (s1n, s1d, v1) (by simp)
      have hnn := listCapInt_nonneg tail msT
      have hfitR : (s1n : ℝ) / s1d < (capN : ℝ) / capD := by linarith
      have hfitN : s1n * capD < capN * s1d := by
        rw [div_lt_div_iff₀ (by exact_mod_cast hs1.2) (by exact_mod_cast hcapD)] at hfitR
        exact_mod_cast hfitR
      have hblt : Nat.blt (s1n * capD) (capN * s1d) = true := by simpa [Nat.blt] using hfitN
      have hok1 := hok.1
      rw [hblt] at hok1
      simp only [Bool.and_eq_true, Nat.ble_eq] at hok1
      have hcapT : listCapInt tail msT < ((capN * s1d - s1n * capD : ℕ) : ℝ) / ((capD * s1d : ℕ) : ℝ) := by
        rw [Nat.cast_sub (Nat.le_of_lt hfitN)]
        have hs1d0 : 0 < (s1d : ℝ) := by exact_mod_cast hs1.2
        have hcD0 : 0 < (capD : ℝ) := by exact_mod_cast hcapD
        rw [lt_div_iff₀ (by exact_mod_cast Nat.mul_pos hcapD hs1.2)]
        have hmul := mul_lt_mul_of_pos_right hcap (mul_pos hcD0 hs1d0)
        field_simp at hmul
        push_cast; linarith
      have htail := remComboOK_sound tail hints (capN * s1d - s1n * capD) (capD * s1d) (bud - v1)
        (Nat.mul_pos hcapD hs1.2) hpair hpos hhints hok1.1.2 msT hcapT
      dsimp only at *; omega
    · exact splitCombosOK_sound1 tail hints capN capD bud hcapD hpair hpos hhints
        rest (fun e he => hl₁ e (by simp [he])) hok.2 e1 he1' msT hcap

lemma splitCombosOK_sound2 (tail hints : List (Nat × Nat × Nat)) (capN capD bud : Nat)
    (hcapD : 0 < capD)
    (hpair : tail.Pairwise (fun a b => rateIntLe a b = true))
    (hpos : ∀ e ∈ tail, 0 < e.1 ∧ 0 < e.2.1)
    (hhints : ∀ h ∈ hints, 0 < h.2.1 ∧
      bnbGoInt (tail.filter (fun (sn, sd, _) => Nat.blt (sn * h.2.1) (h.1 * sd))) h.1 h.2.1 h.2.2 = true) :
    ∀ pre e1 rest, (∀ e ∈ pre ++ e1 :: rest, 0 < e.1 ∧ 0 < e.2.1) →
    splitCombosOK tail hints capN capD bud (pre ++ e1 :: rest) = true →
    ∀ e2 ∈ e1 :: rest, ∀ msT,
      (e1.1 : ℝ) / e1.2.1 + (e2.1 : ℝ) / e2.2.1 + listCapInt tail msT < (capN : ℝ) / capD →
      e1.2.2 + e2.2.2 + listValNat tail msT ≤ bud
  | [], (s1n, s1d, v1), rest, hl₁, hok, e2, he2, msT, hcap => by
    simp only [List.nil_append, splitCombosOK, Bool.and_eq_true] at hok hl₁
    have hs1 := hl₁ (s1n, s1d, v1) (by simp)
    have hnn := listCapInt_nonneg tail msT
    have hnn2 : 0 ≤ (e2.1 : ℝ) / e2.2.1 := by positivity
    have hfitR : (s1n : ℝ) / s1d < (capN : ℝ) / capD := by linarith
    have hfitN : s1n * capD < capN * s1d := by
      rw [div_lt_div_iff₀ (by exact_mod_cast hs1.2) (by exact_mod_cast hcapD)] at hfitR
      exact_mod_cast hfitR
    have hblt : Nat.blt (s1n * capD) (capN * s1d) = true := by simpa [Nat.blt] using hfitN
    have hok1 := hok.1
    rw [hblt] at hok1
    simp only [Bool.and_eq_true] at hok1
    exact splitPairsOK_sound tail hints capN capD bud s1n s1d v1 hcapD hs1 hpair hpos hhints
      ((s1n, s1d, v1) :: rest) hl₁ hok1.2 e2 he2 msT hcap
  | a :: pre, e1, rest, hl₁, hok, e2, he2, msT, hcap => by
    simp only [List.cons_append, splitCombosOK, Bool.and_eq_true] at hok
    exact splitCombosOK_sound2 tail hints capN capD bud hcapD hpair hpos hhints
      pre e1 rest (fun e he => hl₁ e (by simp [he])) hok.2 e2 he2 msT hcap

theorem splitTailCheck_sound (entries : List (Nat × Nat × Nat)) (capN capD bud : Nat)
    (hints : List (Nat × Nat × Nat)) (hcapD : 0 < capD)
    (hpair : entries.Pairwise (fun a b => rateIntLe a b = true))
    (hpos : ∀ e ∈ entries, 0 < e.1 ∧ 0 < e.2.1)
    (hok : splitTailCheck entries capN capD bud hints = true) :
    ∀ ms, listCapInt entries ms < (capN : ℝ) / capD → listValNat entries ms ≤ bud := by
  intro ms hcap
  unfold splitTailCheck at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨hhints, hrem0⟩, hcomb⟩ := hok
  set head := entries.filter (isHeadEntry capN capD)
  set tail := entries.filter (fun e => !(isHeadEntry capN capD e))
  have hhints' : ∀ h ∈ hints, 0 < h.2.1 ∧
      bnbGoInt (tail.filter (fun (sn, sd, _) => Nat.blt (sn * h.2.1) (h.1 * sd))) h.1 h.2.1 h.2.2 = true := by
    intro h hm
    have := hhints h hm
    simp only [Nat.blt_eq] at this
    exact ⟨this.1, this.2⟩
  obtain ⟨msH, msT, hcSum, hvSum⟩ := splitFilter_capVal (isHeadEntry capN capD) entries ms
  have htail_pair : tail.Pairwise (fun a b => rateIntLe a b = true) := hpair.filter _
  have htail_pos : ∀ e ∈ tail, 0 < e.1 ∧ 0 < e.2.1 := fun e he => hpos e (List.mem_of_mem_filter he)
  have hhead_pos : ∀ e ∈ head, 0 < e.1 ∧ 0 < e.2.1 ∧ isHeadEntry capN capD e = true := by
    intro e he
    have hm := List.mem_filter.1 he
    exact ⟨(hpos e hm.1).1, (hpos e hm.1).2, hm.2⟩
  have hcH : listCapInt head msH < (capN : ℝ) / capD := by
    have := listCapInt_nonneg tail msT; linarith
  have hle2 := head_count_le_two capN capD hcapD head msH hhead_pos hcH
  have hcSum' : listCapInt head msH + listCapInt tail msT = listCapInt entries ms := hcSum
  have hvSum' : listValNat head msH + listValNat tail msT = listValNat entries ms := hvSum
  have hm : usedSum head msH = 0 ∨ usedSum head msH = 1 ∨ usedSum head msH = 2 := by omega
  rcases hm with h0 | h1 | h2
  · obtain ⟨hch, hvh⟩ := usedSum_eq_zero head msH h0
    have hcapT : listCapInt tail msT < (capN : ℝ) / capD := by linarith
    have htail := remComboOK_sound tail hints capN capD bud hcapD htail_pair htail_pos hhints' hrem0 msT hcapT
    omega
  · obtain ⟨e1, he1, hch, hvh⟩ := usedSum_eq_one head msH h1
    have hcapT : (e1.1 : ℝ) / e1.2.1 + listCapInt tail msT < (capN : ℝ) / capD := by linarith
    have hres := splitCombosOK_sound1 tail hints capN capD bud hcapD htail_pair htail_pos hhints'
      head (fun e he => ⟨(hhead_pos e he).1, (hhead_pos e he).2.1⟩) hcomb e1 he1 msT hcapT
    omega
  · obtain ⟨pre, e1, rest, hsp, e2, he2, hch, hvh⟩ := usedSum_eq_two head msH h2
    have hcapT : (e1.1 : ℝ) / e1.2.1 + (e2.1 : ℝ) / e2.2.1 + listCapInt tail msT < (capN : ℝ) / capD := by
      linarith
    rw [hsp] at hcomb
    have hhl : ∀ e ∈ pre ++ e1 :: rest, 0 < e.1 ∧ 0 < e.2.1 := by
      intro e he; rw [← hsp] at he; exact ⟨(hhead_pos e he).1, (hhead_pos e he).2.1⟩
    have hres := splitCombosOK_sound2 tail hints capN capD bud hcapD htail_pair htail_pos hhints'
      pre e1 rest hhl hcomb e2 he2 msT hcapT
    omega

theorem solveIntList_sound (entsRaw : List (Nat × Nat × Nat)) (capN capD budInt : Nat)
    (splitHints? : Option (List (Nat × Nat × Nat))) (hcapD : 0 < capD)
    (hpos : ∀ e ∈ entsRaw, 0 < e.1 ∧ 0 < e.2.1)
    (hok : solveIntList entsRaw capN capD budInt splitHints? = true) :
    ∀ ms, listCapInt entsRaw ms < (capN : ℝ) / capD → listValNat entsRaw ms ≤ budInt := by
  intro ms hcap
  cases entsRaw with
  | nil => simp [listValNat]
  | cons a rest =>
    simp only [solveIntList] at hok
    cases hlp : allLpOK capN capD budInt (a :: rest)
    · rw [hlp] at hok
      dsimp only at hok
      simp only [Bool.and_eq_true] at hok
      set ents := fastSort rateIntLe 9 (a :: rest)
      have hperm : ents.Perm (a :: rest) := fastSort_perm rateIntLe 9 (a :: rest)
      have hpos' : ∀ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 := fun e he => hpos e (hperm.mem_iff.1 he)
      have hpair := checkDescInt_pairwise ents hok.1 rateIntLe_trans hpos'
      obtain ⟨ms', hc', hv'⟩ := perm_capValInt hperm ms
      rw [← hv']
      have hcap' : listCapInt ents ms' < (capN : ℝ) / capD := by linarith
      cases splitHints? with
      | none => exact bnbGoInt_sound ents capN capD budInt hcapD hpair hpos' hok.2 ms' hcap'
      | some hints => exact splitTailCheck_sound ents capN capD budInt hints hcapD hpair hpos' hok.2 ms' hcap'
    · exact allLpOK_sound capN capD budInt hcapD (a :: rest) ms hpos hlp hcap

theorem solveExactList_sound (kept : List (Nat × Nat × Nat × Nat)) (capN capD budN budD : Nat)
    (hcapD : 0 < capD) (hbudD : 0 < budD)
    (hpos : ∀ e ∈ kept, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2)
    (hok : solveExactList kept capN capD budN budD = true) :
    ∀ ms, listCapEx kept ms < (capN : ℝ) / capD → listValEx kept ms ≤ (budN : ℝ) / budD := by
  intro ms hcap
  cases kept with
  | nil => simp only [listValEx]; exact div_nonneg (Nat.cast_nonneg (α := ℝ) budN) (Nat.cast_nonneg (α := ℝ) budD)
  | cons a rest =>
    simp only [solveExactList, Bool.and_eq_true] at hok
    set sorted := fastSort rateExLe 9 (a :: rest)
    have hperm : sorted.Perm (a :: rest) := fastSort_perm rateExLe 9 (a :: rest)
    have hpos' : ∀ e ∈ sorted, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 :=
      fun e he => hpos e (hperm.mem_iff.1 he)
    have hpair := checkDescEx_pairwise sorted hok.1 hpos'
    obtain ⟨ms', hc', hv'⟩ := perm_capValEx hperm ms
    rw [← hv']
    exact bnbGoExact_sound sorted capN capD budN budD hcapD hbudD hpair hpos' hok.2 ms' (by linarith)

/-! ## Section 3: Table validation, Blocked SweepInv & PQ Charge Representation -/

lemma nat_beq_true {a b : Nat} (h : a = b) : Nat.beq a b = true := by
  subst h; exact Nat.beq_refl _

lemma nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

lemma foldl_add_nat {α : Type*} (f : α → Nat) :
    ∀ (l : List α) (s : Nat), l.foldl (fun acc e => acc + f e) s = s + (l.map f).sum
  | [], _ => by simp
  | e :: l, s => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, foldl_add_nat f l]
    omega

lemma foldl_pq_step (bp : Nat × Nat) : ∀ (items : List (Nat × Nat × Nat × Nat)) (p qv : Nat),
    items.foldl (fun (pq : Nat × Nat) e =>
      let vn := e.1 * bp.1
      match Nat.blt bp.2 (2 * vn) with
      | true => (pq.1, pq.2 + e.2.2.2)
      | false => (pq.1 + e.2.2.2, pq.2 + e.2.2.2)) (p, qv) =
    (p + (items.map (fun e => if Nat.blt bp.2 (2 * (e.1 * bp.1)) then 0 else e.2.2.2)).sum,
     qv + (items.map (·.2.2.2)).sum)
  | [], _, _ => by simp
  | e :: items, p, qv => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    cases h : Nat.blt bp.2 (2 * (e.1 * bp.1))
    · simp only [foldl_pq_step bp items]
      ext <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · simp only [foldl_pq_step bp items]
      ext <;> simp only [↓reduceIte] <;> omega

lemma foldl_pq_tiny : ∀ (items : List (Nat × Nat × Nat × Nat)) (p qv : Nat),
    items.foldl (fun (pq : Nat × Nat) e =>
      let vr := resL.getD (e.1 - 1) (0, 1)
      match Nat.blt vr.2 (2 * vr.1) with
      | true => (pq.1, pq.2 + e.2.2.2)
      | false => (pq.1 + e.2.2.2, pq.2 + e.2.2.2)) (p, qv) =
    (p + (items.map (fun e =>
        let vr := resL.getD (e.1 - 1) (0, 1)
        if Nat.blt vr.2 (2 * vr.1) then 0 else e.2.2.2)).sum,
     qv + (items.map (·.2.2.2)).sum)
  | [], _, _ => by simp
  | e :: items, p, qv => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    cases h : Nat.blt (resL.getD (e.1 - 1) (0, 1)).2 (2 * (resL.getD (e.1 - 1) (0, 1)).1)
    · rw [foldl_pq_tiny items]
      ext <;> simp <;> omega
    · rw [foldl_pq_tiny items]
      ext <;> simp; omega

lemma checkAllRowsAux_spec : ∀ (bRest : List (Nat × Nat)) (bPrev : Nat × Nat) (j0 : Nat)
    (pRest : List (Nat × Nat × List (Nat × Nat × Nat × Nat))),
    checkAllRowsAux bPrev j0 pRest bRest = true →
    2 ≤ j0 → j0 + bRest.length = 904 →
    bPrev = bL.getD (j0 - 1) (0, 1) →
    (∀ r, r < bRest.length → bRest.getD r (0, 1) = bL.getD (j0 + r) (0, 1)) →
    pRest.map (·.1) = List.range' j0 (905 - j0) ∧
    (∀ j D items, (j, D, items) ∈ pRest →
      rowOK (D, items) = true ∧ items ≠ [] ∧
      (j = 904 → ∀ e ∈ items, 1 ≤ e.1 ∧ e.1 ≤ resL.length) ∧
      (j ≤ 903 → 2 ≤ j ∧
        (∀ e ∈ items, 0 < e.1 ∧ e.1 * (bL.getD (j - 1) (0, 1)).1 ≤ (bL.getD (j - 1) (0, 1)).2) ∧
        (j ≤ 342 → (∀ e ∈ items, e.1 = 1 ∨ e.1 = 2) ∧ (∃ e ∈ items, e.1 = 2))))
  | [], bPrev, j0, pRest, haux, hj0, hlen, hbPrev, _hbGet => by
    have hj904 : j0 = 904 := by simp at hlen; omega
    subst hj904
    rcases pRest with _ | ⟨⟨jg, D, items⟩, _ | _⟩
    · simp [checkAllRowsAux] at haux
    · simp only [checkAllRowsAux, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true',
        List.isEmpty_eq_false_iff, List.all_eq_true, Nat.ble_eq] at haux
      rcases haux with ⟨⟨⟨hjg, hrok⟩, hne⟩, hall⟩
      subst hjg
      refine ⟨by simp, fun j D' items' hm => ?_⟩
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩
      exact ⟨hrok, hne, fun _ => hall, fun hle => by omega⟩
    · simp [checkAllRowsAux] at haux
  | bCurr :: bRest, bPrev, j0, pRest, haux, hj0, hlen, hbPrev, hbGet => by
    have hj903 : j0 ≤ 903 := by simp at hlen; omega
    rcases pRest with _ | ⟨⟨jg, D, items⟩, pRest'⟩
    · simp [checkAllRowsAux] at haux
    · rw [checkAllRowsAux.eq_2, Bool.and_eq_true] at haux
      rcases haux with ⟨hcur, hnext⟩
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.all_eq_true,
        Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcur
      rcases hcur with ⟨⟨⟨⟨⟨hjg, _⟩, hrok⟩, hne⟩, heitems⟩, hlarge⟩
      subst hjg
      have ih := checkAllRowsAux_spec bRest bCurr (j0 + 1) pRest' hnext (by omega)
        (by simp only [List.length_cons] at hlen; omega)
        (by have h := hbGet 0 (by simp); simpa using h)
        (fun r hr => by
          have h := hbGet (r + 1) (by simp [hr])
          simp only [List.getD_cons_succ] at h
          rw [h, show j0 + (r + 1) = j0 + 1 + r by omega])
      refine ⟨?_, ?_⟩
      · have hr : 905 - j0 = (905 - (j0 + 1)) + 1 := by omega
        rw [hr, List.range']
        simp only [List.map_cons, ih.1]
      · intro j D' items' hm
        rcases List.mem_cons.1 hm with h0 | htail
        · simp only [Prod.mk.injEq] at h0
          rcases h0 with ⟨rfl, rfl, rfl⟩
          refine ⟨hrok, hne, fun h => absurd h (by omega), fun _ => ⟨hj0, ?_, ?_⟩⟩
          · intro e he
            have hei := heitems e he
            rw [← hbPrev]
            exact ⟨Nat.ble_eq.mp hei.1, hei.2⟩
          · intro h342
            have hb342 : Nat.ble j 342 = true := Nat.ble_eq.mpr h342
            rw [hb342] at hlarge
            simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
              Bool.or_eq_true, Nat.beq_eq] at hlarge
            exact ⟨hlarge.1, hlarge.2⟩
        · exact ih.2 j D' items' htail

lemma find_eq_of_mem_nodup {α : Type*} (k : α → Nat) (l : List α) (x : α)
    (hx : x ∈ l) (hnd : (l.map k).Nodup) :
    l.find? (fun y => decide (k y = k x)) = some x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hx with rfl | hx'
    · simp
    · have hne : k a ≠ k x := fun h => hnd.1 (h ▸ List.mem_map_of_mem hx')
      simp [hne, ih hx' hnd.2]

structure AllRowsInfo where
  bLen : bL.length = 904
  bAnti : antiB bL = true
  bPos : ∀ p ∈ bL, 0 < p.2 ∧ 0 < p.1 ∧ p.1 ≤ p.2
  resLen : resL.length = 73
  resPos : ∀ p ∈ resL, 0 < p.2 ∧ 0 < p.1 ∧ p.1 ≤ p.2
  propKeys : propL.map (·.1) = List.range' 2 903
  rowOKAll : ∀ j, 2 ≤ j → j ≤ 904 → rowOK (classRow j) = true ∧ (classRow j).2 ≠ []
  smallPos : ∀ j, 2 ≤ j → j ≤ 903 → ∀ e ∈ (classRow j).2,
    0 < e.1 ∧ e.1 * (bL.getD (j - 1) (0, 1)).1 ≤ (bL.getD (j - 1) (0, 1)).2
  largeSub : ∀ j, 2 ≤ j → j ≤ 342 →
    (∀ e ∈ (classRow j).2, e.1 = 1 ∨ e.1 = 2) ∧ (∃ e ∈ (classRow j).2, e.1 = 2)
  tinyRes : ∀ e ∈ (classRow 904).2, 1 ≤ e.1 ∧ e.1 ≤ resL.length

theorem checkAllRowsOK_spec (h : checkAllRowsOK = true) : AllRowsInfo := by
  unfold checkAllRowsOK at h
  simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hbLen, hbUnit⟩, hbAnti⟩, hresLen⟩, hresUnit⟩, haux⟩
  rcases hbL : bL with _ | ⟨b0, _ | ⟨b1, bRest⟩⟩
  · rw [hbL] at hbLen; simp at hbLen
  · rw [hbL] at hbLen; simp at hbLen
  · rw [hbL] at haux
    have hbPos : ∀ p ∈ bL, 0 < p.2 ∧ 0 < p.1 ∧ p.1 ≤ p.2 := by
      intro p hp
      have hu := hbUnit p hp
      unfold checkUnitFrac at hu
      simp only [Bool.and_eq_true, Nat.blt, Nat.ble_eq] at hu
      omega
    have hresPos : ∀ p ∈ resL, 0 < p.2 ∧ 0 < p.1 ∧ p.1 ≤ p.2 := by
      intro p hp
      have hu := hresUnit p hp
      unfold checkUnitFrac at hu
      simp only [Bool.and_eq_true, Nat.blt, Nat.ble_eq] at hu
      omega
    have hlenRest : 2 + bRest.length = 904 := by rw [hbL] at hbLen; simp at hbLen; omega
    dsimp only at haux
    obtain ⟨hkeys, hprop⟩ := checkAllRowsAux_spec bRest b1 2 propL haux le_rfl hlenRest
      (by simp [hbL])
      (fun r hr => by
        rw [hbL, show 2 + r = r + 1 + 1 by omega]
        simp [List.getD_eq_getElem?_getD])
    have hnd : (propL.map (·.1)).Nodup := by rw [hkeys]; exact List.nodup_range'
    have hclass : ∀ j, 2 ≤ j → j ≤ 904 →
        ∃ D items, (j, D, items) ∈ propL ∧ classRow j = (D, items) := by
      intro j hj2 hj904
      have hjmem : j ∈ propL.map (·.1) := by rw [hkeys]; exact List.mem_range'_1.2 ⟨hj2, by omega⟩
      obtain ⟨⟨jg, D, items⟩, hm, hjg⟩ := List.mem_map.1 hjmem
      dsimp only at hjg
      subst hjg
      refine ⟨D, items, hm, ?_⟩
      unfold classRow
      rw [find_eq_of_mem_nodup (·.1) propL (jg, D, items) hm hnd]
      simp
    refine ⟨hbLen, hbAnti, hbPos, hresLen, hresPos, hkeys, ?_, ?_, ?_, ?_⟩
    · intro j hj2 hj904
      obtain ⟨D, items, hm, hcr⟩ := hclass j hj2 hj904
      obtain ⟨h1, h2, _⟩ := hprop j D items hm
      rw [hcr]; exact ⟨h1, h2⟩
    · intro j hj2 hj903 e he
      obtain ⟨D, items, hm, hcr⟩ := hclass j hj2 (by omega)
      rw [hcr] at he
      exact ((hprop j D items hm).2.2.2 hj903).2.1 e he
    · intro j hj2 hj342
      obtain ⟨D, items, hm, hcr⟩ := hclass j hj2 (by omega)
      rw [hcr]
      exact ((hprop j D items hm).2.2.2 (by omega)).2.2 hj342
    · intro e he
      obtain ⟨D, items, hm, hcr⟩ := hclass 904 (by omega) le_rfl
      rw [hcr] at he
      exact (hprop 904 D items hm).2.2.1 rfl e he

lemma dNumOfItems_zero_of_not_mem_two :
    ∀ l : List (Nat × Nat × Nat × Nat), (∀ e ∈ l, e.1 ≠ 2) → dNumOfItems l = 0
  | [], _ => rfl
  | e :: l, h => by
    have hne : e.1 ≠ 2 := h e (by simp)
    have hb : Nat.beq e.1 2 = false := nat_beq_false hne
    simp [dNumOfItems, hb, dNumOfItems_zero_of_not_mem_two l (fun e' he' => h e' (by simp [he']))]

lemma lookup_two_eq_dNum_aux (D : Nat) (hD : 0 < D) :
    ∀ l : List (Nat × Nat × Nat × Nat),
    (l.map (·.1)).Nodup →
    (∀ e ∈ l, 0 < e.2.2.1 ∧ e.2.1 * D = e.2.2.2 * e.2.2.1) →
    lookup l 2 = (dNumOfItems l : ℝ) / D
  | [], _, _ => by simp [lookup, dNumOfItems]
  | e :: l, hnd, hall => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have he := hall e (by simp)
    have ih := lookup_two_eq_dNum_aux D hD l hnd.2 (fun e' he' => hall e' (by simp [he']))
    have hshare : q (e.2.1, e.2.2.1) = (e.2.2.2 : ℝ) / D := by
      unfold q
      rw [div_eq_div_iff (by exact_mod_cast he.1.ne') (by exact_mod_cast hD.ne')]
      exact_mod_cast he.2
    by_cases he2 : e.1 = 2
    · have hnot : ∀ e' ∈ l, e'.1 ≠ 2 := fun e' he' h2 =>
        hnd.1 (he2 ▸ h2 ▸ List.mem_map_of_mem he')
      have hd0 := dNumOfItems_zero_of_not_mem_two l hnot
      have hb : Nat.beq e.1 2 = true := nat_beq_true he2
      have hlook : lookup (e :: l) 2 = q (e.2.1, e.2.2.1) := by
        simp [lookup, he2]
      rw [hlook, hshare]
      simp [dNumOfItems, hb]
    · have hb : Nat.beq e.1 2 = false := nat_beq_false he2
      have hlook : lookup (e :: l) 2 = lookup l 2 := by
        simp [lookup, he2]
      rw [hlook, ih]
      simp [dNumOfItems, hb]

lemma rowOK_parts {D : Nat} {l : List (Nat × Nat × Nat × Nat)} (h : rowOK (D, l) = true) :
    0 < D ∧ (l.map (·.1)).Nodup ∧ (l.map (·.2.2.2)).sum = D ∧
    (∀ e ∈ l, 0 < e.2.2.1 ∧ e.2.1 * D = e.2.2.2 * e.2.2.1) := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.2, h.1.2, fun e he => by simpa using h.1.1.2 e he⟩

lemma dNum_le_sum (l : List (Nat × Nat × Nat × Nat)) : dNumOfItems l ≤ (l.map (·.2.2.2)).sum := by
  induction l with
  | nil => simp [dNumOfItems]
  | cons e l ih =>
    simp only [dNumOfItems, List.map_cons, List.sum_cons]
    cases Nat.beq e.1 2 <;> dsimp only <;> omega

lemma M_eq_add_dNum : ∀ l : List (Nat × Nat × Nat × Nat),
    (l.map (·.1)).Nodup → (∀ e ∈ l, e.1 = 1 ∨ e.1 = 2) →
    (l.map (fun e => e.1 * e.2.2.2)).sum = (l.map (·.2.2.2)).sum + dNumOfItems l
  | [], _, _ => by simp [dNumOfItems]
  | e :: l, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have he := h e (by simp)
    have ih := M_eq_add_dNum l hnd.2 (fun e' he' => h e' (by simp [he']))
    rcases he with h1 | h2
    · have hb : Nat.beq e.1 2 = false := nat_beq_false (by omega)
      have hdcons : dNumOfItems (e :: l) = dNumOfItems l := by simp [dNumOfItems, hb]
      simp only [List.map_cons, List.sum_cons, hdcons, h1, Nat.one_mul, ih]
      omega
    · have hb : Nat.beq e.1 2 = true := nat_beq_true h2
      have hdcons : dNumOfItems (e :: l) = e.2.2.2 := by simp [dNumOfItems, hb]
      have hnot : ∀ e' ∈ l, e'.1 ≠ 2 := fun e' he' h2' =>
        hnd.1 (h2 ▸ h2' ▸ List.mem_map_of_mem he')
      have hd0 := dNumOfItems_zero_of_not_mem_two l hnot
      rw [hd0] at ih
      simp only [List.map_cons, List.sum_cons, hdcons, h2, ih]
      omega

lemma large_row_PQ_sum (t w : ℝ) (l : List (Nat × Nat × Nat × Nat))
    (hnd : (l.map (·.1)).Nodup) (hsub : ∀ e ∈ l, e.1 = 1 ∨ e.1 = 2) (ub : ℝ) :
    (l.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (e.1 * ub))).sum =
      (((l.map (·.2.2.2)).sum : Nat) - (dNumOfItems l : ℝ)) * chargeOf t w ub +
      (dNumOfItems l : ℝ) * chargeOf t w (2 * ub) := by
  induction l with
  | nil => simp [dNumOfItems]
  | cons e l ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have he := hsub e (by simp)
    have ih' := ih hnd.2 (fun e' he' => hsub e' (by simp [he']))
    rcases he with h1 | h2
    · have hb : Nat.beq e.1 2 = false := nat_beq_false (by omega)
      have hdcons : dNumOfItems (e :: l) = dNumOfItems l := by simp [dNumOfItems, hb]
      simp only [List.map_cons, List.sum_cons, hdcons, h1, Nat.cast_one, one_mul, Nat.cast_add]
      rw [ih']; ring
    · have hb : Nat.beq e.1 2 = true := nat_beq_true h2
      have hdcons : dNumOfItems (e :: l) = e.2.2.2 := by simp [dNumOfItems, hb]
      have hnot : ∀ e' ∈ l, e'.1 ≠ 2 := fun e' he' h2' =>
        hnd.1 (h2 ▸ h2' ▸ List.mem_map_of_mem he')
      have hd0 := dNumOfItems_zero_of_not_mem_two l hnot
      rw [hd0] at ih'
      simp only [List.map_cons, List.sum_cons, hdcons, h2, Nat.cast_ofNat, Nat.cast_add]
      rw [ih']; ring

theorem zL_eq_classSum (hinfo : AllRowsInfo) (t w : ℝ) {j : Nat} (hj2 : 2 ≤ j) (hj342 : j ≤ 342) :
    tbl.zL t w j =
      (((classRow j).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (e.1 * tbl.ub j))).sum) /
        (((classRow j).2.foldl (fun acc e => acc + e.1 * e.2.2.2) 0 : Nat) : ℝ) := by
  have hrok := (hinfo.rowOKAll j hj2 (by omega)).1
  obtain ⟨hD, hnd, hsumD, hall⟩ := rowOK_parts hrok
  obtain ⟨hsub, _⟩ := hinfo.largeSub j hj2 hj342
  set M := (classRow j).2.foldl (fun acc e => acc + e.1 * e.2.2.2) 0
  have hM : M = ((classRow j).2.map (·.2.2.2)).sum + dNumOfItems (classRow j).2 := by
    dsimp only [M]; rw [foldl_add_nat]; simpa using M_eq_add_dNum _ hnd hsub
  have hd_eq : tbl.d j = (dNumOfItems (classRow j).2 : ℝ) / (classRow j).1 := by
    change (if 2 ≤ j ∧ j ≤ 342 then lookup (classRow j).2 2 else 1) = _
    rw [ite_eq_left ⟨hj2, hj342⟩]
    exact lookup_two_eq_dNum_aux (classRow j).1 hD (classRow j).2 hnd hall
  have hM_real : (M : ℝ) = (classRow j).1 * (1 + tbl.d j) := by
    rw [hM, Nat.cast_add, hsumD, hd_eq]
    have hD0 : ((classRow j).1 : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    field_simp
  have h1d : 1 - tbl.d j =
      (((classRow j).1 : ℝ) - (dNumOfItems (classRow j).2 : ℝ)) / (classRow j).1 := by
    rw [hd_eq]
    have hD0 : ((classRow j).1 : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    field_simp
  have hnum : (((classRow j).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (e.1 * tbl.ub j))).sum) =
      (classRow j).1 * ((1 - tbl.d j) * tbl.r1 t w j + tbl.d j * tbl.r2 t w j) := by
    rw [large_row_PQ_sum t w (classRow j).2 hnd hsub (tbl.ub j), hsumD, h1d, hd_eq]
    have hD0 : ((classRow j).1 : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    unfold Table.r1 Table.r2
    field_simp
  unfold Table.zL
  rw [hnum, hM_real]
  have hD0 : ((classRow j).1 : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hdpos : 0 < 1 + tbl.d j := by have := tbl_WF.d_pos j; linarith
  field_simp

theorem zS_eq_classSum (hinfo : AllRowsInfo) (t w : ℝ) {j : Nat} (hj343 : 343 ≤ j) (hj903 : j ≤ 903) :
    tbl.zS t w j =
      (((classRow j).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (e.1 * tbl.ub j))).sum) /
        (((classRow j).2.foldl (fun acc e => acc + e.1 * e.2.2.2) 0 : Nat) : ℝ) := by
  have hrok := (hinfo.rowOKAll j (by omega) (by omega)).1
  obtain ⟨hD, hnd, _hsumD, _hall⟩ := rowOK_parts hrok
  have hnum : ∑ i ∈ tbl.stypes j, tbl.salpha j i * tbl.rS t w j i =
      (((classRow j).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (e.1 * tbl.ub j))).sum) / (classRow j).1 := by
    show ∑ i ∈ ((classRow j).2.map (·.1)).toFinset, lookup (classRow j).2 i * tbl.rS t w j i = _
    simp_rw [mul_comm (lookup _ _)]
    rw [sum_lookup_mul (fun i => tbl.rS t w j i) _ hnd]
    have hmap : ∀ l : List (Nat × Nat × Nat × Nat), (∀ e ∈ l, e ∈ (classRow j).2) →
        (l.map (fun e => tbl.rS t w j e.1 * q (e.2.1, e.2.2.1))).sum =
          (l.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (e.1 * tbl.ub j))).sum / (classRow j).1 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons, ih (fun e he => hl e (by simp [he]))]
        rw [row_share hrok (hl a (by simp))]
        unfold Table.rS
        simp only [List.map_cons, List.sum_cons]
        ring
    exact hmap _ (fun _ h => h)

  have hden : ∑ i ∈ tbl.stypes j, (i : ℝ) * tbl.salpha j i =
      (((classRow j).2.foldl (fun acc e => acc + e.1 * e.2.2.2) 0 : Nat) : ℝ) / (classRow j).1 := by
    show ∑ i ∈ (((classRow j).2.map (·.1)).toFinset : Finset ℕ), (i : ℝ) * lookup (classRow j).2 i = _
    rw [sum_lookup_mul (fun i : ℕ => (i : ℝ)) _ hnd, foldl_add_nat]
    have hmap : ∀ l : List (Nat × Nat × Nat × Nat), (∀ e ∈ l, e ∈ (classRow j).2) →
        (l.map (fun e => (e.1 : ℝ) * q (e.2.1, e.2.2.1))).sum =
          (((l.map (fun e => e.1 * e.2.2.2)).sum : ℕ) : ℝ) / (classRow j).1 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons, ih (fun e he => hl e (by simp [he]))]
        rw [row_share hrok (hl a (by simp))]
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
        ring
    have hm := hmap (classRow j).2 (fun _ h => h)
    simpa [Nat.zero_add] using hm
  unfold Table.zS
  rw [hnum, hden]
  have hD0 : ((classRow j).1 : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [div_div_div_cancel_right₀ hD0]

theorem tinySum_eq_classSum (hinfo : AllRowsInfo) (t w : ℝ) :
    ∑ i ∈ tbl.ttypes, tbl.talpha i * tbl.rT t w i =
      (((classRow 904).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (tbl.T e.1))).sum) / (classRow 904).1 := by
  have hrok := (hinfo.rowOKAll 904 (by omega) le_rfl).1
  obtain ⟨hD, hnd, -, -⟩ := rowOK_parts hrok
  show ∑ i ∈ ((classRow 904).2.map (·.1)).toFinset, lookup (classRow 904).2 i * tbl.rT t w i = _
  simp_rw [mul_comm (lookup _ _)]
  rw [sum_lookup_mul (fun i => tbl.rT t w i) _ hnd]
  have hmap : ∀ l : List (Nat × Nat × Nat × Nat), (∀ e ∈ l, e ∈ (classRow 904).2) →
      (l.map (fun e => tbl.rT t w e.1 * q (e.2.1, e.2.2.1))).sum =
        (l.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (tbl.T e.1))).sum / (classRow 904).1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih (fun e he => hl e (by simp [he]))]
      rw [row_share hrok (hl a (by simp))]
      unfold Table.rT
      simp only [List.map_cons, List.sum_cons]
      ring
  exact hmap _ (fun _ h => h)

/-! ## Section 3B: Blocked SweepInv & PQ Charge Soundness -/

def flatCls (blocks : List (Nat × List ClassSt)) : List ClassSt :=
  blocks.flatMap (·.2)

def sameClsMeta (c₁ c₂ : ClassSt) : Prop :=
  c₁.j = c₂.j ∧ c₁.bjn = c₂.bjn ∧ c₁.bjd = c₂.bjd ∧
  c₁.ubn = c₂.ubn ∧ c₁.ubd = c₂.ubd ∧ c₁.dn = c₂.dn ∧ c₁.dd = c₂.dd ∧ c₁.M = c₂.M

lemma sameClsMeta_refl (c : ClassSt) : sameClsMeta c c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma sameClsMeta_trans {a b c : ClassSt} (h1 : sameClsMeta a b) (h2 : sameClsMeta b c) :
    sameClsMeta a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
   h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2⟩

def sameSkeleton (b₁ b₂ : List (Nat × List ClassSt)) : Prop :=
  List.Forall₂ (fun p₁ p₂ => p₁.1 = p₂.1 ∧ List.Forall₂ sameClsMeta p₁.2 p₂.2) b₁ b₂

lemma sameSkeleton_refl (b : List (Nat × List ClassSt)) : sameSkeleton b b := by
  induction b with
  | nil => exact List.Forall₂.nil
  | cons p rest ih =>
    refine List.Forall₂.cons ⟨rfl, ?_⟩ ih
    clear ih
    induction p.2 with
    | nil => exact List.Forall₂.nil
    | cons c cs ih' => exact List.Forall₂.cons (sameClsMeta_refl c) ih'

lemma forall₂_mem_right {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ y ∈ l₂, ∃ x ∈ l₁, R x y
  | [], [], _, _, hy => by simp at hy
  | _ :: _, _ :: _, List.Forall₂.cons h0 hs, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy'
    · exact ⟨_, List.mem_cons_self, h0⟩
    · obtain ⟨x, hx, hrx⟩ := forall₂_mem_right hs y hy'
      exact ⟨x, List.mem_cons_of_mem _ hx, hrx⟩

lemma forall₂_append_self {α β : Type*} {R : α → β → Prop} {a₁ : List α} {b₁ : List β}
    (h1 : List.Forall₂ R a₁ b₁) {a₂ : List α} {b₂ : List β} (h2 : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h1 with
  | nil => exact h2
  | cons h0 _ ih => exact List.Forall₂.cons h0 ih

lemma forall₂_meta_trans {a b c : List ClassSt}
    (h1 : List.Forall₂ sameClsMeta a b) (h2 : List.Forall₂ sameClsMeta b c) :
    List.Forall₂ sameClsMeta a c := by
  induction h1 generalizing c with
  | nil => cases h2; exact List.Forall₂.nil
  | cons h0 _ ih =>
    cases h2 with
    | cons h0' h2' => exact List.Forall₂.cons (sameClsMeta_trans h0 h0') (ih h2')

lemma sameSkeleton_trans {a b c : List (Nat × List ClassSt)}
    (h1 : sameSkeleton a b) (h2 : sameSkeleton b c) : sameSkeleton a c := by
  induction h1 generalizing c with
  | nil => cases h2; exact List.Forall₂.nil
  | cons h0 _ ih =>
    cases h2 with
    | cons h0' h2' =>
      exact List.Forall₂.cons ⟨h0.1.trans h0'.1, forall₂_meta_trans h0.2 h0'.2⟩ (ih h2')

lemma sameSkeleton_flatCls_forall {b₁ b₂ : List (Nat × List ClassSt)}
    (h : sameSkeleton b₁ b₂) : List.Forall₂ sameClsMeta (flatCls b₁) (flatCls b₂) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons h0 _ ih => exact forall₂_append_self h0.2 ih

lemma flatCls_j_map_eq {b₁ b₂ : List (Nat × List ClassSt)} (h : sameSkeleton b₁ b₂) :
    (flatCls b₁).map (·.j) = (flatCls b₂).map (·.j) := by
  have aux : ∀ l₁ l₂, List.Forall₂ sameClsMeta l₁ l₂ → l₁.map (·.j) = l₂.map (·.j) := by
    intro l₁ l₂ hf
    induction hf with
    | nil => rfl
    | cons h0 _ ih => simp only [List.map_cons, h0.1, ih]
  exact aux _ _ (sameSkeleton_flatCls_forall h)

def BlocksSplitInv (blocks : List (Nat × List ClassSt)) : Prop :=
  ∀ pre minJ cs post, blocks = pre ++ (minJ, cs) :: post →
    cs ≠ [] ∧ (∀ c ∈ cs, minJ ≤ c.j) ∧ (∀ p ∈ post, ∀ c ∈ p.2, c.j < minJ)

lemma splitBlocksAux_flatMap : ∀ n (cur xs : List ClassSt),
    flatCls (splitBlocksAux n cur xs) = cur.reverse ++ xs
  | _, [], [] => by simp [splitBlocksAux, flatCls]
  | _, c :: cur, [] => by simp [splitBlocksAux, flatCls]
  | 0, c :: cur, c' :: rest => by
    have ih := splitBlocksAux_flatMap 29 [c'] rest
    simp only [splitBlocksAux, flatCls] at ih ⊢
    simpa [List.flatMap_cons] using ih
  | 0, [], c :: rest => by
    have ih := splitBlocksAux_flatMap 29 [c] rest
    simpa [splitBlocksAux, flatCls] using ih
  | n + 1, cur, c :: rest => by
    have ih := splitBlocksAux_flatMap n (c :: cur) rest
    simp only [splitBlocksAux, List.reverse_cons, List.append_assoc, List.singleton_append] at ih ⊢
    exact ih

lemma splitBlocksAux_splitInv : ∀ n (cur xs : List ClassSt),
    (∀ a ∈ cur, ∀ b ∈ xs, b.j < a.j) →
    (match cur with | [] => True | h :: _ => ∀ a ∈ cur, h.j ≤ a.j) →
    ((cur.reverse ++ xs).map (·.j)).Pairwise (· > ·) →
    BlocksSplitInv (splitBlocksAux n cur xs)
  | _, [], [], _, _, _ => by
    intro pre minJ cs post heq
    simp only [splitBlocksAux] at heq
    have := congrArg List.length heq
    simp at this
  | _, c :: cur, [], _, hcur, _ => by
    intro pre minJ cs post heq
    simp only [splitBlocksAux] at heq
    rcases pre with _ | ⟨a, pre'⟩
    · simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      refine ⟨by simp, fun x hx => ?_, fun p hp => by simp at hp⟩
      rw [List.mem_reverse] at hx
      exact hcur x hx
    · simp only [List.cons_append, List.cons.injEq] at heq
      cases pre' <;> simp at heq
  | 0, c :: cur, c' :: rest, hlt, hcur, hp => by
    have hp' : ((c' :: rest).map (·.j)).Pairwise (· > ·) := by
      rw [List.map_append, List.pairwise_append] at hp
      exact hp.2.1
    have hp'' : ∀ y ∈ rest.map (·.j), c'.j > y := by
      have h0 := hp'
      rw [List.map_cons, List.pairwise_cons] at h0
      exact h0.1
    have hrest_lt : ∀ a ∈ [c'], ∀ b ∈ rest, b.j < a.j := by
      intro a ha b hb
      simp only [List.mem_singleton] at ha; subst ha
      exact hp'' b.j (List.mem_map_of_mem hb)
    have ih := splitBlocksAux_splitInv 29 [c'] rest hrest_lt (fun a ha => by simp at ha; subst ha; exact le_rfl) (by simpa using hp')
    intro pre minJ cs post heq
    simp only [splitBlocksAux] at heq
    rcases pre with _ | ⟨a, pre'⟩
    · simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      refine ⟨by simp, fun x hx => hcur x (List.mem_reverse.1 hx), fun p hp_mem x hx => ?_⟩
      have hx' : x ∈ flatCls (splitBlocksAux 29 [c'] rest) := List.mem_flatMap.2 ⟨p, hp_mem, hx⟩
      rw [splitBlocksAux_flatMap] at hx'
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hx'
      exact hlt c (by simp) x hx'
    · simp only [List.cons_append, List.cons.injEq] at heq
      exact ih pre' minJ cs post heq.2
  | 0, [], c :: rest, _, _, hp => by
    have hrest_lt : ∀ a ∈ [c], ∀ b ∈ rest, b.j < a.j := by
      simp only [List.reverse_nil, List.nil_append, List.map_cons, List.pairwise_cons] at hp
      intro a ha b hb
      simp only [List.mem_singleton] at ha; subst ha
      exact hp.1 b.j (List.mem_map_of_mem hb)
    have ih := splitBlocksAux_splitInv 29 [c] rest hrest_lt (fun a ha => by simp at ha; subst ha; exact le_rfl)
      (by simp only [List.reverse_nil, List.nil_append] at hp; simpa using hp)
    simpa [splitBlocksAux] using ih
  | n + 1, cur, c :: rest, hlt, hcur, hp => by
    have hp_rest : (rest.map (·.j)).Pairwise (· > ·) := by
      have hp1 := hp
      rw [List.map_append, List.pairwise_append] at hp1
      have hp2 := hp1.2.1
      rw [List.map_cons, List.pairwise_cons] at hp2
      exact hp2.2
    have hc_lt_cur : ∀ a ∈ cur, c.j < a.j := fun a ha => hlt a ha c (by simp)
    have hrest_lt_c : ∀ b ∈ rest, b.j < c.j := by
      rw [List.map_append, List.pairwise_append] at hp
      have hp2 := hp.2.1
      rw [List.map_cons, List.pairwise_cons] at hp2
      intro b hb; exact hp2.1 b.j (List.mem_map_of_mem hb)
    have hlt' : ∀ a ∈ c :: cur, ∀ b ∈ rest, b.j < a.j := by
      intro a ha b hb
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact hrest_lt_c b hb
      · exact hlt a ha' b (by simp [hb])
    have hcur' : ∀ a ∈ c :: cur, c.j ≤ a.j := by
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact le_rfl
      · exact Nat.le_of_lt (hc_lt_cur a ha')
    have hp' : (((c :: cur).reverse ++ rest).map (·.j)).Pairwise (· > ·) := by
      simpa [List.reverse_cons, List.append_assoc] using hp
    simpa [splitBlocksAux] using splitBlocksAux_splitInv n (c :: cur) rest hlt' hcur' hp'

lemma sameSkeleton_blocksSplitInv_aux : ∀ {b₁ b₂ : List (Nat × List ClassSt)},
    sameSkeleton b₁ b₂ → BlocksSplitInv b₁ → BlocksSplitInv b₂
  | [], [], _, _ => fun pre _ _ _ heq => by cases pre <;> simp at heq
  | (m₁, cs₁) :: r₁, (m₂, cs₂) :: r₂, List.Forall₂.cons ⟨hm, hcs⟩ hs, hb => by
    intro pre₂ minJ cs' post₂ heq
    rcases pre₂ with _ | ⟨p0, pre₂'⟩
    · simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      have hs1 := hb [] m₁ cs₁ r₁ rfl
      dsimp only at hm
      refine ⟨?_, fun c hc => ?_, fun p hp c hc => ?_⟩
      · intro hnil; rw [hnil] at hcs; cases hcs; exact hs1.1 rfl
      · obtain ⟨c₁, hc₁, hcmeta⟩ := forall₂_mem_right hcs c hc
        rw [← hcmeta.1, ← hm]; exact hs1.2.1 c₁ hc₁
      · obtain ⟨p₁, hp₁, hpm⟩ := forall₂_mem_right hs p hp
        obtain ⟨c₁, hc₁, hcmeta⟩ := forall₂_mem_right hpm.2 c hc
        rw [← hcmeta.1, ← hm]; exact hs1.2.2 p₁ hp₁ c₁ hc₁
    · simp only [List.cons_append, List.cons.injEq] at heq
      have hb' : BlocksSplitInv r₁ := fun pre m cs post h =>
        hb ((m₁, cs₁) :: pre) m cs post (by simp [h])
      exact sameSkeleton_blocksSplitInv_aux hs hb' pre₂' minJ cs' post₂ heq.2

lemma sameSkeleton_blocksSplitInv {b₁ b₂ : List (Nat × List ClassSt)}
    (hs : sameSkeleton b₁ b₂) (hb : BlocksSplitInv b₁) : BlocksSplitInv b₂ :=
  sameSkeleton_blocksSplitInv_aux hs hb

def evSum (j : Nat) (isSub : Bool) : List EvItem → Nat
  | [] => 0
  | ev :: rest => (if Nat.beq ev.j j && Bool.beq ev.isSub isSub then ev.s else 0) + evSum j isSub rest

lemma evSum_append (j : Nat) (isSub : Bool) : ∀ a b : List EvItem,
    evSum j isSub (a ++ b) = evSum j isSub a + evSum j isSub b
  | [], _ => by simp [evSum]
  | ev :: a, b => by
    simp only [List.cons_append, evSum, evSum_append j isSub a b]
    omega

lemma evSum_perm (j : Nat) (isSub : Bool) {a b : List EvItem} (h : a.Perm b) :
    evSum j isSub a = evSum j isSub b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [evSum, ih]
  | swap x y l => simp only [evSum]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma evSum_eq_zero_of_forall (j : Nat) (isSub : Bool) : ∀ l : List EvItem,
    (∀ ev ∈ l, ev.j ≠ j) → evSum j isSub l = 0
  | [], _ => rfl
  | ev :: l, h => by
    have hne := nat_beq_false (h ev (by simp))
    simp [evSum, hne, evSum_eq_zero_of_forall j isSub l (fun ev' hev' => h ev' (by simp [hev']))]

def initClassValid (c : ClassSt) : Prop :=
  2 ≤ c.j ∧ c.j ≤ 903 ∧
  (c.bjn, c.bjd) = bL.getD c.j (0, 1) ∧
  (c.ubn, c.ubd) = bL.getD (c.j - 1) (0, 1) ∧
  c.M = (classRow c.j).2.foldl (fun acc e => acc + e.1 * e.2.2.2) 0 ∧
  0 < c.M ∧
  (c.j ≤ 342 → c.dd = (classRow c.j).1 ∧ c.dn = dNumOfItems (classRow c.j).2 ∧
    0 < c.dd ∧ c.dn ≤ c.dd) ∧
  (342 < c.j → c.dn = 0 ∧ c.dd = 1)

def initTinyValid (c : ClassSt) : Prop :=
  c.j = 904 ∧ c.M = (classRow 904).1 ∧ 0 < c.M

def SweepInv (st : SweepState) (done todo : List EvItem) : Prop :=
  sameSkeleton initSweepState.blocks st.blocks ∧
  sameClsMeta initSweepState.tiny st.tiny ∧
  (done ++ todo).Perm (canonEvs.map (·.1)) ∧
  bpsNondecr todo = true ∧
  (∀ e ∈ done ++ todo, 0 < e.bpd ∧ e.bpn ≤ e.bpd) ∧
  (∀ c ∈ flatCls st.blocks,
    c.P = evSum c.j true (canonEvs.map (·.1)) + evSum c.j false done ∧
    c.Q + evSum c.j true done =
      evSum c.j true (canonEvs.map (·.1)) + evSum c.j false (canonEvs.map (·.1))) ∧
  st.tiny.P = evSum 904 true (canonEvs.map (·.1)) + evSum 904 false done ∧
  st.tiny.Q + evSum 904 true done =
    evSum 904 true (canonEvs.map (·.1)) + evSum 904 false (canonEvs.map (·.1))

lemma mkVolEv_j (j : Nat) (vol : Nat × Nat) (s : Nat) : (mkVolEv j vol s).j = j := by
  unfold mkVolEv; cases Nat.blt vol.2 (2 * vol.1) <;> simp

lemma mkVolEv_s (j : Nat) (vol : Nat × Nat) (s : Nat) : (mkVolEv j vol s).s = s := by
  unfold mkVolEv; cases Nat.blt vol.2 (2 * vol.1) <;> simp

lemma mkVolEv_isSub (j : Nat) (vol : Nat × Nat) (s : Nat) :
    (mkVolEv j vol s).isSub = !(Nat.blt vol.2 (2 * vol.1)) := by
  unfold mkVolEv; cases Nat.blt vol.2 (2 * vol.1) <;> simp

lemma mkVolEv_bp (j : Nat) (vol : Nat × Nat) (s : Nat) :
    (mkVolEv j vol s).bpn = (if Nat.blt vol.2 (2 * vol.1) then vol.2 - vol.1 else vol.1) ∧
    (mkVolEv j vol s).bpd = vol.2 := by
  unfold mkVolEv; cases Nat.blt vol.2 (2 * vol.1) <;> simp

def rowVol (j : Nat) (bp : Nat × Nat) (e : Nat × Nat × Nat × Nat) : Nat × Nat :=
  if Nat.beq j 904 then resL.getD (e.1 - 1) (0, 1) else (e.1 * bp.1, bp.2)

lemma rowEvsAux_perm (j : Nat) (bp : Nat × Nat) : ∀ idx items acc,
    ((rowEvsAux j bp idx items acc).map (·.1)).Perm
      (items.map (fun e => mkVolEv j (rowVol j bp e) e.2.2.2) ++ acc.map (·.1))
  | _, [], _ => by simp [rowEvsAux]
  | idx, e :: rest, acc => by
    have hvol : (match Nat.beq j 904 with
        | true => resL.getD (e.1 - 1) (0, 1)
        | false => (e.1 * bp.1, bp.2)) = rowVol j bp e := by
      unfold rowVol; cases Nat.beq j 904 <;> rfl
    have ih := rowEvsAux_perm j bp (idx + 1) rest
      ((mkVolEv j (rowVol j bp e) e.2.2.2, j, idx) :: acc)
    simp only [rowEvsAux, hvol, List.map_cons] at ih ⊢
    exact ih.trans List.perm_middle

lemma canonEvsAux_perm : ∀ (bRest : List (Nat × Nat)) (bPrev : Nat × Nat) (j0 : Nat)
    (pRest : List (Nat × Nat × List (Nat × Nat × Nat × Nat))) (evAcc : List (EvItem × Nat × Nat)),
    checkAllRowsAux bPrev j0 pRest bRest = true →
    2 ≤ j0 → j0 + bRest.length = 904 →
    bPrev = bL.getD (j0 - 1) (0, 1) →
    (∀ r, r < bRest.length → bRest.getD r (0, 1) = bL.getD (j0 + r) (0, 1)) →
    ((canonEvsAux bPrev evAcc pRest bRest).map (·.1)).Perm
      (evAcc.map (·.1) ++ pRest.flatMap (fun r =>
        r.2.2.map (fun e => mkVolEv r.1 (rowVol r.1 (bL.getD (r.1 - 1) (0, 1)) e) e.2.2.2)))
  | [], bPrev, j0, pRest, evAcc, haux, _hj0, hlen, _hbPrev, _hbGet => by
    have hj904 : j0 = 904 := by simp at hlen; omega
    subst hj904
    rcases pRest with _ | ⟨⟨jg, D, items⟩, _ | _⟩
    · simp [checkAllRowsAux] at haux
    · simp only [checkAllRowsAux, Bool.and_eq_true, Nat.beq_eq] at haux
      have hjg : jg = 904 := haux.1.1.1
      subst hjg
      simp only [canonEvsAux, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact (rowEvsAux_perm 904 (0, 1) 0 items evAcc).trans List.perm_append_comm
    · simp [checkAllRowsAux] at haux
  | bCurr :: bRest, bPrev, j0, pRest, evAcc, haux, hj0, hlen, hbPrev, hbGet => by
    have hj903 : j0 ≤ 903 := by simp at hlen; omega
    rcases pRest with _ | ⟨⟨jg, D, items⟩, pRest'⟩
    · simp [checkAllRowsAux] at haux
    · rw [checkAllRowsAux.eq_2, Bool.and_eq_true] at haux
      rcases haux with ⟨hcur, hnext⟩
      simp only [Bool.and_eq_true, Nat.beq_eq] at hcur
      have hjg : j0 = jg := hcur.1.1.1.1.1
      subst hjg
      have ih := canonEvsAux_perm bRest bCurr (j0 + 1) pRest'
        (rowEvsAux j0 bPrev 0 items evAcc) hnext (by omega)
        (by simp only [List.length_cons] at hlen; omega)
        (by have h := hbGet 0 (by simp); simpa using h)
        (fun r hr => by
          have h := hbGet (r + 1) (by simp [hr])
          simp only [List.getD_cons_succ] at h
          rw [h, show j0 + (r + 1) = j0 + 1 + r by omega])
      simp only [canonEvsAux]
      refine ih.trans ?_
      have hrp : ((rowEvsAux j0 bPrev 0 items evAcc).map (·.1)).Perm
          (evAcc.map (·.1) ++ items.map (fun e => mkVolEv j0 (rowVol j0 (bL.getD (j0 - 1) (0, 1)) e) e.2.2.2)) := by
        rw [← hbPrev]
        exact (rowEvsAux_perm j0 bPrev 0 items evAcc).trans List.perm_append_comm
      simpa [List.flatMap_cons, List.append_assoc] using hrp.append_right _

lemma canonEvs_perm (hinfo : AllRowsInfo) (hrows : checkAllRowsOK = true) :
    (canonEvs.map (·.1)).Perm
      (propL.flatMap (fun r =>
        r.2.2.map (fun e => mkVolEv r.1 (rowVol r.1 (bL.getD (r.1 - 1) (0, 1)) e) e.2.2.2))) := by
  have h := hrows
  unfold checkAllRowsOK at h
  simp only [Bool.and_eq_true] at h
  have haux := h.2
  rcases hbL : bL with _ | ⟨b0, _ | ⟨b1, bRest⟩⟩
  · have := hinfo.bLen; rw [hbL] at this; simp at this
  · have := hinfo.bLen; rw [hbL] at this; simp at this
  · rw [hbL] at haux
    dsimp only at haux
    have hlenRest : 2 + bRest.length = 904 := by
      have := hinfo.bLen; rw [hbL] at this; simp at this; omega
    have hperm := canonEvsAux_perm bRest b1 2 propL [] haux le_rfl hlenRest
      (by simp [hbL])
      (fun r hr => by rw [hbL, show 2 + r = r + 1 + 1 by omega]; simp [List.getD_eq_getElem?_getD])
    have hce : canonEvs = (canonEvsAux b1 [] propL bRest).reverse := by
      unfold canonEvs; rw [hbL]
    rw [hce]
    exact (List.Perm.map (fun x : EvItem × Nat × Nat => x.1) (List.reverse_perm _)).trans
      (by simpa [← hbL] using hperm)

lemma canonEvs_class_perm (hinfo : AllRowsInfo) (hrows : checkAllRowsOK = true)
    (j : Nat) (hj2 : 2 ≤ j) (hj904 : j ≤ 904) :
    ((canonEvs.map (·.1)).filter (fun ev => Nat.beq ev.j j)).Perm
      ((classRow j).2.map (fun e => mkVolEv j (rowVol j (bL.getD (j - 1) (0, 1)) e) e.2.2.2)) := by
  have hp := (canonEvs_perm hinfo hrows).filter (fun ev => Nat.beq ev.j j)
  have hnd : (propL.map (·.1)).Nodup := by rw [hinfo.propKeys]; exact List.nodup_range'
  have hjmem : j ∈ propL.map (·.1) := by rw [hinfo.propKeys]; exact List.mem_range'_1.2 ⟨hj2, by omega⟩
  obtain ⟨⟨jg, D, items⟩, hm, hjg⟩ := List.mem_map.1 hjmem
  dsimp only at hjg; subst hjg
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hm
  have hcr : classRow jg = (D, items) := by
    unfold classRow; rw [find_eq_of_mem_nodup (·.1) propL (jg, D, items) hm hnd]; simp
  rw [hcr]
  have hdisj : ∀ r ∈ pre ++ post, r.1 ≠ jg := by
    intro r hr heq
    have h1 : (propL.map (·.1)) = pre.map (·.1) ++ jg :: post.map (·.1) := by
      rw [hsplit]; simp
    rw [h1, List.nodup_append] at hnd
    rcases List.mem_append.1 hr with hrp | hrq
    · exact hnd.2.2 jg (by simp [← heq, List.mem_map_of_mem hrp]) jg (by simp) rfl
    · have := (List.nodup_cons.1 hnd.2.1).1
      exact this (heq ▸ List.mem_map_of_mem hrq)
  have hfilter_zero : ∀ l : List (Nat × Nat × List (Nat × Nat × Nat × Nat)),
      (∀ r ∈ l, r.1 ≠ jg) →
      (l.flatMap (fun r => r.2.2.map (fun e => mkVolEv r.1 (rowVol r.1 (bL.getD (r.1 - 1) (0, 1)) e) e.2.2.2))).filter
        (fun ev => Nat.beq ev.j jg) = [] := by
    intro l hl
    rw [List.filter_eq_nil_iff]
    intro ev hev
    simp only [List.mem_flatMap, List.mem_map] at hev
    obtain ⟨r, hr, e, _, rfl⟩ := hev
    rw [mkVolEv_j]
    exact by simp [hl r hr]
  have hfilter_self :
      (items.map (fun e => mkVolEv jg (rowVol jg (bL.getD (jg - 1) (0, 1)) e) e.2.2.2)).filter
        (fun ev => Nat.beq ev.j jg) =
      items.map (fun e => mkVolEv jg (rowVol jg (bL.getD (jg - 1) (0, 1)) e) e.2.2.2) := by
    rw [List.filter_eq_self]
    intro ev hev
    rw [List.mem_map] at hev
    obtain ⟨e, _, rfl⟩ := hev
    simp [mkVolEv_j]
  rw [hsplit, List.flatMap_append, List.flatMap_cons, List.filter_append, List.filter_append,
      hfilter_zero pre (fun r hr => hdisj r (by simp [hr])),
      hfilter_zero post (fun r hr => hdisj r (by simp [hr])),
      hfilter_self] at hp
  simpa using hp

lemma evSum_eq_filter (j : Nat) (isSub : Bool) : ∀ l : List EvItem,
    evSum j isSub l = evSum j isSub (l.filter (fun ev => Nat.beq ev.j j))
  | [] => rfl
  | ev :: l => by
    by_cases hj : ev.j = j
    · have hb : Nat.beq ev.j j = true := nat_beq_true hj
      simp [evSum, hb, evSum_eq_filter j isSub l]
    · have hb : Nat.beq ev.j j = false := nat_beq_false hj
      simp [evSum, hb, evSum_eq_filter j isSub l]

lemma items_evSum (j : Nat) (bp : Nat × Nat) (isSub : Bool) : ∀ items : List (Nat × Nat × Nat × Nat),
    evSum j isSub (items.map (fun e => mkVolEv j (rowVol j bp e) e.2.2.2)) =
      (items.map (fun e =>
        let vol := rowVol j bp e
        if Bool.beq (!Nat.blt vol.2 (2 * vol.1)) isSub then e.2.2.2 else 0)).sum
  | [] => rfl
  | e :: items => by
    rw [List.map_cons, evSum, List.map_cons, List.sum_cons, items_evSum j bp isSub items]
    simp [mkVolEv_j, mkVolEv_s, mkVolEv_isSub]

lemma range_desc_pairwise : ∀ s n : Nat,
    ((List.range' s n).reverse).Pairwise (· > ·)
  | s, 0 => by simp
  | s, n + 1 => by
    rw [List.range', List.reverse_cons, List.pairwise_append]
    refine ⟨range_desc_pairwise (s + 1) n, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    simp only [List.mem_reverse, List.mem_range'_1] at ha
    simp only [List.mem_singleton] at hb
    subst hb; omega

lemma sum_le_mul_sum : ∀ l : List (Nat × Nat × Nat × Nat),
    (∀ e ∈ l, 0 < e.1) → (l.map (·.2.2.2)).sum ≤ (l.map (fun e => e.1 * e.2.2.2)).sum
  | [], _ => le_rfl
  | e :: l, h => by
    have he := Nat.one_mul e.2.2.2 ▸ Nat.mul_le_mul_right e.2.2.2 (h e (by simp))
    have ih := sum_le_mul_sum l (fun e' he' => h e' (by simp [he']))
    simp only [List.map_cons, List.sum_cons]
    omega

lemma range'_add_one (s n : Nat) : List.range' s (n + 1) = List.range' s n ++ [s + n] := by
  induction n generalizing s with
  | zero => simp [List.range']
  | succ n ih =>
    conv_lhs => rw [List.range', ih (s + 1)]
    conv_rhs => rw [List.range']
    rw [List.cons_append, Nat.add_assoc, Nat.add_comm 1 n]

lemma initSweepAux_spec : ∀ (bRest : List (Nat × Nat)) (bPrev : Nat × Nat) (j0 : Nat)
    (pRest : List (Nat × Nat × List (Nat × Nat × Nat × Nat))) (acc : List ClassSt),
    checkAllRowsAux bPrev j0 pRest bRest = true →
    2 ≤ j0 → j0 + bRest.length = 904 →
    bPrev = bL.getD (j0 - 1) (0, 1) →
    (∀ r, r < bRest.length → bRest.getD r (0, 1) = bL.getD (j0 + r) (0, 1)) →
    (∀ j D items, (j, D, items) ∈ pRest → classRow j = (D, items)) →
    (acc.map (·.j)) = (List.range' 2 (j0 - 2)).reverse →
    (∀ c ∈ acc, initClassValid c ∧
      c.P = (let items := (classRow c.j).2; let bp := bL.getD (c.j - 1) (0, 1)
        (items.map (fun e => if Nat.blt bp.2 (2 * (e.1 * bp.1)) then 0 else e.2.2.2)).sum) ∧
      c.Q = ((classRow c.j).2.map (·.2.2.2)).sum) →
    ((flatCls (initSweepAux bPrev acc pRest bRest).blocks).map (·.j)) = (List.range' 2 902).reverse ∧
    BlocksSplitInv (initSweepAux bPrev acc pRest bRest).blocks ∧
    (∀ c ∈ flatCls (initSweepAux bPrev acc pRest bRest).blocks, initClassValid c ∧
      c.P = (let items := (classRow c.j).2; let bp := bL.getD (c.j - 1) (0, 1)
        (items.map (fun e => if Nat.blt bp.2 (2 * (e.1 * bp.1)) then 0 else e.2.2.2)).sum) ∧
      c.Q = ((classRow c.j).2.map (·.2.2.2)).sum) ∧
    initTinyValid (initSweepAux bPrev acc pRest bRest).tiny ∧
    (initSweepAux bPrev acc pRest bRest).tiny.P =
      ((classRow 904).2.map (fun e =>
        let vr := resL.getD (e.1 - 1) (0, 1)
        if Nat.blt vr.2 (2 * vr.1) then 0 else e.2.2.2)).sum ∧
    (initSweepAux bPrev acc pRest bRest).tiny.Q = ((classRow 904).2.map (·.2.2.2)).sum
  | [], bPrev, j0, pRest, acc, haux, _hj0, hlen, _hbPrev, _hbGet, hrowFind, haccKeys, haccVal => by
    have hj904 : j0 = 904 := by simp at hlen; omega
    subst hj904
    rcases pRest with _ | ⟨⟨jg, D, items⟩, _ | _⟩
    · simp [checkAllRowsAux] at haux
    · simp only [checkAllRowsAux, Bool.and_eq_true, Nat.beq_eq] at haux
      have hjg : jg = 904 := haux.1.1.1
      subst hjg
      have hrok := haux.1.1.2
      obtain ⟨hD, -, -, -⟩ := rowOK_parts hrok
      have hcr := hrowFind 904 D items (by simp)
      simp only [initSweepAux]
      have hflat : flatCls (splitBlocksAux 30 [] acc) = acc := by
        rw [splitBlocksAux_flatMap]; simp
      have hkeys : ((flatCls (splitBlocksAux 30 [] acc)).map (·.j)) = (List.range' 2 902).reverse := by
        rw [hflat]; exact haccKeys
      have hsplit : BlocksSplitInv (splitBlocksAux 30 [] acc) := by
        refine splitBlocksAux_splitInv 30 [] acc (fun _ h => by simp at h) trivial ?_
        simpa [haccKeys] using range_desc_pairwise 2 902
      have hpq : (mkTinySt D items).P =
            ((classRow 904).2.map (fun e =>
              let vr := resL.getD (e.1 - 1) (0, 1)
              if Nat.blt vr.2 (2 * vr.1) then 0 else e.2.2.2)).sum ∧
          (mkTinySt D items).Q = ((classRow 904).2.map (·.2.2.2)).sum := by
        unfold mkTinySt
        rw [foldl_pq_tiny items 0 0, hcr]
        simp
      refine ⟨hkeys, hsplit, ?_, ?_, hpq.1, hpq.2⟩
      · rw [hflat]; exact haccVal
      · exact ⟨rfl, by rw [hcr]; rfl, hD⟩
    · simp [checkAllRowsAux] at haux
  | bCurr :: bRest, bPrev, j0, pRest, acc, haux, hj0, hlen, hbPrev, hbGet, hrowFind, haccKeys, haccVal => by
    have hj903 : j0 ≤ 903 := by simp at hlen; omega
    rcases pRest with _ | ⟨⟨jg, D, items⟩, pRest'⟩
    · simp [checkAllRowsAux] at haux
    · rw [checkAllRowsAux.eq_2, Bool.and_eq_true] at haux
      rcases haux with ⟨hcur, hnext⟩
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.all_eq_true,
        Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcur
      rcases hcur with ⟨⟨⟨⟨⟨hjg, _⟩, hrok⟩, hne⟩, heitems⟩, hlarge⟩
      subst hjg
      have hcr := hrowFind j0 D items (by simp)
      obtain ⟨hD, _hnd, hsumD, _hall⟩ := rowOK_parts hrok
      set cNew := mkClassSt j0 bCurr bPrev D items
      have hcNew_j : cNew.j = j0 := rfl
      have hcNew_valid : initClassValid cNew := by
        refine ⟨hj0, hj903, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have h := hbGet 0 (by simp); simpa [cNew, mkClassSt] using h
        · rw [hcNew_j, ← hbPrev]; rfl
        · dsimp only [cNew, mkClassSt]; rw [hcr]
        · dsimp only [cNew, mkClassSt]
          rw [foldl_add_nat]
          have hpos_sum : (items.map (·.2.2.2)).sum ≤ (items.map (fun e => e.1 * e.2.2.2)).sum :=
            sum_le_mul_sum items (fun e he => Nat.ble_eq.mp (heitems e he).1)
          omega
        · intro h342
          have hb342 : Nat.ble j0 342 = true := Nat.ble_eq.mpr (by rw [hcNew_j] at h342; exact h342)
          dsimp only [cNew, mkClassSt]
          rw [hb342, hcr]; dsimp only
          exact ⟨rfl, rfl, hD, by rw [← hsumD]; exact dNum_le_sum items⟩
        · intro hgt
          have hb342 : Nat.ble j0 342 = false := by
            cases hb : Nat.ble j0 342
            · rfl
            · have := Nat.ble_eq.mp hb; rw [hcNew_j] at hgt; omega
          dsimp only [cNew, mkClassSt]
          simp [hb342]
      have haccKeys' : ((cNew :: acc).map (·.j)) = (List.range' 2 (j0 + 1 - 2)).reverse := by
        rw [List.map_cons, hcNew_j, haccKeys]
        have heq : j0 + 1 - 2 = (j0 - 2) + 1 := by omega
        rw [heq, range'_add_one, List.reverse_append]
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
        have : 2 + (j0 - 2) = j0 := by omega
        rw [this]
      have hcNew_pq :
          cNew.P = (let items' := (classRow cNew.j).2; let bp := bL.getD (cNew.j - 1) (0, 1)
            (items'.map (fun e => if Nat.blt bp.2 (2 * (e.1 * bp.1)) then 0 else e.2.2.2)).sum) ∧
          cNew.Q = ((classRow cNew.j).2.map (·.2.2.2)).sum := by
        rw [hcNew_j, hcr, ← hbPrev]
        dsimp only [cNew, mkClassSt]
        rw [foldl_pq_step bPrev items 0 0]
        simp
      have haccVal' : ∀ c ∈ cNew :: acc, initClassValid c ∧
          c.P = (let items := (classRow c.j).2; let bp := bL.getD (c.j - 1) (0, 1)
            (items.map (fun e => if Nat.blt bp.2 (2 * (e.1 * bp.1)) then 0 else e.2.2.2)).sum) ∧
          c.Q = ((classRow c.j).2.map (·.2.2.2)).sum := by
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc'
        · exact ⟨hcNew_valid, hcNew_pq⟩
        · exact haccVal c hc'
      have ih := initSweepAux_spec bRest bCurr (j0 + 1) pRest' (cNew :: acc) hnext (by omega)
        (by simp only [List.length_cons] at hlen; omega)
        (by have h := hbGet 0 (by simp); simpa using h)
        (fun r hr => by
          have h := hbGet (r + 1) (by simp [hr])
          simp only [List.getD_cons_succ] at h
          rw [h, show j0 + (r + 1) = j0 + 1 + r by omega])
        (fun j D' items' hm => hrowFind j D' items' (by simp [hm]))
        haccKeys' haccVal'
      simpa [initSweepAux] using ih

lemma sum_bool_split_PQ {α : Type*} (p : α → Bool) (f : α → Nat) : ∀ l : List α,
    (l.map (fun e => if Bool.beq (!p e) true then f e else 0)).sum +
    (l.map (fun e => if Bool.beq (!p e) false then f e else 0)).sum = (l.map f).sum
  | [] => rfl
  | e :: l => by
    simp only [List.map_cons, List.sum_cons]
    have ih := sum_bool_split_PQ p f l
    cases hp : p e
    · simp only [hp, Bool.not_false] at *; change (f e + _) + (0 + _) = f e + _; omega
    · simp only [hp, Bool.not_true] at *; change (0 + _) + (f e + _) = f e + _; omega

lemma sum_bool_true_eq {α : Type*} (p : α → Bool) (f : α → Nat) : ∀ l : List α,
    (l.map (fun e => if p e then 0 else f e)).sum =
    (l.map (fun e => if Bool.beq (!p e) true then f e else 0)).sum
  | [] => rfl
  | e :: l => by
    simp only [List.map_cons, List.sum_cons, sum_bool_true_eq p f l]
    cases p e <;> simp [Bool.beq]

theorem initSweepState_spec (hrows : checkAllRowsOK = true) :
    ((flatCls initSweepState.blocks).map (·.j)) = (List.range' 2 902).reverse ∧
    BlocksSplitInv initSweepState.blocks ∧
    (∀ c ∈ flatCls initSweepState.blocks, initClassValid c ∧
      c.P = evSum c.j true (canonEvs.map (·.1)) ∧
      c.Q = evSum c.j true (canonEvs.map (·.1)) + evSum c.j false (canonEvs.map (·.1))) ∧
    initTinyValid initSweepState.tiny ∧
    initSweepState.tiny.P = evSum 904 true (canonEvs.map (·.1)) ∧
    initSweepState.tiny.Q = evSum 904 true (canonEvs.map (·.1)) + evSum 904 false (canonEvs.map (·.1)) := by
  have hinfo := checkAllRowsOK_spec hrows
  have h := hrows
  unfold checkAllRowsOK at h
  simp only [Bool.and_eq_true] at h
  have haux := h.2
  rcases hbL : bL with _ | ⟨b0, _ | ⟨b1, bRest⟩⟩
  · have := hinfo.bLen; rw [hbL] at this; simp at this
  · have := hinfo.bLen; rw [hbL] at this; simp at this
  · rw [hbL] at haux
    dsimp only at haux
    have hlenRest : 2 + bRest.length = 904 := by
      have := hinfo.bLen; rw [hbL] at this; simp at this; omega
    have hnd : (propL.map (·.1)).Nodup := by rw [hinfo.propKeys]; exact List.nodup_range'
    have hrowFind : ∀ j D items, (j, D, items) ∈ propL → classRow j = (D, items) := by
      intro j D items hm
      unfold classRow
      rw [find_eq_of_mem_nodup (·.1) propL (j, D, items) hm hnd]
      simp
    have hspec := initSweepAux_spec bRest b1 2 propL [] haux le_rfl hlenRest
      (by simp [hbL])
      (fun r hr => by rw [hbL, show 2 + r = r + 1 + 1 by omega]; simp [List.getD_eq_getElem?_getD])
      hrowFind (by simp) (fun _ h => by simp at h)
    have hinit : initSweepState = initSweepAux b1 [] propL bRest := by
      unfold initSweepState; rw [hbL]
    rw [hinit]
    have hperm_j : ∀ j, 2 ≤ j → j ≤ 904 → ∀ isSub,
        evSum j isSub (canonEvs.map (·.1)) =
        ((classRow j).2.map (fun e =>
          let vol := rowVol j (bL.getD (j - 1) (0, 1)) e
          if Bool.beq (!Nat.blt vol.2 (2 * vol.1)) isSub then e.2.2.2 else 0)).sum := by
      intro j hj2 hj904 isSub
      rw [evSum_eq_filter j isSub (canonEvs.map (·.1)),
          evSum_perm j isSub (canonEvs_class_perm hinfo hrows j hj2 hj904),
          items_evSum j (bL.getD (j - 1) (0, 1)) isSub (classRow j).2]
    refine ⟨hspec.1, hspec.2.1, fun c hc => ?_, hspec.2.2.2.1, ?_, ?_⟩
    · obtain ⟨hcv, hcP, hcQ⟩ := hspec.2.2.1 c hc
      have hjge : 2 ≤ c.j := hcv.1
      have hjle : c.j ≤ 903 := hcv.2.1
      have hjne : Nat.beq c.j 904 = false := nat_beq_false (by omega)
      have hrw : ∀ isSub,
          ((classRow c.j).2.map (fun e =>
            let vol := rowVol c.j (bL.getD (c.j - 1) (0, 1)) e
            if Bool.beq (!Nat.blt vol.2 (2 * vol.1)) isSub then e.2.2.2 else 0)).sum =
          ((classRow c.j).2.map (fun e =>
            let bp := bL.getD (c.j - 1) (0, 1)
            if Bool.beq (!Nat.blt bp.2 (2 * (e.1 * bp.1))) isSub then e.2.2.2 else 0)).sum := by
        intro isSub; simp [rowVol, hjne]
      refine ⟨hcv, ?_, ?_⟩
      · rw [hperm_j c.j hjge (by omega) true, hrw true, hcP]
        exact sum_bool_true_eq (fun (e : Nat × Nat × Nat × Nat) =>
          let bp := bL.getD (c.j - 1) (0, 1); Nat.blt bp.2 (2 * (e.1 * bp.1))) (fun e => e.2.2.2) _
      · rw [hperm_j c.j hjge (by omega) true, hperm_j c.j hjge (by omega) false, hrw true, hrw false, hcQ]
        exact (sum_bool_split_PQ (fun (e : Nat × Nat × Nat × Nat) =>
          let bp := bL.getD (c.j - 1) (0, 1); Nat.blt bp.2 (2 * (e.1 * bp.1))) (fun e => e.2.2.2) _).symm
    · rw [hperm_j 904 (by omega) le_rfl true, hspec.2.2.2.2.1]
      simp only [rowVol, nat_beq_true rfl, ↓reduceIte]
      exact sum_bool_true_eq (fun (e : Nat × Nat × Nat × Nat) =>
        let vr := resL.getD (e.1 - 1) (0, 1); Nat.blt vr.2 (2 * vr.1)) (fun e => e.2.2.2) _
    · rw [hperm_j 904 (by omega) le_rfl true, hperm_j 904 (by omega) le_rfl false, hspec.2.2.2.2.2]
      simp only [rowVol, nat_beq_true rfl, ↓reduceIte]
      exact (sum_bool_split_PQ (fun (e : Nat × Nat × Nat × Nat) =>
        let vr := resL.getD (e.1 - 1) (0, 1); Nat.blt vr.2 (2 * vr.1)) (fun e => e.2.2.2) _).symm

lemma canonEvs_evBounds (hrows : checkAllRowsOK = true) :
    ∀ ev ∈ canonEvs.map (·.1), 0 < ev.bpd ∧ ev.bpn ≤ ev.bpd := by
  have hinfo := checkAllRowsOK_spec hrows
  intro ev hev
  rw [(canonEvs_perm hinfo hrows).mem_iff] at hev
  simp only [List.mem_flatMap, List.mem_map] at hev
  obtain ⟨⟨j, D, items⟩, hjmem, e, he, rfl⟩ := hev
  have hjIn : j ∈ propL.map (·.1) := List.mem_map_of_mem hjmem
  rw [hinfo.propKeys, List.mem_range'_1] at hjIn
  have hnd : (propL.map (·.1)).Nodup := by rw [hinfo.propKeys]; exact List.nodup_range'
  have hcr : classRow j = (D, items) := by
    unfold classRow; rw [find_eq_of_mem_nodup (·.1) propL (j, D, items) hjmem hnd]; simp
  by_cases hj904 : j = 904
  · subst hj904
    rw [← hcr] at he
    obtain ⟨h1, hle⟩ := hinfo.tinyRes e he
    have hlt : e.1 - 1 < resL.length := by omega
    have hvr := hinfo.resPos (resL.getD (e.1 - 1) (0, 1)) (getD_mem hlt)
    have hvol : rowVol 904 (bL.getD 903 (0, 1)) e = resL.getD (e.1 - 1) (0, 1) := by
      simp [rowVol]
    have hb := mkVolEv_bp 904 (resL.getD (e.1 - 1) (0, 1)) e.2.2.2
    show 0 < (mkVolEv 904 (rowVol 904 (bL.getD (904 - 1) (0, 1)) e) e.2.2.2).bpd ∧
      (mkVolEv 904 (rowVol 904 (bL.getD (904 - 1) (0, 1)) e) e.2.2.2).bpn ≤
        (mkVolEv 904 (rowVol 904 (bL.getD (904 - 1) (0, 1)) e) e.2.2.2).bpd
    rw [show (904 - 1 : Nat) = 903 by rfl, hvol, hb.1, hb.2]
    refine ⟨hvr.1, ?_⟩
    split_ifs <;> omega
  · have hj903 : j ≤ 903 := by omega
    rw [← hcr] at he
    have hsm := hinfo.smallPos j hjIn.1 hj903 e he
    have hbp := hinfo.bPos (bL.getD (j - 1) (0, 1)) (getD_mem (by rw [hinfo.bLen]; omega))
    have hvol : rowVol j (bL.getD (j - 1) (0, 1)) e = (e.1 * (bL.getD (j - 1) (0, 1)).1, (bL.getD (j - 1) (0, 1)).2) := by
      simp [rowVol, nat_beq_false hj904]
    have hb := mkVolEv_bp j (e.1 * (bL.getD (j - 1) (0, 1)).1, (bL.getD (j - 1) (0, 1)).2) e.2.2.2
    show 0 < (mkVolEv j (rowVol j (bL.getD (j - 1) (0, 1)) e) e.2.2.2).bpd ∧
      (mkVolEv j (rowVol j (bL.getD (j - 1) (0, 1)) e) e.2.2.2).bpn ≤
        (mkVolEv j (rowVol j (bL.getD (j - 1) (0, 1)) e) e.2.2.2).bpd
    rw [hvol, hb.1, hb.2]
    refine ⟨hbp.1, ?_⟩
    split_ifs <;> omega

lemma evList_perm : evList.Perm (canonEvs.map (·.1)) := by
  unfold evList
  exact (fastSort_perm evKeyLe 14 canonEvs).map (·.1)

lemma checkEventsOK_spec (h : checkEventsOK = true) :
    (∀ e ∈ evList, 0 < e.bpd ∧ e.bpn ≤ e.bpd) ∧ bpsNondecr evList = true := by
  unfold checkEventsOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt, Nat.ble_eq] at h
  refine ⟨fun e he => ?_, h.2⟩
  have h1 := h.1 e he
  omega

theorem initSweepState_SweepInv (hrows : checkAllRowsOK = true) (hevs : checkEventsOK = true) :
    SweepInv initSweepState [] evList := by
  obtain ⟨_, _, _, _, _, _⟩ := initSweepState_spec hrows
  obtain ⟨heBounds, hndec⟩ := checkEventsOK_spec hevs
  refine ⟨sameSkeleton_refl _, sameClsMeta_refl _, by simpa using evList_perm, hndec, ?_, ?_, ?_, ?_⟩
  · simpa using heBounds
  · intro c hc
    obtain ⟨_, hcP, hcQ⟩ := (initSweepState_spec hrows).2.2.1 c hc
    simp [evSum, hcP, hcQ]
  · simp [evSum, (initSweepState_spec hrows).2.2.2.2.1]
  · simp [evSum, (initSweepState_spec hrows).2.2.2.2.2]

def updateClsPQ (isSub : Bool) (s : Nat) (c : ClassSt) : ClassSt :=
  match isSub with | true => { c with Q := c.Q - s } | false => { c with P := c.P + s }

lemma updateClsPQ_meta (isSub : Bool) (s : Nat) (c : ClassSt) :
    sameClsMeta c (updateClsPQ isSub s c) := by
  cases isSub <;> simp [updateClsPQ, sameClsMeta]

-- lemma forall₂_append_self is defined earlier; keep only one copy!

lemma forall₂_sameClsMeta_refl : ∀ l : List ClassSt, List.Forall₂ sameClsMeta l l
  | [] => List.Forall₂.nil
  | x :: xs => List.Forall₂.cons (sameClsMeta_refl x) (forall₂_sameClsMeta_refl xs)

lemma applyEvClsAux_spec (j : Nat) (isSub : Bool) (s : Nat) :
    ∀ (acc cs out : List ClassSt),
    (∀ c ∈ acc, c.j ≠ j) →
    (cs.map (·.j)).Nodup →
    applyEvClsAux j isSub s acc cs = some out →
    List.Forall₂ sameClsMeta (acc.reverse ++ cs) out ∧
    (∃ c ∈ cs, c.j = j) ∧
    (∀ c' ∈ out, (c'.j ≠ j ∧ c' ∈ acc.reverse ++ cs) ∨
      (c'.j = j ∧ ∃ c ∈ cs, c.j = j ∧
        (isSub = true → s ≤ c.Q) ∧ c' = updateClsPQ isSub s c))
  | _, [], _, _, _, h => by simp [applyEvClsAux] at h
  | acc, c :: rest, out, hacc, hnd, h => by
    unfold applyEvClsAux at h
    cases hbj : Nat.beq c.j j
    · rw [hbj] at h; dsimp only at h
      have hne : c.j ≠ j := fun heq => by rw [nat_beq_true heq] at hbj; cases hbj
      have hacc' : ∀ x ∈ c :: acc, x.j ≠ j := by
        intro x hx; rcases List.mem_cons.1 hx with rfl | hx'
        · exact hne
        · exact hacc x hx'
      have hnd' := (List.nodup_cons.1 hnd).2
      obtain ⟨hf, ⟨c0, hc0, hc0j⟩, hout⟩ := applyEvClsAux_spec j isSub s (c :: acc) rest out hacc' hnd' h
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hf hout
      refine ⟨hf, ⟨c0, by simp [hc0], hc0j⟩, fun c' hc' => ?_⟩
      rcases hout c' hc' with ⟨hj', hmem'⟩ | ⟨hj', a, ha, haj, hupd⟩
      · exact Or.inl ⟨hj', hmem'⟩
      · exact Or.inr ⟨hj', a, by simp [ha], haj, hupd⟩
    · rw [hbj] at h; dsimp only at h
      have hcj : c.j = j := Nat.eq_of_beq_eq_true hbj
      have hsub_eq : ∀ res, some res = some out → res = out := fun _ h => Option.some.inj h
      cases isSub
      · simp only at h
        obtain rfl := hsub_eq _ h
        refine ⟨?_, ⟨c, by simp, hcj⟩, ?_⟩
        · change List.Forall₂ sameClsMeta (acc.reverse ++ c :: rest)
            (acc.reverseAux (updateClsPQ false s c :: rest))
          rw [List.reverseAux_eq_append]
          change List.Forall₂ sameClsMeta (acc.reverse ++ c :: rest)
            (acc.reverse ++ updateClsPQ false s c :: rest)
          exact forall₂_append_self (forall₂_sameClsMeta_refl acc.reverse)
            (List.Forall₂.cons (updateClsPQ_meta false s c) (forall₂_sameClsMeta_refl rest))
        · intro c' hc'
          change c' ∈ acc.reverseAux (updateClsPQ false s c :: rest) at hc'
          rw [List.reverseAux_eq_append] at hc'
          change c' ∈ acc.reverse ++ updateClsPQ false s c :: rest at hc'
          rcases List.mem_append.1 hc' with hp | hc_rest
          · exact Or.inl ⟨fun h => hacc c' (List.mem_reverse.1 hp) h, List.mem_append.2 (Or.inl hp)⟩
          · rcases List.mem_cons.1 hc_rest with rfl | hr
            · refine Or.inr ⟨hcj, c, by simp, hcj, (fun h => by cases h), rfl⟩
            · have hne : c'.j ≠ j := by
                intro heq
                have hm : c'.j ∈ rest.map (·.j) := List.mem_map_of_mem hr
                rw [heq, ← hcj] at hm
                exact (List.nodup_cons.1 hnd).1 hm
              exact Or.inl ⟨hne, by simp [hr]⟩
      · simp only at h
        cases hs : Nat.ble s c.Q
        · rw [hs] at h; cases h
        · rw [hs] at h; dsimp only at h
          obtain rfl := hsub_eq _ h
          have hsQ : s ≤ c.Q := Nat.ble_eq.mp hs
          refine ⟨?_, ⟨c, by simp, hcj⟩, ?_⟩
          · change List.Forall₂ sameClsMeta (acc.reverse ++ c :: rest)
              (acc.reverseAux (updateClsPQ true s c :: rest))
            rw [List.reverseAux_eq_append]
            change List.Forall₂ sameClsMeta (acc.reverse ++ c :: rest)
              (acc.reverse ++ updateClsPQ true s c :: rest)
            exact forall₂_append_self (forall₂_sameClsMeta_refl acc.reverse)
              (List.Forall₂.cons (updateClsPQ_meta true s c) (forall₂_sameClsMeta_refl rest))
          · intro c' hc'
            change c' ∈ acc.reverseAux (updateClsPQ true s c :: rest) at hc'
            rw [List.reverseAux_eq_append] at hc'
            change c' ∈ acc.reverse ++ updateClsPQ true s c :: rest at hc'
            rcases List.mem_append.1 hc' with hp | hc_rest
            · exact Or.inl ⟨fun h => hacc c' (List.mem_reverse.1 hp) h, List.mem_append.2 (Or.inl hp)⟩
            · rcases List.mem_cons.1 hc_rest with rfl | hr
              · refine Or.inr ⟨hcj, c, by simp, hcj, (fun _ => hsQ), rfl⟩
              · have hne : c'.j ≠ j := by
                  intro heq
                  have hm : c'.j ∈ rest.map (·.j) := List.mem_map_of_mem hr
                  rw [heq, ← hcj] at hm
                  exact (List.nodup_cons.1 hnd).1 hm
                exact Or.inl ⟨hne, by simp [hr]⟩

lemma applyEvBlocksAux_spec (j : Nat) (isSub : Bool) (s : Nat) :
    ∀ (acc blocks out : List (Nat × List ClassSt)),
    BlocksSplitInv (acc.reverse ++ blocks) →
    ((flatCls blocks).map (·.j)).Nodup →
    (∀ c ∈ flatCls acc, c.j ≠ j) →
    applyEvBlocksAux j isSub s acc blocks = some out →
    sameSkeleton (acc.reverse ++ blocks) out ∧
    (∀ c' ∈ flatCls out, (c'.j ≠ j ∧ c' ∈ flatCls (acc.reverse ++ blocks)) ∨
      (c'.j = j ∧ ∃ c ∈ flatCls blocks, c.j = j ∧
        (isSub = true → s ≤ c.Q) ∧ c' = updateClsPQ isSub s c))
  | _, [], _, _, _, _, h => by simp [applyEvBlocksAux] at h
  | acc, (minJ, cs) :: rest, out, hsplit, hnd, hacc, h => by
    unfold applyEvBlocksAux at h
    cases hblt : Nat.blt j minJ
    · rw [hblt] at h; dsimp only at h
      have hge : minJ ≤ j := by
        have hnot : ¬ (j + 1 ≤ minJ) := fun hl => by
          have : Nat.blt j minJ = true := Nat.ble_eq.mpr hl
          rw [hblt] at this; cases this
        omega
      have hblk_split := hsplit acc.reverse minJ cs rest rfl
      have hrest_ne : ∀ p ∈ rest, ∀ c ∈ p.2, c.j ≠ j := by
        intro p hp c hc heq
        have := hblk_split.2.2 p hp c hc
        omega
      cases hcs : applyEvClsAux j isSub s [] cs with
      | none => rw [hcs] at h; cases h
      | some cs' =>
        rw [hcs] at h; dsimp only at h
        obtain rfl := Option.some.inj h
        have hnd_cs : (cs.map (·.j)).Nodup := by
          simp only [flatCls, List.flatMap_cons, List.map_append, List.nodup_append] at hnd
          exact hnd.1
        obtain ⟨hf, _, hcs_out⟩ := applyEvClsAux_spec j isSub s [] cs cs' (fun _ hc => by simp at hc) hnd_cs hcs
        simp only [List.reverse_nil, List.nil_append] at hf hcs_out
        have hrev_app : acc.reverseAux ((minJ, cs') :: rest) = acc.reverse ++ (minJ, cs') :: rest := by
          rw [List.reverseAux_eq_append]
          rfl
        refine ⟨?_, ?_⟩
        · rw [hrev_app]
          exact forall₂_append_self (sameSkeleton_refl acc.reverse)
            (List.Forall₂.cons ⟨rfl, hf⟩ (sameSkeleton_refl rest))
        · intro c' hc'
          rw [hrev_app] at hc'
          simp only [flatCls, List.flatMap_append, List.flatMap_cons, List.mem_append] at hc' ⊢
          rcases hc' with hp | hmid | hr
          · refine Or.inl ⟨fun heq => hacc c' (by
              simp only [flatCls, List.mem_flatMap] at hp ⊢
              obtain ⟨p, hpm, hcm⟩ := hp
              exact ⟨p, List.mem_reverse.1 hpm, hcm⟩) heq, ?_⟩
            left; exact hp
          · rcases hcs_out c' hmid with ⟨hne, hmem⟩ | ⟨heq, c0, hc0, hc0j, hupd⟩
            · exact Or.inl ⟨hne, Or.inr (Or.inl hmem)⟩
            · exact Or.inr ⟨heq, c0, by simp [hc0], hc0j, hupd⟩
          · have hmem_rest : c' ∈ flatCls rest := hr
            obtain ⟨p, hpm, hcm⟩ := List.mem_flatMap.1 hmem_rest
            exact Or.inl ⟨hrest_ne p hpm c' hcm, Or.inr (Or.inr hr)⟩
    · rw [hblt] at h; dsimp only at h
      have hjlt : j < minJ := Nat.ble_eq.mp hblt
      have hblk_split := hsplit acc.reverse minJ cs rest rfl
      have hcs_ne : ∀ c ∈ cs, c.j ≠ j := by
        intro c hc heq
        have := hblk_split.2.1 c hc
        omega
      have hacc' : ∀ c ∈ flatCls ((minJ, cs) :: acc), c.j ≠ j := by
        intro c hc
        simp only [flatCls, List.flatMap_cons, List.mem_append] at hc
        rcases hc with h1 | h2
        · exact hcs_ne c h1
        · exact hacc c h2
      have hnd' : ((flatCls rest).map (·.j)).Nodup := by
        simp only [flatCls, List.flatMap_cons, List.map_append, List.nodup_append] at hnd
        exact hnd.2.1
      have hsplit' : BlocksSplitInv (((minJ, cs) :: acc).reverse ++ rest) := by
        simpa [List.reverse_cons, List.append_assoc] using hsplit
      obtain ⟨hf, hout⟩ := applyEvBlocksAux_spec j isSub s ((minJ, cs) :: acc) rest out hsplit' hnd' hacc' h
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hf hout
      refine ⟨hf, fun c' hc' => ?_⟩
      rcases hout c' hc' with ⟨hne, hmem⟩ | ⟨heq, c0, hc0, hc0j, hupd⟩
      · exact Or.inl ⟨hne, hmem⟩
      · exact Or.inr ⟨heq, c0, by simp only [flatCls, List.flatMap_cons, List.mem_append]; right; exact hc0, hc0j, hupd⟩

lemma evSum_append_singleton (j : Nat) (isSub : Bool) (done : List EvItem) (ev : EvItem) :
    evSum j isSub (done ++ [ev]) =
      evSum j isSub done + if j = ev.j ∧ isSub = ev.isSub then ev.s else 0 := by
  rw [evSum_append]
  simp only [evSum, Nat.add_zero]
  by_cases hj : ev.j = j
  · subst hj
    simp only [nat_beq_true rfl, Bool.true_and, true_and]
    cases ev.isSub <;> cases isSub <;> simp [Bool.beq]
  · have hnf : Nat.beq ev.j j = false := nat_beq_false hj
    simp [hnf, Ne.symm hj]

theorem applyEv_SweepInv (hrows : checkAllRowsOK = true) {st st' : SweepState} {done : List EvItem}
    {ev : EvItem} {todo : List EvItem}
    (hinv : SweepInv st done (ev :: todo)) (happ : applyEv st ev = some st') :
    SweepInv st' (done ++ [ev]) todo := by
  obtain ⟨hskel, htinymeta, hperm, hndec, hbounds, hblkpq, htinyp, htinyq⟩ := hinv
  have hspec := initSweepState_spec hrows
  have hnodup : ((flatCls st.blocks).map (·.j)).Nodup := by
    rw [← flatCls_j_map_eq hskel, hspec.1, List.nodup_reverse]
    exact List.nodup_range'
  have hsplit := sameSkeleton_blocksSplitInv hskel hspec.2.1
  have hndec' : bpsNondecr todo = true := by
    cases todo with
    | nil => rfl
    | cons _ _ => simp only [bpsNondecr, Bool.and_eq_true] at hndec; exact hndec.2
  have hperm' : ((done ++ [ev]) ++ todo).Perm (canonEvs.map (·.1)) := by
    simpa [List.append_assoc] using hperm
  have hbounds' : ∀ e ∈ (done ++ [ev]) ++ todo, 0 < e.bpd ∧ e.bpn ≤ e.bpd := by
    simpa [List.append_assoc] using hbounds
  unfold applyEv at happ
  cases hev904 : Nat.beq ev.j 904
  · rw [hev904] at happ; dsimp only at happ
    have hne904 : ev.j ≠ 904 := fun h => by rw [nat_beq_true h] at hev904; cases hev904
    cases hb : applyEvBlocksAux ev.j ev.isSub ev.s [] st.blocks with
    | none => rw [hb] at happ; cases happ
    | some blocks' =>
      rw [hb] at happ; dsimp only at happ
      obtain rfl := Option.some.inj happ
      obtain ⟨hsk', hout⟩ := applyEvBlocksAux_spec ev.j ev.isSub ev.s [] st.blocks blocks'
        hsplit hnodup (fun _ h => by simp [flatCls] at h) hb
      simp only [List.reverse_nil, List.nil_append] at hsk' hout
      refine ⟨sameSkeleton_trans hskel hsk', htinymeta, hperm', hndec', hbounds', ?_, ?_, ?_⟩
      · intro c' hc'
        rcases hout c' hc' with ⟨hne, hmem⟩ | ⟨heq, c, hc, hcj, hq_le, rfl⟩
        · obtain ⟨hcP, hcQ⟩ := hblkpq c' hmem
          have h1 := evSum_append_singleton c'.j false done ev
          have h2 := evSum_append_singleton c'.j true done ev
          rw [ite_eq_right (by omega), Nat.add_zero] at h1 h2
          rw [h1, h2]; exact ⟨hcP, hcQ⟩
        · obtain ⟨hcP, hcQ⟩ := hblkpq c hc
          have hj_eq : (updateClsPQ ev.isSub ev.s c).j = ev.j := by
            rw [← (updateClsPQ_meta ev.isSub ev.s c).1, hcj]
          rw [hj_eq]
          cases hsub : ev.isSub
          · have h1 := evSum_append_singleton ev.j false done ev
            have h2 := evSum_append_singleton ev.j true done ev
            rw [ite_eq_left ⟨rfl, hsub.symm⟩] at h1
            rw [ite_eq_right (by simp [hsub]), Nat.add_zero] at h2
            dsimp only [updateClsPQ]
            rw [h1, h2, ← hcj]; exact ⟨by omega, hcQ⟩
          · have h1 := evSum_append_singleton ev.j false done ev
            have h2 := evSum_append_singleton ev.j true done ev
            rw [ite_eq_right (by simp [hsub]), Nat.add_zero] at h1
            rw [ite_eq_left ⟨rfl, hsub.symm⟩] at h2
            have hle : ev.s ≤ c.Q := hq_le hsub
            dsimp only [updateClsPQ]
            rw [h1, h2, ← hcj]; exact ⟨hcP, by omega⟩
      · have h1 := evSum_append_singleton 904 false done ev
        rw [ite_eq_right (by omega), Nat.add_zero] at h1
        simpa [h1] using htinyp
      · have h2 := evSum_append_singleton 904 true done ev
        rw [ite_eq_right (by omega), Nat.add_zero] at h2
        simpa [h2] using htinyq
  · rw [hev904] at happ; dsimp only at happ
    have hj904 : ev.j = 904 := Nat.eq_of_beq_eq_true hev904
    have hnot904 : ∀ c ∈ flatCls st.blocks, c.j ≠ 904 := by
      intro c hc heq
      have hm : c.j ∈ (flatCls st.blocks).map (·.j) := List.mem_map_of_mem hc
      rw [← flatCls_j_map_eq hskel, hspec.1, List.mem_reverse, List.mem_range'_1] at hm
      omega
    cases hsub : ev.isSub
    · rw [hsub] at happ; dsimp only at happ
      obtain rfl := Option.some.inj happ
      refine ⟨hskel, sameClsMeta_trans htinymeta (updateClsPQ_meta false ev.s st.tiny),
        hperm', hndec', hbounds', ?_, ?_, ?_⟩
      · intro c hc
        have hne := hnot904 c hc
        have h1 := evSum_append_singleton c.j false done ev
        have h2 := evSum_append_singleton c.j true done ev
        rw [ite_eq_right (by omega), Nat.add_zero] at h1 h2
        rw [h1, h2]; exact hblkpq c hc
      · have h1 := evSum_append_singleton 904 false done ev
        rw [ite_eq_left ⟨hj904.symm, hsub.symm⟩] at h1
        dsimp only; rw [h1]; omega
      · have h2 := evSum_append_singleton 904 true done ev
        rw [ite_eq_right (by simp [hsub])] at h2
        dsimp only; rw [h2]; omega
    · rw [hsub] at happ; dsimp only at happ
      cases hle : Nat.ble ev.s st.tiny.Q
      · rw [hle] at happ; cases happ
      · rw [hle] at happ; dsimp only at happ
        obtain rfl := Option.some.inj happ
        have hsQ : ev.s ≤ st.tiny.Q := Nat.ble_eq.mp hle
        refine ⟨hskel, sameClsMeta_trans htinymeta (updateClsPQ_meta true ev.s st.tiny),
          hperm', hndec', hbounds', ?_, ?_, ?_⟩
        · intro c hc
          have hne := hnot904 c hc
          have h1 := evSum_append_singleton c.j false done ev
          have h2 := evSum_append_singleton c.j true done ev
          rw [ite_eq_right (by omega), Nat.add_zero] at h1 h2
          rw [h1, h2]; exact hblkpq c hc
        · have h1 := evSum_append_singleton 904 false done ev
          rw [ite_eq_right (by simp [hsub])] at h1
          dsimp only; rw [h1]; omega
        · have h2 := evSum_append_singleton 904 true done ev
          rw [ite_eq_left ⟨hj904.symm, hsub.symm⟩] at h2
          dsimp only; rw [h2]; omega

lemma sameClsMeta_initClassValid {c₀ c : ClassSt} (hm : sameClsMeta c₀ c) (hv : initClassValid c₀) :
    initClassValid c := by
  rcases hm with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rcases hv with ⟨a, b, c1, d1, e1, f1, g1, h1'⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h1]; exact a
  · rw [← h1]; exact b
  · rw [← h1, ← h2, ← h3]; exact c1
  · rw [← h1, ← h4, ← h5]; exact d1
  · rw [← h1, ← h8]; exact e1
  · rw [← h8]; exact f1
  · intro hj; rw [← h1, ← h6, ← h7]; exact g1 (by rw [h1]; exact hj)
  · intro hj; rw [← h6, ← h7]; exact h1' (by rw [h1]; exact hj)

lemma sameClsMeta_initTinyValid {c₀ c : ClassSt} (hm : sameClsMeta c₀ c) (hv : initTinyValid c₀) :
    initTinyValid c := by
  rcases hm with ⟨h1, _, _, _, _, _, _, h8⟩
  rcases hv with ⟨a, b, c1⟩
  exact ⟨by rw [← h1]; exact a, by rw [← h8]; exact b, by rw [← h8]; exact c1⟩

lemma bpsNondecr_ge_head : ∀ (a : EvItem) (l : List EvItem),
    bpsNondecr (a :: l) = true → (∀ e ∈ a :: l, 0 < e.bpd) →
    ∀ e ∈ a :: l, (a.bpn : ℝ) / a.bpd ≤ (e.bpn : ℝ) / e.bpd
  | a, [], _, _, e, he => by
    rcases List.mem_cons.1 he with rfl | h
    · exact le_rfl
    · cases h
  | a, b :: rest, hnd, hpos, e, he => by
    simp only [bpsNondecr, Bool.and_eq_true, Nat.ble_eq] at hnd
    have ha0 : (0 : ℝ) < a.bpd := by exact_mod_cast hpos a (by simp)
    have hb0 : (0 : ℝ) < b.bpd := by exact_mod_cast hpos b (by simp)
    have hab : (a.bpn : ℝ) / a.bpd ≤ (b.bpn : ℝ) / b.bpd := by
      rw [div_le_div_iff₀ ha0 hb0]; exact_mod_cast hnd.1
    rcases List.mem_cons.1 he with rfl | he'
    · exact le_rfl
    · exact le_trans hab (bpsNondecr_ge_head b rest hnd.2 (fun x hx => hpos x (by simp [hx])) e he')

theorem consumeEvs_SweepInv (hrows : checkAllRowsOK = true) (xn xd : Nat) (hxd : 0 < xd) :
    ∀ (evs done : List EvItem) (st st' : SweepState) (todo' : List EvItem) (evIdx evIdx' : Nat),
    SweepInv st done evs →
    (∀ e ∈ done, (e.bpn : ℝ) / e.bpd ≤ (xn : ℝ) / xd) →
    consumeEvs xn xd st evs evIdx = some (st', todo', evIdx') →
    ∃ extra : List EvItem,
      evs = extra ++ todo' ∧
      evIdx' = evIdx + extra.length ∧
      SweepInv st' (done ++ extra) todo' ∧
      (∀ e ∈ done ++ extra, (e.bpn : ℝ) / e.bpd ≤ (xn : ℝ) / xd) ∧
      (∀ e ∈ todo', (xn : ℝ) / xd < (e.bpn : ℝ) / e.bpd)
  | [], done, st, st', todo', evIdx, evIdx', hinv, hdone, h => by
    simp only [consumeEvs, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨[], rfl, rfl, by simpa using hinv, by simpa using hdone, fun e he => by simp at he⟩
  | ev :: rest, done, st, st', todo', evIdx, evIdx', hinv, hdone, h => by
    unfold consumeEvs at h
    have hev_pos : 0 < ev.bpd := (hinv.2.2.2.2.1 ev (by simp)).1
    have hxdR : (0 : ℝ) < xd := by exact_mod_cast hxd
    have hevR : (0 : ℝ) < ev.bpd := by exact_mod_cast hev_pos
    cases hble : Nat.ble (ev.bpn * xd) (xn * ev.bpd)
    · rw [hble] at h; dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have hlt : xn * ev.bpd < ev.bpn * xd := by
        have : ¬ (ev.bpn * xd ≤ xn * ev.bpd) := fun hl => by
          rw [Nat.ble_eq.mpr hl] at hble; cases hble
        omega
      have hhead : (xn : ℝ) / xd < (ev.bpn : ℝ) / ev.bpd := by
        rw [div_lt_div_iff₀ hxdR hevR]; exact_mod_cast hlt
      have hge := bpsNondecr_ge_head ev rest hinv.2.2.2.1
        (fun e he => (hinv.2.2.2.2.1 e (by simp [he])).1)
      exact ⟨[], rfl, rfl, by simpa using hinv, by simpa using hdone, fun e he => lt_of_lt_of_le hhead (hge e he)⟩
    · rw [hble] at h; dsimp only at h
      cases happ : applyEv st ev with
      | none => rw [happ] at h; cases h
      | some st1 =>
        rw [happ] at h; dsimp only at h
        have hev_le : (ev.bpn : ℝ) / ev.bpd ≤ (xn : ℝ) / xd := by
          rw [div_le_div_iff₀ hevR hxdR]; exact_mod_cast Nat.ble_eq.mp hble
        have hdone1 : ∀ e ∈ done ++ [ev], (e.bpn : ℝ) / e.bpd ≤ (xn : ℝ) / xd := by
          intro e he
          rcases List.mem_append.1 he with h1 | h2
          · exact hdone e h1
          · simp only [List.mem_singleton] at h2; subst h2; exact hev_le
        have hinv1 := applyEv_SweepInv hrows hinv happ
        obtain ⟨extra', hsplit, hidx, hinv', hdone', htodo'⟩ :=
          consumeEvs_SweepInv hrows xn xd hxd rest (done ++ [ev]) st1 st' todo' (evIdx + 1) evIdx' hinv1 hdone1 h
        refine ⟨ev :: extra', by simp [hsplit], by simp [hidx]; omega, ?_, ?_, htodo'⟩
        · simpa [List.append_assoc] using hinv'
        · simpa [List.append_assoc] using hdone'

lemma list_take_drop_split {α : Type*} (l extra todo : List α) (i : Nat)
    (h : l.drop i = extra ++ todo) :
    l.take i ++ extra = l.take (i + extra.length) ∧ todo = l.drop (i + extra.length) := by
  have h1 : (l.drop i).take extra.length = extra := by rw [h]; exact List.take_left
  have h2 : (l.drop i).drop extra.length = todo := by rw [h]; exact List.drop_left
  refine ⟨?_, ?_⟩
  · rw [List.take_add, h1]
  · rw [← h2, List.drop_drop, Nat.add_comm]

lemma applyPQListAux_of_map : ∀ (cs₁ cs₂ acc : List ClassSt) (rest : List (Nat × Nat)),
    List.Forall₂ sameClsMeta cs₁ cs₂ →
    applyPQListAux acc cs₁ (cs₂.map (fun c => (c.P, c.Q)) ++ rest) = some (acc.reverse ++ cs₂, rest)
  | [], [], acc, rest, List.Forall₂.nil => by simp [applyPQListAux]
  | c₁ :: cs₁, c₂ :: cs₂, acc, rest, List.Forall₂.cons hmeta hrest => by
    have hupd : ({ c₁ with P := c₂.P, Q := c₂.Q } : ClassSt) = c₂ := by
      rcases c₁ with ⟨j1, bjn1, bjd1, ubn1, ubd1, dn1, dd1, M1, P1, Q1⟩
      rcases c₂ with ⟨j2, bjn2, bjd2, ubn2, ubd2, dn2, dd2, M2, P2, Q2⟩
      rcases hmeta with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl
    have ih := applyPQListAux_of_map cs₁ cs₂ (c₂ :: acc) rest hrest
    simp only [List.map_cons, List.cons_append, applyPQListAux, hupd]
    simpa [List.reverse_cons, List.append_assoc] using ih

lemma applyPQBlocksAux_of_extract : ∀ (b₁ b₂ acc : List (Nat × List ClassSt)),
    sameSkeleton b₁ b₂ →
    applyPQBlocksAux acc b₁ (extractClsPQ b₂) = some (acc.reverse ++ b₂)
  | [], [], acc, List.Forall₂.nil => by simp [extractClsPQ, applyPQBlocksAux]
  | (m₁, cs₁) :: b₁, (m₂, cs₂) :: b₂, acc, List.Forall₂.cons ⟨hm, hcs⟩ hrest => by
    dsimp only at hm; subst hm
    have hlst := applyPQListAux_of_map cs₁ cs₂ [] (extractClsPQ b₂) hcs
    simp only [List.reverse_nil, List.nil_append] at hlst
    have ih := applyPQBlocksAux_of_extract b₁ b₂ ((m₁, cs₂) :: acc) hrest
    simp only [extractClsPQ, applyPQBlocksAux, hlst]
    simpa [List.reverse_cons, List.append_assoc] using ih

theorem applyChunkPt_eq_of_extract (st : SweepState) (cp : ChunkPt)
    (hskel : sameSkeleton initSweepState.blocks st.blocks)
    (htiny : sameClsMeta initSweepState.tiny st.tiny)
    (hcls : extractClsPQ st.blocks = cp.clsPQ)
    (htpq : (st.tiny.P, st.tiny.Q) = cp.tinyPQ) :
    applyChunkPt cp = some st := by
  unfold applyChunkPt
  rw [← hcls]
  have hb := applyPQBlocksAux_of_extract initSweepState.blocks st.blocks [] hskel
  simp only [List.reverse_nil, List.nil_append] at hb
  rw [hb]
  dsimp only
  congr 1
  rcases st with ⟨blocks, tiny⟩
  dsimp only at htpq
  rw [← htpq]; dsimp only
  rcases htiny with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  cases h_it : tiny with
  | mk j2 bjn2 bjd2 ubn2 ubd2 dn2 dd2 M2 P2 Q2 =>
    simp only [h_it] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
    simp [h1, h2, h3, h4, h5, h6, h7, h8]

theorem applyChunkPt_cp0 : applyChunkPt cp0 = some initSweepState :=
  applyChunkPt_eq_of_extract initSweepState cp0 (sameSkeleton_refl _) (sameClsMeta_refl _) rfl rfl

noncomputable def evCharge (t w : ℝ) (ev : EvItem) : ℝ :=
  match ev.isSub with
  | false => if (ev.bpn : ℝ) / ev.bpd < t then (ev.s : ℝ) else (ev.s : ℝ) * w
  | true => if (ev.bpn : ℝ) / ev.bpd < t then (ev.s : ℝ) * (1 - w) else (ev.s : ℝ)

noncomputable def evChargeSum (j : Nat) (t w : ℝ) : List EvItem → ℝ
  | [] => 0
  | ev :: rest => (if Nat.beq ev.j j then evCharge t w ev else 0) + evChargeSum j t w rest

lemma evChargeSum_append (j : Nat) (t w : ℝ) : ∀ a b : List EvItem,
    evChargeSum j t w (a ++ b) = evChargeSum j t w a + evChargeSum j t w b
  | [], _ => by simp [evChargeSum]
  | ev :: a, b => by
    simp only [List.cons_append, evChargeSum, evChargeSum_append j t w a b]
    ring

lemma evChargeSum_perm (j : Nat) (t w : ℝ) {a b : List EvItem} (h : a.Perm b) :
    evChargeSum j t w a = evChargeSum j t w b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [evChargeSum, ih]
  | swap x y l => simp only [evChargeSum]; ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma evChargeSum_eq_filter (j : Nat) (t w : ℝ) : ∀ l : List EvItem,
    evChargeSum j t w l = evChargeSum j t w (l.filter (fun ev => Nat.beq ev.j j))
  | [] => rfl
  | ev :: l => by
    by_cases hj : ev.j = j
    · simp [evChargeSum, nat_beq_true hj, evChargeSum_eq_filter j t w l]
    · simp [evChargeSum, nat_beq_false hj, evChargeSum_eq_filter j t w l]

lemma evCharge_mkVolEv (j : Nat) (vol : Nat × Nat) (s : Nat) (t w : ℝ)
    (hpos : 0 < vol.2) (hle : vol.1 ≤ vol.2)
    (hne : t ≠ ((mkVolEv j vol s).bpn : ℝ) / (mkVolEv j vol s).bpd) :
    evCharge t w (mkVolEv j vol s) = (s : ℝ) * chargeOf t w ((vol.1 : ℝ) / vol.2) := by
  have hden : (0 : ℝ) < vol.2 := by exact_mod_cast hpos
  by_cases hlt2 : vol.2 < 2 * vol.1
  · have hbl : Nat.blt vol.2 (2 * vol.1) = true := Nat.ble_eq.mpr hlt2
    simp only [mkVolEv, hbl, chargeOf, evCharge] at hne ⊢
    have hposv : (1 / 2 : ℝ) < (vol.1 : ℝ) / vol.2 := by
      rw [div_lt_div_iff₀ (by norm_num) hden]
      exact_mod_cast (by omega : 1 * vol.2 < vol.1 * 2)
    rw [ite_eq_left hposv]
    have hsubR : ((vol.2 - vol.1 : Nat) : ℝ) / vol.2 = 1 - (vol.1 : ℝ) / vol.2 := by
      rw [Nat.cast_sub hle]; field_simp
    rw [hsubR]
    have hlt_iff : (1 - (vol.1 : ℝ) / vol.2 < t) ↔ (1 - t ≤ (vol.1 : ℝ) / vol.2) := by
      constructor
      · intro h; linarith
      · intro h
        have hne' : 1 - t ≠ (vol.1 : ℝ) / vol.2 := fun heq => hne (by linarith [hsubR, heq])
        linarith [lt_of_le_of_ne h hne']
    by_cases hlt : 1 - (vol.1 : ℝ) / vol.2 < t
    · rw [ite_eq_left hlt, ite_eq_left (hlt_iff.1 hlt), mul_one]
    · rw [ite_eq_right hlt, ite_eq_right (mt hlt_iff.2 hlt)]
  · have hbl : Nat.blt vol.2 (2 * vol.1) = false := by
      cases hb : Nat.blt vol.2 (2 * vol.1)
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) hlt2
    simp only [mkVolEv, hbl, chargeOf, evCharge] at hne ⊢
    have hnot : ¬ (1 / 2 : ℝ) < (vol.1 : ℝ) / vol.2 := by
      rw [div_lt_div_iff₀ (by norm_num) hden]
      exact_mod_cast (by omega : ¬ (1 * vol.2 < vol.1 * 2))
    rw [ite_eq_right hnot]
    have hlt_iff : ((vol.1 : ℝ) / vol.2 < t) ↔ ((vol.1 : ℝ) / vol.2 ≤ t) := by
      constructor
      · exact le_of_lt
      · intro h
        exact lt_of_le_of_ne h hne.symm
    by_cases hlt : (vol.1 : ℝ) / vol.2 < t
    · rw [ite_eq_left hlt, ite_eq_left (hlt_iff.1 hlt)]
    · rw [ite_eq_right hlt, ite_eq_right (mt hlt_iff.2 hlt), mul_one]

lemma items_evChargeSum (j : Nat) (bp : Nat × Nat) (t w : ℝ) :
    ∀ items : List (Nat × Nat × Nat × Nat),
    (∀ e ∈ items, 0 < (rowVol j bp e).2 ∧ (rowVol j bp e).1 ≤ (rowVol j bp e).2 ∧
      t ≠ ((mkVolEv j (rowVol j bp e) e.2.2.2).bpn : ℝ) / (mkVolEv j (rowVol j bp e) e.2.2.2).bpd) →
    evChargeSum j t w (items.map (fun e => mkVolEv j (rowVol j bp e) e.2.2.2)) =
      (items.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (((rowVol j bp e).1 : ℝ) / (rowVol j bp e).2))).sum
  | [], _ => rfl
  | e :: items, h => by
    rw [List.map_cons, evChargeSum, List.map_cons, List.sum_cons]
    have he := h e (by simp)
    rw [mkVolEv_j, ite_eq_left (nat_beq_true rfl), evCharge_mkVolEv j (rowVol j bp e) e.2.2.2 t w he.1 he.2.1 he.2.2]
    rw [items_evChargeSum j bp t w items (fun e' he' => h e' (by simp [he']))]

lemma evChargeSum_done (j : Nat) (t w : ℝ) : ∀ l : List EvItem,
    (∀ e ∈ l, (e.bpn : ℝ) / e.bpd < t) →
    evChargeSum j t w l = (evSum j false l : ℝ) + (evSum j true l : ℝ) * (1 - w)
  | [], _ => by simp [evChargeSum, evSum]
  | ev :: l, h => by
    have he := h ev (by simp)
    have ih := evChargeSum_done j t w l (fun e' he' => h e' (by simp [he']))
    simp only [evChargeSum, evSum, Nat.cast_add]
    rw [ih]
    by_cases hj : ev.j = j <;> cases hs : ev.isSub
    · simp [nat_beq_true hj, hs, evCharge, he, Bool.beq]; ring
    · simp [nat_beq_true hj, hs, evCharge, he, Bool.beq]; ring
    · simp [nat_beq_false hj]
    · simp [nat_beq_false hj]

lemma evChargeSum_todo (j : Nat) (t w : ℝ) : ∀ l : List EvItem,
    (∀ e ∈ l, t < (e.bpn : ℝ) / e.bpd) →
    evChargeSum j t w l = (evSum j true l : ℝ) + (evSum j false l : ℝ) * w
  | [], _ => by simp [evChargeSum, evSum]
  | ev :: l, h => by
    have he := h ev (by simp)
    have hn : ¬ ((ev.bpn : ℝ) / ev.bpd < t) := not_lt_of_ge (le_of_lt he)
    have ih := evChargeSum_todo j t w l (fun e' he' => h e' (by simp [he']))
    simp only [evChargeSum, evSum, Nat.cast_add]
    rw [ih]
    by_cases hj : ev.j = j <;> cases hs : ev.isSub
    · simp [nat_beq_true hj, hs, evCharge, hn, Bool.beq]; ring
    · simp [nat_beq_true hj, hs, evCharge, hn, Bool.beq]; ring
    · simp [nat_beq_false hj]
    · simp [nat_beq_false hj]

lemma charge_sum_eq_PQ_aux (hrows : checkAllRowsOK = true) (t w : ℝ)
    {j : Nat} (hj2 : 2 ≤ j) (hj904 : j ≤ 904)
    {done todo : List EvItem} (hperm : (done ++ todo).Perm (canonEvs.map (·.1)))
    (hd : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t) (ht : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (P Q : Nat)
    (hP : P = evSum j true (canonEvs.map (·.1)) + evSum j false done)
    (hQ : Q + evSum j true done = evSum j true (canonEvs.map (·.1)) + evSum j false (canonEvs.map (·.1))) :
    ((classRow j).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (((rowVol j (bL.getD (j - 1) (0, 1)) e).1 : ℝ) / (rowVol j (bL.getD (j - 1) (0, 1)) e).2))).sum =
      (P : ℝ) * (1 - w) + (Q : ℝ) * w := by
  have hinfo := checkAllRowsOK_spec hrows
  have hce : evChargeSum j t w (canonEvs.map (·.1)) =
      evChargeSum j t w done + evChargeSum j t w todo := by
    rw [← evChargeSum_perm j t w hperm, evChargeSum_append]
  have ht_all : evSum j true (canonEvs.map (·.1)) = evSum j true done + evSum j true todo := by
    rw [← evSum_perm j true hperm, evSum_append]
  have hf_all : evSum j false (canonEvs.map (·.1)) = evSum j false done + evSum j false todo := by
    rw [← evSum_perm j false hperm, evSum_append]
  have hne_ce : ∀ ev ∈ canonEvs.map (·.1), t ≠ (ev.bpn : ℝ) / ev.bpd := by
    intro ev hev
    rw [← hperm.mem_iff, List.mem_append] at hev
    rcases hev with h1 | h2
    · exact ne_of_gt (hd ev h1)
    · exact ne_of_lt (ht ev h2)
  have hclass_perm := canonEvs_class_perm hinfo hrows j hj2 hj904
  have hitems : ((classRow j).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (((rowVol j (bL.getD (j - 1) (0, 1)) e).1 : ℝ) / (rowVol j (bL.getD (j - 1) (0, 1)) e).2))).sum =
      evChargeSum j t w (canonEvs.map (·.1)) := by
    rw [evChargeSum_eq_filter, evChargeSum_perm j t w hclass_perm]
    symm
    apply items_evChargeSum j (bL.getD (j - 1) (0, 1)) t w
    intro e he
    have hmf : mkVolEv j (rowVol j (bL.getD (j - 1) (0, 1)) e) e.2.2.2 ∈
        (canonEvs.map (·.1)).filter (fun ev => Nat.beq ev.j j) :=
      hclass_perm.mem_iff.2 (List.mem_map_of_mem he)
    have hmem : mkVolEv j (rowVol j (bL.getD (j - 1) (0, 1)) e) e.2.2.2 ∈ canonEvs.map (·.1) :=
      (List.mem_filter.1 hmf).1
    refine ⟨?_, ?_, hne_ce _ hmem⟩
    · by_cases h904 : j = 904
      · subst h904
        obtain ⟨h1, h2⟩ := hinfo.tinyRes e he
        have hvr := hinfo.resPos (resL.getD (e.1 - 1) (0, 1)) (getD_mem (by omega))
        simpa [rowVol] using hvr.1
      · have hbp := hinfo.bPos (bL.getD (j - 1) (0, 1)) (getD_mem (by rw [hinfo.bLen]; omega))
        simpa [rowVol, nat_beq_false h904] using hbp.1
    · by_cases h904 : j = 904
      · subst h904
        obtain ⟨h1, h2⟩ := hinfo.tinyRes e he
        have hvr := hinfo.resPos (resL.getD (e.1 - 1) (0, 1)) (getD_mem (by omega))
        simpa [rowVol] using hvr.2.2
      · have hsm := hinfo.smallPos j hj2 (by omega) e he
        simpa [rowVol, nat_beq_false h904] using hsm.2
  rw [hitems, hce, evChargeSum_done j t w done hd, evChargeSum_todo j t w todo ht]
  have hP' : (P : ℝ) = (evSum j true done : ℝ) + evSum j true todo + evSum j false done := by
    exact_mod_cast hP.trans (by rw [ht_all])
  have hQ' : (Q : ℝ) + evSum j true done = (evSum j true done : ℝ) + evSum j true todo +
      (evSum j false done + evSum j false todo) := by
    exact_mod_cast hQ.trans (by rw [ht_all, hf_all])
  have hQ'' : (Q : ℝ) = (evSum j true todo : ℝ) + evSum j false done + evSum j false todo := by
    linarith [hQ']
  rw [hP', hQ'']
  ring

theorem charge_sum_eq_PQ (hrows : checkAllRowsOK = true) {st : SweepState} {done todo : List EvItem}
    (hinv : SweepInv st done todo) (t w : ℝ)
    (hd : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t) (ht : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd) :
    (∀ c ∈ flatCls st.blocks, initClassValid c ∧
      ((classRow c.j).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (e.1 * tbl.ub c.j))).sum =
        (c.P : ℝ) * (1 - w) + (c.Q : ℝ) * w) ∧
    (initTinyValid st.tiny ∧
      ((classRow 904).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (tbl.T e.1))).sum =
        (st.tiny.P : ℝ) * (1 - w) + (st.tiny.Q : ℝ) * w) := by
  have hspec := initSweepState_spec hrows
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨c₀, hc₀, hm⟩ := forall₂_mem_right (sameSkeleton_flatCls_forall hinv.1) c hc
    have hcv := sameClsMeta_initClassValid hm (hspec.2.2.1 c₀ hc₀).1
    obtain ⟨hcP, hcQ⟩ := hinv.2.2.2.2.2.1 c hc
    have hjne : Nat.beq c.j 904 = false := nat_beq_false (by have := hcv.2.1; omega)
    have hvol : ∀ e : Nat × Nat × Nat × Nat,
        ((rowVol c.j (bL.getD (c.j - 1) (0, 1)) e).1 : ℝ) / (rowVol c.j (bL.getD (c.j - 1) (0, 1)) e).2 =
          (e.1 : ℝ) * tbl.ub c.j := by
      intro e
      simp only [rowVol, hjne]
      show ((e.1 * (bL.getD (c.j - 1) (0, 1)).1 : Nat) : ℝ) / (bL.getD (c.j - 1) (0, 1)).2 =
        (e.1 : ℝ) * (q (bL.getD (c.j - 1) (0, 1)))
      unfold q; push_cast; ring
    have heq := charge_sum_eq_PQ_aux hrows t w hcv.1 (by have := hcv.2.1; omega) hinv.2.2.1 hd ht c.P c.Q hcP hcQ
    refine ⟨hcv, ?_⟩
    rw [← heq]; congr 1
    apply List.map_congr_left; intro e _; rw [hvol e]
  · have htv := sameClsMeta_initTinyValid hinv.2.1 hspec.2.2.2.1
    have hvol : ∀ e : Nat × Nat × Nat × Nat,
        ((rowVol 904 (bL.getD (904 - 1) (0, 1)) e).1 : ℝ) / (rowVol 904 (bL.getD (904 - 1) (0, 1)) e).2 =
          tbl.T e.1 := by
      intro e
      simp only [rowVol, nat_beq_true rfl, ↓reduceIte]
      rfl
    have heq := charge_sum_eq_PQ_aux hrows t w (by omega) le_rfl hinv.2.2.1 hd ht st.tiny.P st.tiny.Q
      hinv.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2
    refine ⟨htv, heq⟩

lemma fracRed_eq (n d : Nat) (hd : 0 < d) :
    0 < (fracRed n d).2 ∧ ((fracRed n d).1 : ℝ) / (fracRed n d).2 = (n : ℝ) / d := by
  unfold fracRed
  set g := Nat.gcd n d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n hd
  have hgd : g ∣ d := Nat.gcd_dvd_right n d
  have hgn : g ∣ n := Nat.gcd_dvd_left n d
  have hdg_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd hgd) hg_pos
  refine ⟨hdg_pos, ?_⟩
  have h1 : ((n / g : Nat) : ℝ) * g = n := by exact_mod_cast Nat.div_mul_cancel hgn
  have h2 : ((d / g : Nat) : ℝ) * g = d := by exact_mod_cast Nat.div_mul_cancel hgd
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdg0 : ((d / g : Nat) : ℝ) ≠ 0 := by exact_mod_cast hdg_pos.ne'
  rw [div_eq_div_iff hdg0 hd0]
  calc ((n / g : Nat) : ℝ) * d = ((n / g : Nat) : ℝ) * (((d / g : Nat) : ℝ) * g) := by rw [h2]
    _ = (((n / g : Nat) : ℝ) * g) * (d / g : Nat) := by ring
    _ = (n : ℝ) * (d / g : Nat) := by rw [h1]

lemma le_ceilDiv_mul (a d : Nat) (hd : 0 < d) : a ≤ ((a + d - 1) / d) * d := by
  have hmod := Nat.mod_lt (a + d - 1) hd
  have hdiv := Nat.div_add_mod (a + d - 1) d
  have hcomm : d * ((a + d - 1) / d) = ((a + d - 1) / d) * d := Nat.mul_comm _ _
  omega

lemma Bn_pos : 0 < Bn := by decide
lemma Bd_pos : 0 < Bd := by decide
lemma Rd_pos : 0 < Rd := by decide
lemma SV_pos : 0 < SV := by decide

theorem tinyD_le_Deff (hrows : checkAllRowsOK = true) {st : SweepState} {done todo : List EvItem}
    (hinv : SweepInv st done todo) (wn wd fn fd : Nat)
    (hwd : 0 < wd) (hwn : wn ≤ wd) (hfd : 0 < fd) (t : ℝ)
    (hd : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t) (ht : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd) :
    ((fn : ℝ) / fd) * tbl.tinyD t ((wn : ℝ) / wd) ≤
      ((fn * (st.tiny.P * (wd - wn) + st.tiny.Q * wn) * Bd : Nat) : ℝ) /
        (fd * st.tiny.M * wd * Bn) := by
  have hinfo := checkAllRowsOK_spec hrows
  obtain ⟨htv, hsum_tiny⟩ := (charge_sum_eq_PQ hrows hinv t ((wn : ℝ) / wd) hd ht).2
  have hsum := tinySum_eq_classSum hinfo t ((wn : ℝ) / wd)
  have htb : (Bn : ℝ) / Bd ≤ tbl.tinyB := tinyB_ge_exact
  have hBnR : (0 : ℝ) < Bn := by exact_mod_cast Bn_pos
  have hBdR : (0 : ℝ) < Bd := by exact_mod_cast Bd_pos
  have hwdR : (0 : ℝ) < wd := by exact_mod_cast hwd
  have hfdR : (0 : ℝ) < fd := by exact_mod_cast hfd
  have hMR : (0 : ℝ) < st.tiny.M := by exact_mod_cast htv.2.2
  have hnum_eq : ((st.tiny.P : ℝ) * (1 - (wn : ℝ) / wd) + (st.tiny.Q : ℝ) * ((wn : ℝ) / wd)) =
      ((st.tiny.P * (wd - wn) + st.tiny.Q * wn : Nat) : ℝ) / wd := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hwn]
    field_simp
  have hnum_nonneg : 0 ≤ ((st.tiny.P * (wd - wn) + st.tiny.Q * wn : Nat) : ℝ) := by positivity
  have htb_pos : 0 < (Bn : ℝ) / Bd := div_pos hBnR hBdR
  have htiny_eq : tbl.tinyD t ((wn : ℝ) / wd) =
      ((st.tiny.P * (wd - wn) + st.tiny.Q * wn : Nat) : ℝ) / (st.tiny.M * wd) / tbl.tinyB := by
    unfold Table.tinyD
    rw [hsum, hsum_tiny, ← htv.2.1, hnum_eq]; ring
  rw [htiny_eq]
  have hstep : ((st.tiny.P * (wd - wn) + st.tiny.Q * wn : Nat) : ℝ) / (st.tiny.M * wd) / tbl.tinyB ≤
      ((st.tiny.P * (wd - wn) + st.tiny.Q * wn : Nat) : ℝ) / (st.tiny.M * wd) / ((Bn : ℝ) / Bd) := by
    apply div_le_div_of_nonneg_left (div_nonneg hnum_nonneg (mul_nonneg hMR.le hwdR.le)) htb_pos htb
  have hf_nn : 0 ≤ (fn : ℝ) / fd := div_nonneg (Nat.cast_nonneg _) hfdR.le
  calc ((fn : ℝ) / fd) * (((st.tiny.P * (wd - wn) + st.tiny.Q * wn : Nat) : ℝ) / (st.tiny.M * wd) / tbl.tinyB)
      ≤ ((fn : ℝ) / fd) * (((st.tiny.P * (wd - wn) + st.tiny.Q * wn : Nat) : ℝ) / (st.tiny.M * wd) / ((Bn : ℝ) / Bd)) :=
        mul_le_mul_of_nonneg_left hstep hf_nn
    _ = ((fn * (st.tiny.P * (wd - wn) + st.tiny.Q * wn) * Bd : Nat) : ℝ) / (fd * st.tiny.M * wd * Bn) := by
        push_cast; field_simp

theorem D_eff_le_Dint (tnRaw tdRaw : Nat) (htd : 0 < tdRaw) :
    (tnRaw : ℝ) / tdRaw ≤ (((SV * tnRaw + tdRaw - 1) / tdRaw : Nat) : ℝ) / SV := by
  have hceil := le_ceilDiv_mul (SV * tnRaw) tdRaw htd
  have htdR : (0 : ℝ) < tdRaw := by exact_mod_cast htd
  have hSVR : (0 : ℝ) < SV := by exact_mod_cast SV_pos
  rw [div_le_div_iff₀ htdR hSVR]
  have hmul : ((SV : ℝ) * tnRaw) ≤ ((((SV * tnRaw + tdRaw - 1) / tdRaw : Nat) : ℝ) * tdRaw) := by
    exact_mod_cast hceil
  linarith

theorem w_int_upper_sound (P Q wn wd : Nat) (hwd : 0 < wd) (hwn : wn ≤ wd) :
    let wLo := (SV * wn) / wd
    let wHi := (SV * wn + wd - 1) / wd
    let wUse := if Nat.ble P Q then wHi else wLo
    wUse ≤ SV ∧
    ((wn : ℝ) / wd ≤ (wHi : ℝ) / SV) ∧
    ((P : ℝ) * (1 - (wn : ℝ) / wd) + (Q : ℝ) * ((wn : ℝ) / wd) ≤
      ((P * (SV - wUse) + Q * wUse : Nat) : ℝ) / SV) := by
  intro wLo wHi wUse
  have hwHi_le : wHi ≤ SV := by
    have hlt : SV * wn + wd - 1 < (SV + 1) * wd := by
      have hm : SV * wn ≤ SV * wd := Nat.mul_le_mul_left SV hwn
      have : (SV + 1) * wd = SV * wd + wd := by ring
      omega
    have hdiv := (Nat.div_lt_iff_lt_mul hwd).2 hlt
    omega
  have hwLo_le : wLo ≤ SV := by
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm SV wn]; exact Nat.mul_le_mul_right SV hwn)
  have hwUse_le : wUse ≤ SV := by
    dsimp only [wUse]; split_ifs <;> assumption
  have hwdR : (0 : ℝ) < wd := by exact_mod_cast hwd
  have hSVR : (0 : ℝ) < SV := by exact_mod_cast SV_pos
  have hw_le_hi : (wn : ℝ) / wd ≤ (wHi : ℝ) / SV := by
    rw [div_le_div_iff₀ hwdR hSVR]
    have hc : (SV : ℝ) * wn ≤ (wHi : ℝ) * wd := by exact_mod_cast le_ceilDiv_mul (SV * wn) wd hwd
    linarith
  have hlo_le_w : (wLo : ℝ) / SV ≤ (wn : ℝ) / wd := by
    rw [div_le_div_iff₀ hSVR hwdR]
    have hd : (wLo : ℝ) * wd ≤ SV * wn := by exact_mod_cast Nat.div_mul_le_self (SV * wn) wd
    linarith
  refine ⟨hwUse_le, hw_le_hi, ?_⟩
  have hrhs : ((P * (SV - wUse) + Q * wUse : Nat) : ℝ) / SV =
      (P : ℝ) * (1 - (wUse : ℝ) / SV) + (Q : ℝ) * ((wUse : ℝ) / SV) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hwUse_le]
    field_simp
  rw [hrhs]
  cases hble : Nat.ble P Q
  · have hqp : (Q : ℝ) ≤ P := by
      have : ¬ (P ≤ Q) := fun h => by rw [Nat.ble_eq.mpr h] at hble; cases hble
      exact_mod_cast Nat.le_of_not_le this
    have hu : wUse = wLo := by simp [wUse, hble]
    rw [hu]
    nlinarith [hlo_le_w, hqp]
  · have hpq : (P : ℝ) ≤ Q := by exact_mod_cast Nat.ble_eq.mp hble
    have hu : wUse = wHi := by simp [wUse, hble]
    rw [hu]
    nlinarith [hw_le_hi, hpq]

/-! ## Section 4: Scan, Row & Chunk Soundness -/

lemma listCapInt_ofFn (ents : List (Nat × Nat × Nat)) (m : Fin ents.length → Nat) :
    listCapInt ents (List.ofFn m) = ∑ i : Fin ents.length, (m i : ℝ) * ((ents[i].1 : ℝ) / ents[i].2.1) := by
  induction ents with
  | nil => simp [listCapInt]
  | cons a rest ih =>
    rw [List.ofFn_succ, listCapInt]
    change _ = ∑ i : Fin (rest.length + 1), _
    rw [Fin.sum_univ_succ]
    simp [ih]

lemma listValNat_ofFn (ents : List (Nat × Nat × Nat)) (m : Fin ents.length → Nat) :
    (listValNat ents (List.ofFn m) : ℝ) = ∑ i : Fin ents.length, (m i : ℝ) * (ents[i].2.2 : ℝ) := by
  induction ents with
  | nil => simp [listValNat]
  | cons a rest ih =>
    rw [List.ofFn_succ, listValNat]
    change _ = ∑ i : Fin (rest.length + 1), _
    rw [Fin.sum_univ_succ]
    push_cast
    simp [ih]

lemma listCapEx_ofFn (ents : List (Nat × Nat × Nat × Nat)) (m : Fin ents.length → Nat) :
    listCapEx ents (List.ofFn m) = ∑ i : Fin ents.length, (m i : ℝ) * ((ents[i].1 : ℝ) / ents[i].2.1) := by
  induction ents with
  | nil => simp [listCapEx]
  | cons a rest ih =>
    rw [List.ofFn_succ, listCapEx]
    change _ = ∑ i : Fin (rest.length + 1), _
    rw [Fin.sum_univ_succ]
    simp [ih]

lemma listValEx_ofFn (ents : List (Nat × Nat × Nat × Nat)) (m : Fin ents.length → Nat) :
    listValEx ents (List.ofFn m) = ∑ i : Fin ents.length, (m i : ℝ) * ((ents[i].2.2.1 : ℝ) / ents[i].2.2.2) := by
  induction ents with
  | nil => simp [listValEx]
  | cons a rest ih =>
    rw [List.ofFn_succ, listValEx]
    change _ = ∑ i : Fin (rest.length + 1), _
    rw [Fin.sum_univ_succ]
    simp [ih]

def DomInt (lastS : ℝ) (bestV : Nat) (acc : List (Nat × Nat × Nat)) : Prop :=
  (∀ e ∈ acc, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 ≤ lastS) ∧
  (0 < bestV → ∃ e ∈ acc, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 ≤ lastS ∧ e.2.2 = bestV)

lemma domInt_nil : DomInt 0 0 [] :=
  ⟨fun _ h => by simp at h, fun h => by omega⟩

lemma domInt_mono {lastS lastS' : ℝ} {bestV : Nat} {acc : List (Nat × Nat × Nat)}
    (h : DomInt lastS bestV acc) (hle : lastS ≤ lastS') : DomInt lastS' bestV acc :=
  ⟨fun e he => let ⟨a, b, c⟩ := h.1 e he; ⟨a, b, le_trans c hle⟩,
   fun hb => let ⟨e, he, a, b, c, d⟩ := h.2 hb; ⟨e, he, a, b, le_trans c hle, d⟩⟩

lemma pushInt1_sub (Dint sn sd pNum pDen bestV : Nat) (acc : List (Nat × Nat × Nat)) :
    ∀ e ∈ acc, e ∈ (pushInt1 Dint sn sd pNum pDen bestV acc).2 := by
  intro e he
  unfold pushInt1
  cases Nat.ble (pNum * sd) (pDen * (bestV * sd + Dint * sn)) <;> simp [he]

lemma pushIntCap_sub (capN capD Dint sn sd pNum pDen bestV : Nat) (acc : List (Nat × Nat × Nat)) :
    ∀ e ∈ acc, e ∈ (pushIntCap capN capD Dint sn sd pNum pDen bestV acc).2 := by
  intro e he
  unfold pushIntCap
  cases Nat.blt (sn * capD) (capN * sd)
  · exact he
  · exact pushInt1_sub Dint sn sd pNum pDen bestV acc e he

lemma pushInt1_spec (Dint sn sd pNum pDen bestV : Nat) (acc : List (Nat × Nat × Nat))
    (hsn : 0 < sn) (hsd : 0 < sd) (hpDen : 0 < pDen)
    {lastS : ℝ} (hlast : lastS ≤ (sn : ℝ) / sd) (hdom : DomInt lastS bestV acc) :
    let res := pushInt1 Dint sn sd pNum pDen bestV acc
    DomInt ((sn : ℝ) / sd) res.1 res.2 ∧
    ∀ (x_size w_x : ℝ), (sn : ℝ) / sd < x_size → w_x ≤ (pNum : ℝ) / ((pDen : ℝ) * SV) →
      w_x ≤ ((Dint : ℝ) / SV) * x_size ∨
      ∃ e ∈ res.2, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 < x_size ∧
        w_x - ((Dint : ℝ) / SV) * x_size ≤ (e.2.2 : ℝ) / SV := by
  dsimp only
  unfold pushInt1
  have hsdR : (0 : ℝ) < sd := by exact_mod_cast hsd
  have hpDenR : (0 : ℝ) < pDen := by exact_mod_cast hpDen
  have hSVR : (0 : ℝ) < SV := by exact_mod_cast SV_pos
  have hDint_nn : (0 : ℝ) ≤ (Dint : ℝ) / SV := by positivity
  cases hble : Nat.ble (pNum * sd) (pDen * (bestV * sd + Dint * sn))
  · dsimp only
    have hgt : pDen * (bestV * sd + Dint * sn) < pNum * sd := by
      have hn : ¬ (pNum * sd ≤ pDen * (bestV * sd + Dint * sn)) := fun h => by
        rw [Nat.ble_eq.mpr h] at hble; cases hble
      omega
    have hmd_pos : 0 < pDen * sd := Nat.mul_pos hpDen hsd
    have hge : pDen * Dint * sn ≤ pNum * sd := by
      have : pDen * Dint * sn = pDen * (Dint * sn) := by ring
      have : pDen * (Dint * sn) ≤ pDen * (bestV * sd + Dint * sn) :=
        Nat.mul_le_mul_left pDen (Nat.le_add_left _ _)
      omega
    set vNew := (pNum * sd - pDen * Dint * sn + (pDen * sd) - 1) / (pDen * sd)
    have hceil := le_ceilDiv_mul (pNum * sd - pDen * Dint * sn) (pDen * sd) hmd_pos
    change pNum * sd - pDen * Dint * sn ≤ vNew * (pDen * sd) at hceil
    have hnat : pNum * sd ≤ vNew * (pDen * sd) + pDen * Dint * sn := by omega
    have hreal : (pNum : ℝ) * sd ≤ (vNew : ℝ) * (pDen * sd) + pDen * Dint * sn := by
      exact_mod_cast hnat
    have hdom' : DomInt ((sn : ℝ) / sd) vNew ((sn, sd, vNew) :: acc) := by
      refine ⟨fun e he => ?_, fun _ => ⟨(sn, sd, vNew), by simp, hsn, hsd, le_rfl, rfl⟩⟩
      rcases List.mem_cons.1 he with rfl | he'
      · exact ⟨hsn, hsd, le_rfl⟩
      · have h0 := hdom.1 e he'
        exact ⟨h0.1, h0.2.1, le_trans h0.2.2 hlast⟩
    refine ⟨hdom', fun x_size w_x hx_gt hwx => Or.inr ⟨(sn, sd, vNew), by simp, hsn, hsd, hx_gt, ?_⟩⟩
    have h1 : (pNum : ℝ) / ((pDen : ℝ) * SV) ≤ (vNew : ℝ) / SV + ((Dint : ℝ) / SV) * ((sn : ℝ) / sd) := by
      rw [div_le_iff₀ (mul_pos hpDenR hSVR)]
      have h2 : ((vNew : ℝ) / SV + ((Dint : ℝ) / SV) * ((sn : ℝ) / sd)) * ((pDen : ℝ) * SV) =
          ((vNew : ℝ) * (pDen * sd) + pDen * Dint * sn) / sd := by
        field_simp
      rw [h2, le_div_iff₀ hsdR]
      exact hreal
    have h3 : ((Dint : ℝ) / SV) * ((sn : ℝ) / sd) ≤ ((Dint : ℝ) / SV) * x_size :=
      mul_le_mul_of_nonneg_left hx_gt.le hDint_nn
    linarith
  · dsimp only
    refine ⟨domInt_mono hdom hlast, fun x_size w_x hx_gt hwx => ?_⟩
    have hleN : pNum * sd ≤ pDen * (bestV * sd + Dint * sn) := Nat.ble_eq.mp hble
    have hleR : (pNum : ℝ) * sd ≤ (pDen : ℝ) * ((bestV : ℝ) * sd + (Dint : ℝ) * sn) := by
      exact_mod_cast hleN
    have hbound : (pNum : ℝ) / ((pDen : ℝ) * SV) ≤ (bestV : ℝ) / SV + ((Dint : ℝ) / SV) * ((sn : ℝ) / sd) := by
      rw [div_le_iff₀ (mul_pos hpDenR hSVR)]
      have h2 : ((bestV : ℝ) / SV + ((Dint : ℝ) / SV) * ((sn : ℝ) / sd)) * ((pDen : ℝ) * SV) =
          ((pDen : ℝ) * ((bestV : ℝ) * sd + (Dint : ℝ) * sn)) / sd := by
        field_simp
      rw [h2, le_div_iff₀ hsdR]
      exact hleR
    have h3 : ((Dint : ℝ) / SV) * ((sn : ℝ) / sd) ≤ ((Dint : ℝ) / SV) * x_size :=
      mul_le_mul_of_nonneg_left hx_gt.le hDint_nn
    rcases Nat.eq_zero_or_pos bestV with hb0 | hbpos
    · left; rw [hb0, Nat.cast_zero, zero_div, zero_add] at hbound; linarith
    · right
      obtain ⟨e, he, ha, hb, hc, hd⟩ := hdom.2 hbpos
      refine ⟨e, he, ha, hb, lt_of_le_of_lt (le_trans hc hlast) hx_gt, ?_⟩
      rw [hd]; linarith

lemma pushIntCap_spec (capN capD Dint sn sd pNum pDen bestV : Nat) (acc : List (Nat × Nat × Nat))
    (hcapD : 0 < capD) (hsn : 0 < sn) (hsd : 0 < sd) (hpDen : 0 < pDen)
    {lastS : ℝ} (hlast : lastS ≤ (sn : ℝ) / sd) (hdom : DomInt lastS bestV acc) :
    let res := pushIntCap capN capD Dint sn sd pNum pDen bestV acc
    ∀ (x_size w_x : ℝ), (sn : ℝ) / sd < x_size → x_size ≤ (capN : ℝ) / capD →
      w_x ≤ (pNum : ℝ) / ((pDen : ℝ) * SV) →
      w_x ≤ ((Dint : ℝ) / SV) * x_size ∨
      ∃ e ∈ res.2, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 < x_size ∧
        w_x - ((Dint : ℝ) / SV) * x_size ≤ (e.2.2 : ℝ) / SV := by
  dsimp only
  unfold pushIntCap
  intro x_size w_x hx_gt hx_cap hwx
  have hsdR : (0 : ℝ) < sd := by exact_mod_cast hsd
  have hcapDR : (0 : ℝ) < capD := by exact_mod_cast hcapD
  have hlt : sn * capD < capN * sd := by
    have hreal : (sn : ℝ) / sd < (capN : ℝ) / capD := lt_of_lt_of_le hx_gt hx_cap
    rw [div_lt_div_iff₀ hsdR hcapDR] at hreal
    exact_mod_cast hreal
  have hbl : Nat.blt (sn * capD) (capN * sd) = true := Nat.ble_eq.mpr hlt
  rw [hbl]; dsimp only
  exact (pushInt1_spec Dint sn sd pNum pDen bestV acc hsn hsd hpDen hlast hdom).2 x_size w_x hx_gt hwx

def DomEx (lastS : ℝ) (bestN bestD : Nat) (acc : List (Nat × Nat × Nat × Nat)) : Prop :=
  0 < bestD ∧
  (∀ e ∈ acc, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ (e.1 : ℝ) / e.2.1 ≤ lastS) ∧
  (0 < bestN → ∃ e ∈ acc, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ (e.1 : ℝ) / e.2.1 ≤ lastS ∧
    (e.2.2.1 : ℝ) / e.2.2.2 = (bestN : ℝ) / bestD)

lemma domEx_init : DomEx 0 0 1 [] :=
  ⟨by decide, fun _ h => by simp at h, fun h => by omega⟩

lemma domEx_mono {lastS lastS' : ℝ} {bestN bestD : Nat} {acc : List (Nat × Nat × Nat × Nat)}
    (h : DomEx lastS bestN bestD acc) (hle : lastS ≤ lastS') : DomEx lastS' bestN bestD acc :=
  ⟨h.1,
   fun e he => let ⟨a, b, c, d⟩ := h.2.1 e he; ⟨a, b, c, le_trans d hle⟩,
   fun hb => let ⟨e, he, a, b, c, d, eqv⟩ := h.2.2 hb; ⟨e, he, a, b, c, le_trans d hle, eqv⟩⟩

lemma pushSurpEx_sub (capN capD Dn Dd sn sd hn hd : Nat)
    (accSt : Nat × Nat × List (Nat × Nat × Nat × Nat)) :
    ∀ e ∈ accSt.2.2, e ∈ (pushSurpEx capN capD Dn Dd sn sd hn hd accSt).2.2 := by
  intro e he
  rcases accSt with ⟨bN, bD, acc⟩
  unfold pushSurpEx
  dsimp only
  cases Nat.blt (sn * capD) (capN * sd) && Nat.blt (sn * hd * Dn) (hn * sd * Dd)
  · exact he
  · dsimp only
    cases Nat.blt (bN * (hd * sd * Dd)) ((hn * sd * Dd - sn * hd * Dn) * bD) <;> simp [he]

lemma pushSurpEx_spec (capN capD Dn Dd sn sd hn hd : Nat)
    (bestN bestD : Nat) (acc : List (Nat × Nat × Nat × Nat))
    (hcapD : 0 < capD) (hDd : 0 < Dd) (hsn : 0 < sn) (hsd : 0 < sd) (hhd : 0 < hd)
    {lastS : ℝ} (hlast : lastS ≤ (sn : ℝ) / sd) (hdom : DomEx lastS bestN bestD acc) :
    let res := pushSurpEx capN capD Dn Dd sn sd hn hd (bestN, bestD, acc)
    DomEx ((sn : ℝ) / sd) res.1 res.2.1 res.2.2 ∧
    ∀ (x_size w_x : ℝ), (sn : ℝ) / sd < x_size → x_size ≤ (capN : ℝ) / capD →
      w_x ≤ (hn : ℝ) / hd →
      w_x ≤ ((Dn : ℝ) / Dd) * x_size ∨
      ∃ e ∈ res.2.2, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ (e.1 : ℝ) / e.2.1 < x_size ∧
        w_x - ((Dn : ℝ) / Dd) * x_size ≤ (e.2.2.1 : ℝ) / e.2.2.2 := by
  dsimp only
  unfold pushSurpEx
  dsimp only
  have hsdR : (0 : ℝ) < sd := by exact_mod_cast hsd
  have hDdR : (0 : ℝ) < Dd := by exact_mod_cast hDd
  have hhdR : (0 : ℝ) < hd := by exact_mod_cast hhd
  have hcapDR : (0 : ℝ) < capD := by exact_mod_cast hcapD
  have hDn_nn : (0 : ℝ) ≤ (Dn : ℝ) / Dd := by positivity
  by_cases hcond : sn * capD < capN * sd ∧ sn * hd * Dn < hn * sd * Dd
  · have hbl1 : (Nat.blt (sn * capD) (capN * sd) && Nat.blt (sn * hd * Dn) (hn * sd * Dd)) = true := by
      simp [Nat.blt, Nat.ble_eq, hcond.1, hcond.2]
    rw [hbl1]; dsimp only
    set surpN := hn * sd * Dd - sn * hd * Dn
    set surpD := hd * sd * Dd
    have hsurpD_pos : 0 < surpD := Nat.mul_pos (Nat.mul_pos hhd hsd) hDd
    have hsurpD_R : (0 : ℝ) < surpD := by exact_mod_cast hsurpD_pos
    have hsurpN_pos : 0 < surpN := by omega
    have hbDR : (0 : ℝ) < bestD := by exact_mod_cast hdom.1
    have hsurp_eq : (surpN : ℝ) / surpD = (hn : ℝ) / hd - ((Dn : ℝ) / Dd) * ((sn : ℝ) / sd) := by
      dsimp only [surpN, surpD]
      rw [Nat.cast_sub (by omega)]
      push_cast; field_simp
    have hx_bound : ∀ (x_size w_x : ℝ), (sn : ℝ) / sd < x_size → w_x ≤ (hn : ℝ) / hd →
        w_x - ((Dn : ℝ) / Dd) * x_size ≤ (surpN : ℝ) / surpD := by
      intro x_size w_x hx_gt hwx
      have h3 : ((Dn : ℝ) / Dd) * ((sn : ℝ) / sd) ≤ ((Dn : ℝ) / Dd) * x_size :=
        mul_le_mul_of_nonneg_left hx_gt.le hDn_nn
      linarith [hsurp_eq]
    cases hcmp : Nat.blt (bestN * surpD) (surpN * bestD)
    · dsimp only
      have hge_nat : surpN * bestD ≤ bestN * surpD := by
        have hn' : ¬ (bestN * surpD < surpN * bestD) := fun hl => by
          rw [Nat.blt_eq.mpr hl] at hcmp; cases hcmp
        omega
      have hsurp_le_best : (surpN : ℝ) / surpD ≤ (bestN : ℝ) / bestD := by
        rw [div_le_div_iff₀ hsurpD_R hbDR]; exact_mod_cast hge_nat
      have hbN_pos : 0 < bestN := by
        have hpos : 0 < surpN * bestD := Nat.mul_pos hsurpN_pos hdom.1
        by_contra hb0
        have hb0' : bestN = 0 := by omega
        rw [hb0', Nat.zero_mul] at hge_nat; omega
      refine ⟨domEx_mono hdom hlast, fun x_size w_x hx_gt _ hwx => Or.inr ?_⟩
      obtain ⟨e, he, ha, hb, hc, hd, eqv⟩ := hdom.2.2 hbN_pos
      refine ⟨e, he, ha, hb, hc, lt_of_le_of_lt (le_trans hd hlast) hx_gt, ?_⟩
      rw [eqv]
      exact le_trans (hx_bound x_size w_x hx_gt hwx) hsurp_le_best
    · dsimp only
      have hdom' : DomEx ((sn : ℝ) / sd) surpN surpD ((sn, sd, surpN, surpD) :: acc) := by
        refine ⟨hsurpD_pos, fun e he => ?_, fun _ => ⟨(sn, sd, surpN, surpD), by simp, hsn, hsd, hsurpD_pos, le_rfl, rfl⟩⟩
        rcases List.mem_cons.1 he with rfl | he'
        · exact ⟨hsn, hsd, hsurpD_pos, le_rfl⟩
        · have h0 := hdom.2.1 e he'
          exact ⟨h0.1, h0.2.1, h0.2.2.1, le_trans h0.2.2.2 hlast⟩
      refine ⟨hdom', fun x_size w_x hx_gt _ hwx => Or.inr ⟨(sn, sd, surpN, surpD), by simp, hsn, hsd, hsurpD_pos, hx_gt, hx_bound x_size w_x hx_gt hwx⟩⟩
  · have hbl_false : (Nat.blt (sn * capD) (capN * sd) && Nat.blt (sn * hd * Dn) (hn * sd * Dd)) = false := by
      cases hb1 : Nat.blt (sn * capD) (capN * sd) <;> cases hb2 : Nat.blt (sn * hd * Dn) (hn * sd * Dd)
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨Nat.ble_eq.mp hb1, Nat.ble_eq.mp hb2⟩ hcond
    rw [hbl_false]; dsimp only
    refine ⟨domEx_mono hdom hlast, fun x_size w_x hx_gt hx_cap hwx => ?_⟩
    have hlt_nat : sn * capD < capN * sd := by
      have hreal : (sn : ℝ) / sd < (capN : ℝ) / capD := lt_of_lt_of_le hx_gt hx_cap
      rw [div_lt_div_iff₀ hsdR hcapDR] at hreal
      exact_mod_cast hreal
    have hhn_le : hn * sd * Dd ≤ sn * hd * Dn := by
      by_contra hn_gt; exact hcond ⟨hlt_nat, by omega⟩
    have hhn_R : (hn : ℝ) / hd ≤ ((Dn : ℝ) / Dd) * ((sn : ℝ) / sd) := by
      rw [div_mul_div_comm, div_le_div_iff₀ hhdR (mul_pos hDdR hsdR)]
      have hcast : (hn : ℝ) * (Dd * sd) ≤ Dn * sn * hd := by exact_mod_cast (by nlinarith : hn * (Dd * sd) ≤ Dn * sn * hd)
      linarith
    have h3 : ((Dn : ℝ) / Dd) * ((sn : ℝ) / sd) ≤ ((Dn : ℝ) / Dd) * x_size :=
      mul_le_mul_of_nonneg_left hx_gt.le hDn_nn
    left; linarith

lemma scanBlockInt_seen_mono (r : DualRow) (wLo wHi Dint : Nat) :
    ∀ cs bU aU bG aG sK sA,
    let res := scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA
    (res.1 = true → sK = true ∨ ∃ c ∈ cs, c.j = r.k ∧ checkThrClass r c = true) ∧
    (res.2.1 = true → sA = true ∨ ∃ c ∈ cs, 0 < r.anc ∧ c.j = r.anc ∧ checkAncClass r c = true)
  | [], bU, aU, bG, aG, sK, sA => by
    simp [scanBlockInt]
  | c :: cs, bU, aU, bG, aG, sK, sA => by
    rcases c with ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩
    dsimp only [scanBlockInt]
    cases hlt : Nat.blt r.k j
    · dsimp only
      cases heq : Nat.beq j r.k
      · dsimp only
        cases hanc : Nat.blt 0 r.anc && Nat.beq j r.anc
        · dsimp only
          refine ⟨fun h1 => Or.elim ((scanBlockInt_seen_mono r wLo wHi Dint cs _ _ bG aG sK sA).1 h1)
              Or.inl (fun ⟨c', hc', h⟩ => Or.inr ⟨c', by simp [hc'], h⟩),
            fun h2 => Or.elim ((scanBlockInt_seen_mono r wLo wHi Dint cs _ _ bG aG sK sA).2 h2)
              Or.inl (fun ⟨c', hc', h⟩ => Or.inr ⟨c', by simp [hc'], h⟩)⟩
        · dsimp only
          simp only [Bool.and_eq_true, Nat.blt, Nat.ble_eq, Nat.beq_eq] at hanc
          cases hca : checkAncClass r ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩
          · simp
          · dsimp only
            refine ⟨fun h1 => Or.elim ((scanBlockInt_seen_mono r wLo wHi Dint cs _ _ bG aG sK true).1 h1)
                Or.inl (fun ⟨c', hc', h⟩ => Or.inr ⟨c', by simp [hc'], h⟩),
              fun _ => Or.inr ⟨⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩, by simp, hanc.1, hanc.2, hca⟩⟩
      · dsimp only
        have hjrk : j = r.k := Nat.eq_of_beq_eq_true heq
        cases hct : checkThrClass r ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩
        · simp
        · dsimp only
          cases h342 : Nat.ble r.k 342 <;> dsimp only
          · refine ⟨fun _ => Or.inr ⟨⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩, by simp, hjrk, hct⟩,
              fun h2 => Or.elim ((scanBlockInt_seen_mono r wLo wHi Dint cs _ _ 0 _ true sA).2 h2)
                Or.inl (fun ⟨c', hc', h⟩ => Or.inr ⟨c', by simp [hc'], h⟩)⟩
          · refine ⟨fun _ => Or.inr ⟨⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩, by simp, hjrk, hct⟩,
              fun h2 => Or.elim ((scanBlockInt_seen_mono r wLo wHi Dint cs _ _ 0 _ true sA).2 h2)
                Or.inl (fun ⟨c', hc', h⟩ => Or.inr ⟨c', by simp [hc'], h⟩)⟩
    · dsimp only
      cases hby : Nat.blt (bjn * r.yd) (r.yn * bjd)
      · simp
      · dsimp only
        refine ⟨fun h1 => Or.elim ((scanBlockInt_seen_mono r wLo wHi Dint cs _ _ _ _ sK sA).1 h1)
            Or.inl (fun ⟨c', hc', h⟩ => Or.inr ⟨c', by simp [hc'], h⟩),
          fun h2 => Or.elim ((scanBlockInt_seen_mono r wLo wHi Dint cs _ _ _ _ sK sA).2 h2)
            Or.inl (fun ⟨c', hc', h⟩ => Or.inr ⟨c', by simp [hc'], h⟩)⟩

lemma scanBlocksInt_meta (r : DualRow) (wLo wHi Dint : Nat) :
    ∀ blocks bU aU bG aG sK sA,
    let res := scanBlocksInt r wLo wHi Dint blocks bU aU bG aG sK sA
    (res.1 = true → sK = true ∨ ∃ c ∈ flatCls blocks, c.j = r.k ∧ checkThrClass r c = true) ∧
    (res.2.1 = true → sA = true ∨ ∃ c ∈ flatCls blocks, 0 < r.anc ∧ c.j = r.anc ∧ checkAncClass r c = true)
  | [], bU, aU, bG, aG, sK, sA => by
    simp [scanBlocksInt, flatCls]
  | (minJ, cs) :: rest, bU, aU, bG, aG, sK, sA => by
    have hb := scanBlockInt_seen_mono r wLo wHi Dint cs bU aU bG aG sK sA
    dsimp only [scanBlocksInt]
    have ih := scanBlocksInt_meta r wLo wHi Dint rest
      (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).2.2.1
      (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).2.2.2.1
      (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).2.2.2.2.1
      (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).2.2.2.2.2
      (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).1
      (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).2.1
    refine ⟨?_, ?_⟩
    · intro h1
      rcases ih.1 h1 with hsK' | ⟨c, hc, h⟩
      · rcases hb.1 hsK' with hsK | ⟨c, hc, h⟩
        · exact Or.inl hsK
        · exact Or.inr ⟨c, by simp only [flatCls, List.flatMap_cons, List.mem_append]; left; exact hc, h⟩
      · exact Or.inr ⟨c, by simp only [flatCls, List.flatMap_cons, List.mem_append]; right; exact hc, h⟩
    · intro h2
      rcases ih.2 h2 with hsA' | ⟨c, hc, h⟩
      · rcases hb.2 hsA' with hsA | ⟨c, hc, h⟩
        · exact Or.inl hsA
        · exact Or.inr ⟨c, by simp only [flatCls, List.flatMap_cons, List.mem_append]; left; exact hc, h⟩
      · exact Or.inr ⟨c, by simp only [flatCls, List.flatMap_cons, List.mem_append]; right; exact hc, h⟩

lemma initClassValid_pos (hrows : checkAllRowsOK = true) {c : ClassSt} (hcv : initClassValid c) :
    0 < c.bjn ∧ 0 < c.bjd ∧ 0 < c.ubn ∧ 0 < c.ubd ∧
    (c.bjn : ℝ) / c.bjd = tbl.b c.j ∧ (c.ubn : ℝ) / c.ubd = tbl.ub c.j := by
  have hinfo := checkAllRowsOK_spec hrows
  have hb := hinfo.bPos (bL.getD c.j (0, 1)) (getD_mem (by rw [hinfo.bLen]; have := hcv.2.1; omega))
  have hub := hinfo.bPos (bL.getD (c.j - 1) (0, 1)) (getD_mem (by rw [hinfo.bLen]; have := hcv.1; have := hcv.2.1; omega))
  have hbEq := hcv.2.2.1
  have hubEq := hcv.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hbEq] at hb; exact hb.2.1
  · rw [← hbEq] at hb; exact hb.1
  · rw [← hubEq] at hub; exact hub.2.1
  · rw [← hubEq] at hub; exact hub.1
  · show (c.bjn : ℝ) / c.bjd = q (bL.getD c.j (0, 1))
    rw [← hbEq]; rfl
  · show (c.ubn : ℝ) / c.ubd = q (bL.getD (c.j - 1) (0, 1))
    rw [← hubEq]; rfl

lemma tbl_d_eq_of_initClassValid (hrows : checkAllRowsOK = true) {c : ClassSt} (hcv : initClassValid c)
    (h342 : c.j ≤ 342) : tbl.d c.j = (c.dn : ℝ) / c.dd := by
  have hinfo := checkAllRowsOK_spec hrows
  have hrok := (hinfo.rowOKAll c.j hcv.1 (by omega)).1
  obtain ⟨hD, hnd, _, hall⟩ := rowOK_parts hrok
  obtain ⟨hdd, hdn, _, _⟩ := hcv.2.2.2.2.2.2.1 h342
  show (if 2 ≤ c.j ∧ c.j ≤ 342 then lookup (classRow c.j).2 2 else 1) = _
  rw [ite_eq_left ⟨hcv.1, h342⟩, hdd, hdn]
  exact lookup_two_eq_dNum_aux (classRow c.j).1 hD (classRow c.j).2 hnd hall

lemma chkBasicRow_facts (r : DualRow) (prevYn prevYd fn fd : Nat) (todo : List EvItem)
    (h : checkBasicRow r prevYn prevYd fn fd todo = true) :
    0 < r.xd ∧ 0 < r.yd ∧ 0 < r.ud ∧ 0 < r.vd ∧ 0 < r.wd ∧ 0 < fd ∧
    r.xn * r.yd < r.yn * r.xd ∧
    r.xn * prevYd = prevYn * r.xd ∧
    2 * r.yn ≤ r.yd ∧
    r.un * r.vd ≤ r.vn * r.ud ∧
    r.vn ≤ r.vd ∧ r.wn ≤ r.wd ∧ fd ≤ fn ∧
    (∀ ev ∈ todo.head?, r.yn * ev.bpd ≤ ev.bpn * r.yd) ∧
    (r.k = 904 ∨ (2 ≤ r.k ∧ r.k ≤ 903)) ∧
    (0 < r.anc → 2 ≤ r.anc ∧ r.anc ≤ 342 ∧ r.anc < r.k ∧ 3 * r.yn ≤ r.yd) := by
  unfold checkBasicRow at h
  simp only [Bool.and_eq_true, Nat.blt, Nat.ble_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hxd, hyd⟩, hud⟩, hvd⟩, hwd⟩, hfd⟩, hxy⟩, hprev⟩, h2y⟩, huv⟩, hv1⟩, hw1⟩, hf1⟩, htodo⟩, hk⟩, hanc⟩
  refine ⟨hxd, hyd, hud, hvd, hwd, hfd, hxy, hprev, h2y, huv, hv1, hw1, hf1, ?_, ?_, ?_⟩
  · intro ev hev
    cases todo with
    | nil => cases hev
    | cons a _ =>
      simp only [List.head?, Option.mem_def, Option.some.injEq] at hev
      rcases hev with rfl
      exact Nat.ble_eq.mp htodo
  · cases h904 : Nat.beq r.k 904
    · rw [h904] at hk; right
      simpa only [Bool.and_eq_true, Nat.ble_eq] using hk
    · left; exact Nat.eq_of_beq_eq_true h904
  · intro hpos
    have hb : (Nat.succ 0).ble r.anc = true := Nat.ble_eq.mpr hpos
    rw [hb] at hanc
    have ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ : ((2 ≤ r.anc ∧ r.anc ≤ 342) ∧ r.anc.succ ≤ r.k) ∧ 3 * r.yn ≤ r.yd := by
      simpa only [Bool.and_eq_true, Nat.ble_eq] using hanc
    exact ⟨h1, h2, h3, h4⟩

lemma chkThrClass_facts (hrows : checkAllRowsOK = true) (r : DualRow) {c : ClassSt}
    (hcv : initClassValid c) (h : checkThrClass r c = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hxpos : 0 < r.xd) (hypos : 0 < r.yd) (hupos : 0 < r.ud) (hvpos : 0 < r.vd) (hwpos : 0 < r.wd)
    (hwn : r.wn ≤ r.wd) :
    tbl.b c.j < t ∧ t ≤ tbl.ub c.j ∧
    ((c.bjn : ℝ) / c.bjd ≤ (r.xn : ℝ) / r.xd) ∧ ((r.yn : ℝ) / r.yd ≤ (c.ubn : ℝ) / c.ubd) ∧
    (c.j = r.k → r.k ≤ 342 →
      1 ≤ (1 + tbl.d c.j) * ((r.un : ℝ) / r.ud) + (1 - tbl.d c.j) * ((r.wn : ℝ) / r.wd) ∧
      1 ≤ tbl.d c.j * ((r.un : ℝ) / r.ud) + ((r.vn : ℝ) / r.vd) ∧
      1 ≤ (1 - tbl.d c.j) * ((r.vn : ℝ) / r.vd) + 2 * tbl.d c.j * ((r.un : ℝ) / r.ud) +
        tbl.d c.j * (1 - (r.wn : ℝ) / r.wd)) := by
  have hp := initClassValid_pos hrows hcv
  unfold checkThrClass at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨⟨hb, hu⟩, hdual⟩
  have hbx : (c.bjn : ℝ) / c.bjd ≤ (r.xn : ℝ) / r.xd := by
    rw [div_le_div_iff₀ (by exact_mod_cast hp.2.1) (by exact_mod_cast hxpos)]
    exact_mod_cast hb
  have hyu : (r.yn : ℝ) / r.yd ≤ (c.ubn : ℝ) / c.ubd := by
    rw [div_le_div_iff₀ (by exact_mod_cast hypos) (by exact_mod_cast hp.2.2.2.1)]
    exact_mod_cast hu
  refine ⟨by rw [← hp.2.2.2.2.1]; exact lt_of_le_of_lt hbx ht_lo,
          by rw [← hp.2.2.2.2.2]; exact le_trans ht_hi.le hyu,
          hbx, hyu, ?_⟩
  intro hjk hr342
  have hble : Nat.ble r.k 342 = true := Nat.ble_eq.mpr hr342
  rw [hble] at hdual
  simp only [Bool.and_eq_true, Nat.blt, Nat.ble_eq] at hdual
  rcases hdual with ⟨⟨⟨⟨hdd_pos, hdn_le⟩, hd1⟩, hd2⟩, hd3⟩
  have hcj342 : c.j ≤ 342 := by omega
  rw [tbl_d_eq_of_initClassValid hrows hcv hcj342]
  have hddR : (0 : ℝ) < c.dd := by exact_mod_cast hdd_pos
  have hudR : (0 : ℝ) < r.ud := by exact_mod_cast hupos
  have hvdR : (0 : ℝ) < r.vd := by exact_mod_cast hvpos
  have hwdR : (0 : ℝ) < r.wd := by exact_mod_cast hwpos
  have hhd1 : (c.dd : ℝ) * r.ud * r.wd ≤
      (c.dd + c.dn) * r.un * r.wd + (c.dd - c.dn) * r.wn * r.ud := by
    have hnat : ((c.dd * r.ud * r.wd : Nat) : ℝ) ≤
        (((c.dd + c.dn) * r.un * r.wd + (c.dd - c.dn) * r.wn * r.ud : Nat) : ℝ) := by exact_mod_cast hd1
    push_cast [Nat.cast_sub hdn_le] at hnat ⊢; linarith
  have hhd2 : (c.dd : ℝ) * r.ud * r.vd ≤ (c.dn : ℝ) * r.un * r.vd + c.dd * r.vn * r.ud := by
    have hnat : ((c.dd * r.ud * r.vd : Nat) : ℝ) ≤
        ((c.dn * r.un * r.vd + c.dd * r.vn * r.ud : Nat) : ℝ) := by exact_mod_cast hd2
    push_cast at hnat; linarith
  have hhd3 : (c.dd : ℝ) * r.vd * r.ud * r.wd ≤
      (c.dd - c.dn) * r.vn * r.ud * r.wd + 2 * c.dn * r.un * r.vd * r.wd +
        c.dn * (r.wd - r.wn) * r.vd * r.ud := by
    have hnat : ((c.dd * r.vd * r.ud * r.wd : Nat) : ℝ) ≤
        (((c.dd - c.dn) * r.vn * r.ud * r.wd + 2 * c.dn * r.un * r.vd * r.wd +
          c.dn * (r.wd - r.wn) * r.vd * r.ud : Nat) : ℝ) := by exact_mod_cast hd3
    push_cast [Nat.cast_sub hdn_le, Nat.cast_sub hwn] at hnat ⊢; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [show (1 + (c.dn : ℝ) / c.dd) * ((r.un : ℝ) / r.ud) + (1 - (c.dn : ℝ) / c.dd) * ((r.wn : ℝ) / r.wd) =
        ((c.dd + c.dn) * r.un * r.wd + (c.dd - c.dn) * r.wn * r.ud) / (c.dd * r.ud * r.wd) by field_simp]
    rw [one_le_div (by positivity)]; exact hhd1
  · rw [show ((c.dn : ℝ) / c.dd) * ((r.un : ℝ) / r.ud) + ((r.vn : ℝ) / r.vd) =
        (c.dn * r.un * r.vd + c.dd * r.vn * r.ud) / (c.dd * r.ud * r.vd) by field_simp]
    rw [one_le_div (by positivity)]; exact hhd2
  · rw [show (1 - (c.dn : ℝ) / c.dd) * ((r.vn : ℝ) / r.vd) +
        2 * ((c.dn : ℝ) / c.dd) * ((r.un : ℝ) / r.ud) + ((c.dn : ℝ) / c.dd) * (1 - (r.wn : ℝ) / r.wd) =
        ((c.dd - c.dn) * r.vn * r.ud * r.wd + 2 * c.dn * r.un * r.vd * r.wd +
          c.dn * (r.wd - r.wn) * r.vd * r.ud) / (c.dd * r.vd * r.ud * r.wd) by field_simp]
    rw [one_le_div (by positivity)]; exact hhd3

lemma chkAncClass_facts (hrows : checkAllRowsOK = true) (r : DualRow) {c : ClassSt}
    (hcv : initClassValid c) (h : checkAncClass r c = true) (h342 : c.j ≤ 342)
    (hxpos : 0 < r.xd) (hypos : 0 < r.yd) (hwpos : 0 < r.wd) (hwn : r.wn ≤ r.wd) :
    let gn := r.yd * c.ubd - r.yn * c.ubd - c.ubn * r.yd
    let gd := r.yd * c.ubd
    let bnNum := (r.wd - r.wn) * (gn * c.bjd - c.bjn * gd)
    let bnDen := r.wd * gd * c.bjd
    let ancD := (c.dd + c.dn) * bnDen
    let lowN := c.dd * bnDen - c.dn * bnNum
    let hiN := c.dd * bnDen + c.dd * bnNum
    0 < gn ∧ 0 < gd ∧ 0 < ancD ∧
    1 - 2 * tbl.ub c.j ≤ (r.xn : ℝ) / r.xd ∧
    tbl.b c.j < tbl.ancG ((r.yn : ℝ) / r.yd) c.j ∧
    tbl.ancG ((r.yn : ℝ) / r.yd) c.j = (gn : ℝ) / gd ∧
    (gn : ℝ) / gd < tbl.ub c.j ∧
    tbl.zA ((r.yn : ℝ) / r.yd) ((r.wn : ℝ) / r.wd) c.j = (lowN : ℝ) / ancD ∧
    tbl.zA ((r.yn : ℝ) / r.yd) ((r.wn : ℝ) / r.wd) c.j +
      tbl.ancB ((r.yn : ℝ) / r.yd) ((r.wn : ℝ) / r.wd) c.j = (hiN : ℝ) / ancD := by
  have hp := initClassValid_pos hrows hcv
  unfold checkAncClass at h
  simp only [Bool.and_eq_true, Nat.blt, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨⟨⟨_, hsub_g⟩, hx_ub⟩, hdd_pos⟩, hdn_le⟩, ⟨⟨hbg, hgu⟩, hbn_le⟩⟩
  dsimp only
  set gn := r.yd * c.ubd - r.yn * c.ubd - c.ubn * r.yd
  set gd := r.yd * c.ubd
  set bnNum := (r.wd - r.wn) * (gn * c.bjd - c.bjn * gd)
  set bnDen := r.wd * gd * c.bjd
  set ancD := (c.dd + c.dn) * bnDen
  set lowN := c.dd * bnDen - c.dn * bnNum
  set hiN := c.dd * bnDen + c.dd * bnNum
  have hgn_pos : 0 < gn := by
    by_contra hgn0
    have hz : gn = 0 := by omega
    rw [hz, Nat.zero_mul] at hbg; omega
  have hgd_pos : 0 < gd := Nat.mul_pos hypos hp.2.2.2.1
  have hbnDen_pos : 0 < bnDen := Nat.mul_pos (Nat.mul_pos hwpos hgd_pos) hp.2.1
  have hancD_pos : 0 < ancD := Nat.mul_pos (by omega) hbnDen_pos
  have hgx_R : (gn : ℝ) / gd = tbl.ancG ((r.yn : ℝ) / r.yd) c.j := by
    unfold Table.ancG
    rw [← hp.2.2.2.2.2]
    dsimp only [gn, gd]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have hydR : (r.yd : ℝ) ≠ 0 := by exact_mod_cast hypos.ne'
    have hubR : (c.ubd : ℝ) ≠ 0 := by exact_mod_cast hp.2.2.2.1.ne'
    push_cast; field_simp
  have hb_lt_g : tbl.b c.j < (gn : ℝ) / gd := by
    rw [← hp.2.2.2.2.1, div_lt_div_iff₀ (by exact_mod_cast hp.2.1) (by exact_mod_cast hgd_pos)]
    exact_mod_cast hbg
  have hg_lt_ub : (gn : ℝ) / gd < tbl.ub c.j := by
    rw [← hp.2.2.2.2.2, div_lt_div_iff₀ (by exact_mod_cast hgd_pos) (by exact_mod_cast hp.2.2.2.1)]
    exact_mod_cast hgu
  have hancB_eq : tbl.ancB ((r.yn : ℝ) / r.yd) ((r.wn : ℝ) / r.wd) c.j = (bnNum : ℝ) / bnDen := by
    unfold Table.ancB
    rw [← hgx_R, ← hp.2.2.2.2.1]
    dsimp only [bnNum, bnDen]
    have hwdR : (r.wd : ℝ) ≠ 0 := by exact_mod_cast hwpos.ne'
    have hgdR : (gd : ℝ) ≠ 0 := by exact_mod_cast hgd_pos.ne'
    have hbjdR : (c.bjd : ℝ) ≠ 0 := by exact_mod_cast hp.2.1.ne'
    push_cast [Nat.cast_sub hwn, Nat.cast_sub (by omega : c.bjn * gd ≤ gn * c.bjd)]
    field_simp
  have hd_eq := tbl_d_eq_of_initClassValid hrows hcv h342
  have hzA_eq : tbl.zA ((r.yn : ℝ) / r.yd) ((r.wn : ℝ) / r.wd) c.j = (lowN : ℝ) / ancD := by
    unfold Table.zA
    rw [hancB_eq, hd_eq]
    dsimp only [lowN, ancD]
    have hdd0 : 0 < c.dd := hdd_pos
    have hddR : (c.dd : ℝ) ≠ 0 := by exact_mod_cast hdd0.ne'
    have hbnDR : (bnDen : ℝ) ≠ 0 := by exact_mod_cast hbnDen_pos.ne'
    have hsumR : (c.dd : ℝ) + c.dn ≠ 0 := by positivity
    push_cast [Nat.cast_sub (by omega : c.dn * bnNum ≤ c.dd * bnDen)]
    field_simp
  refine ⟨hgn_pos, hgd_pos, hancD_pos, ?_, by rw [← hgx_R]; exact hb_lt_g, hgx_R.symm, hg_lt_ub, hzA_eq, ?_⟩
  · rw [← hp.2.2.2.2.2]
    have hx_R : (r.xd : ℝ) * c.ubd ≤ r.xn * c.ubd + 2 * c.ubn * r.xd := by exact_mod_cast hx_ub
    have hden_pos : (0 : ℝ) < r.xd * c.ubd := mul_pos (by exact_mod_cast hxpos) (by exact_mod_cast hp.2.2.2.1)
    rw [show (1 - 2 * ((c.ubn : ℝ) / c.ubd)) = (r.xd * c.ubd - 2 * c.ubn * r.xd) / (r.xd * c.ubd) by
      have : (r.xd : ℝ) ≠ 0 := by exact_mod_cast hxpos.ne'
      have : (c.ubd : ℝ) ≠ 0 := by exact_mod_cast hp.2.2.2.1.ne'
      field_simp]
    rw [show (r.xn : ℝ) / r.xd = (r.xn * c.ubd) / (r.xd * c.ubd) by
      have : (c.ubd : ℝ) ≠ 0 := by exact_mod_cast hp.2.2.2.1.ne'
      field_simp]
    rw [div_le_div_iff_of_pos_right hden_pos]
    linarith
  · rw [hzA_eq, hancB_eq]
    dsimp only [lowN, hiN, ancD]
    have hbnDR : (bnDen : ℝ) ≠ 0 := by exact_mod_cast hbnDen_pos.ne'
    have hsumR : (c.dd : ℝ) + c.dn ≠ 0 := by positivity
    push_cast [Nat.cast_sub (by omega : c.dn * bnNum ≤ c.dd * bnDen)]
    field_simp; ring

lemma scan_classes_all_props (hrows : checkAllRowsOK = true) {r : DualRow} {blocks : List (Nat × List ClassSt)}
    (hskel : sameSkeleton initSweepState.blocks blocks)
    (hxpos : 0 < r.xd) (hypos : 0 < r.yd) (hxy : r.xn * r.yd < r.yn * r.xd)
    (_hrk903 : r.k = 904 ∨ (2 ≤ r.k ∧ r.k ≤ 903))
    {wLo wHi Dint : Nat} {uEnts gEnts : List (Nat × Nat × Nat)}
    (hscan : scanBlocksInt r wLo wHi Dint blocks 0 [] 0 [] (Nat.beq r.k 904) (Nat.beq r.anc 0) =
      (true, true, uEnts, gEnts)) :
    (∀ c ∈ flatCls blocks, initClassValid c) ∧
    ((flatCls blocks).map (·.j)).Pairwise (· > ·) ∧
    ((flatCls blocks).map (·.j)).Nodup ∧
    (r.k ≤ 903 → ∃ c ∈ flatCls blocks, c.j = r.k ∧ checkThrClass r c = true) ∧
    (0 < r.anc → ∃ c ∈ flatCls blocks, c.j = r.anc ∧ checkAncClass r c = true) ∧
    (∀ c ∈ flatCls blocks,
      (r.k < c.j → c.bjn * r.yd < r.yn * c.bjd) ∧
      (c.j = r.k → checkThrClass r c = true) ∧
      (0 < r.anc ∧ c.j = r.anc → checkAncClass r c = true)) := by
  have hspec := initSweepState_spec hrows
  have hcv_all : ∀ c ∈ flatCls blocks, initClassValid c := fun c hc => by
    obtain ⟨c₀, hc₀, hm⟩ := forall₂_mem_right (sameSkeleton_flatCls_forall hskel) c hc
    exact sameClsMeta_initClassValid hm (hspec.2.2.1 c₀ hc₀).1
  have hmapj : (flatCls blocks).map (·.j) = (List.range' 2 902).reverse := by
    rw [← flatCls_j_map_eq hskel, hspec.1]
  have hpw : ((flatCls blocks).map (·.j)).Pairwise (· > ·) := by
    rw [hmapj]; exact range_desc_pairwise 2 902
  have hnd : ((flatCls blocks).map (·.j)).Nodup := by
    rw [hmapj, List.nodup_reverse]; exact List.nodup_range'
  have hm := scanBlocksInt_meta r wLo wHi Dint blocks 0 [] 0 [] (Nat.beq r.k 904) (Nat.beq r.anc 0)
  have hs1 : (scanBlocksInt r wLo wHi Dint blocks 0 [] 0 [] (Nat.beq r.k 904) (Nat.beq r.anc 0)).1 = true := by
    rw [hscan]
  have hs2 : (scanBlocksInt r wLo wHi Dint blocks 0 [] 0 [] (Nat.beq r.k 904) (Nat.beq r.anc 0)).2.1 = true := by
    rw [hscan]
  have hk_ex : r.k ≤ 903 → ∃ c ∈ flatCls blocks, c.j = r.k ∧ checkThrClass r c = true := by
    intro hrk
    rcases hm.1 hs1 with h904 | hfound
    · have := Nat.eq_of_beq_eq_true h904; omega
    · exact hfound
  have ha_ex : 0 < r.anc → ∃ c ∈ flatCls blocks, c.j = r.anc ∧ checkAncClass r c = true := by
    intro hanc
    rcases hm.2 hs2 with ha0 | hfound
    · have := Nat.eq_of_beq_eq_true ha0; omega
    · exact let ⟨c, hc, _, h2, h3⟩ := hfound; ⟨c, hc, h2, h3⟩
  refine ⟨hcv_all, hpw, hnd, hk_ex, ha_ex, fun c hc => ⟨?_, ?_, ?_⟩⟩
  · intro hlt
    have hcv := hcv_all c hc
    have hcp := initClassValid_pos hrows hcv
    have hrk' : r.k ≤ 903 := by have := hcv.2.1; omega
    obtain ⟨cK, hcK, hKeq, hKthr⟩ := hk_ex hrk'
    have hKcv := hcv_all cK hcK
    have hKp := initClassValid_pos hrows hKcv
    have hKb : (cK.bjn : ℝ) / cK.bjd ≤ (r.xn : ℝ) / r.xd := by
      unfold checkThrClass at hKthr
      simp only [Bool.and_eq_true, Nat.ble_eq] at hKthr
      rw [div_le_div_iff₀ (by exact_mod_cast hKp.2.1) (by exact_mod_cast hxpos)]
      exact_mod_cast hKthr.1.1
    have hxyR : (r.xn : ℝ) / r.xd < (r.yn : ℝ) / r.yd := by
      rw [div_lt_div_iff₀ (by exact_mod_cast hxpos) (by exact_mod_cast hypos)]
      exact_mod_cast hxy
    have hlt_b : tbl.b c.j < tbl.b cK.j := by
      exact tbl_WF.b_strict (by rw [hKeq]; exact hlt) (by change c.j ≤ 903; exact hcv.2.1)
    have hcb : (c.bjn : ℝ) / c.bjd < (r.yn : ℝ) / r.yd := by
      calc (c.bjn : ℝ) / c.bjd = tbl.b c.j := hcp.2.2.2.2.1
        _ < tbl.b cK.j := hlt_b
        _ = (cK.bjn : ℝ) / cK.bjd := hKp.2.2.2.2.1.symm
        _ ≤ (r.xn : ℝ) / r.xd := hKb
        _ < (r.yn : ℝ) / r.yd := hxyR
    rw [div_lt_div_iff₀ (by exact_mod_cast hcp.2.1) (by exact_mod_cast hypos)] at hcb
    exact_mod_cast hcb
  · intro heq
    have hcv := hcv_all c hc
    obtain ⟨cK, hcK, hKeq, hKthr⟩ := hk_ex (by have := hcv.2.1; omega)
    have hc_eq : c = cK := by
      by_contra hne
      obtain ⟨pre, post, hsp⟩ := List.append_of_mem hc
      rw [hsp, List.map_append, List.map_cons, List.nodup_append] at hnd
      rw [hsp] at hcK
      rcases List.mem_append.1 hcK with hpre | hrest
      · exact hnd.2.2 cK.j (List.mem_map_of_mem hpre) c.j (by simp) (hKeq.trans heq.symm)
      · rcases List.mem_cons.1 hrest with rfl | hpost
        · exact hne rfl
        · exact (List.nodup_cons.1 hnd.2.1).1 ((hKeq.trans heq.symm) ▸ List.mem_map_of_mem hpost)
    rwa [hc_eq]
  · rintro ⟨ha, heq⟩
    obtain ⟨cA, hcA, hAeq, hAanc⟩ := ha_ex ha
    have hc_eq : c = cA := by
      by_contra hne
      obtain ⟨pre, post, hsp⟩ := List.append_of_mem hc
      rw [hsp, List.map_append, List.map_cons, List.nodup_append] at hnd
      rw [hsp] at hcA
      rcases List.mem_append.1 hcA with hpre | hrest
      · exact hnd.2.2 cA.j (List.mem_map_of_mem hpre) c.j (by simp) (hAeq.trans heq.symm)
      · rcases List.mem_cons.1 hrest with rfl | hpost
        · exact hne rfl
        · exact (List.nodup_cons.1 hnd.2.1).1 ((hAeq.trans heq.symm) ▸ List.mem_map_of_mem hpost)
    rwa [hc_eq]

lemma not_isThr_of_ne_k (hrows : checkAllRowsOK = true) {r : DualRow} {blocks : List (Nat × List ClassSt)}
    (hcv_all : ∀ c ∈ flatCls blocks, initClassValid c)
    (hk_ex : r.k ≤ 903 → ∃ c ∈ flatCls blocks, c.j = r.k ∧ checkThrClass r c = true)
    (hk904 : r.k = 904 → ∃ c0 ∈ flatCls blocks, c0.j = 903 ∧ r.yn * c0.bjd ≤ c0.bjn * r.yd)
    (hrk_le : r.k ≤ 904)
    (hxpos : 0 < r.xd) (hypos : 0 < r.yd) {t : ℝ}
    (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    {j : Nat} (hne : j ≠ r.k) : ¬ tbl.IsThr t j := by
  intro hthr
  by_cases hr342 : r.k ≤ 342
  · obtain ⟨cK, hcK, hKeq, hKthr⟩ := hk_ex (by omega)
    have hKcv := hcv_all cK hcK
    have hKp := initClassValid_pos hrows hKcv
    unfold checkThrClass at hKthr
    simp only [Bool.and_eq_true, Nat.ble_eq] at hKthr
    have hb_le : tbl.b r.k ≤ (r.xn : ℝ) / r.xd := by
      rw [← hKeq, ← hKp.2.2.2.2.1, div_le_div_iff₀ (by exact_mod_cast hKp.2.1) (by exact_mod_cast hxpos)]
      exact_mod_cast hKthr.1.1
    have hu : (r.yn : ℝ) / r.yd ≤ tbl.ub r.k := by
      rw [← hKeq, ← hKp.2.2.2.2.2, div_le_div_iff₀ (by exact_mod_cast hypos) (by exact_mod_cast hKp.2.2.2.1)]
      exact_mod_cast hKthr.1.2
    have hK_thr : tbl.IsThr t r.k :=
      ⟨by rw [← hKeq]; exact hKcv.1, hr342, lt_of_le_of_lt hb_le ht_lo, le_trans ht_hi.le hu⟩
    exact hne (isThr_unique tbl_WF hthr hK_thr)
  · by_cases hr903 : r.k ≤ 903
    · obtain ⟨cK, hcK, hKeq, hKthr⟩ := hk_ex hr903
      have hKcv := hcv_all cK hcK
      have hKp := initClassValid_pos hrows hKcv
      unfold checkThrClass at hKthr
      simp only [Bool.and_eq_true, Nat.ble_eq] at hKthr
      have hu : (r.yn : ℝ) / r.yd ≤ tbl.ub r.k := by
        rw [← hKeq, ← hKp.2.2.2.2.2, div_le_div_iff₀ (by exact_mod_cast hypos) (by exact_mod_cast hKp.2.2.2.1)]
        exact_mod_cast hKthr.1.2
      have hle_b : tbl.ub r.k ≤ tbl.b j := by
        have hj342 : j ≤ 342 := hthr.2.1
        unfold Table.ub; exact tbl_WF.b_anti (by omega) (by change r.k - 1 ≤ 903; omega)
      linarith [hthr.2.2.1]
    · have hr904 : r.k = 904 := by omega
      obtain ⟨c0, hc0, hj0, hyn⟩ := hk904 hr904
      have hc0v := hcv_all c0 hc0
      have hc0p := initClassValid_pos hrows hc0v
      have hy_b : (r.yn : ℝ) / r.yd ≤ tbl.b 903 := by
        rw [← hj0, ← hc0p.2.2.2.2.1, div_le_div_iff₀ (by exact_mod_cast hypos) (by exact_mod_cast hc0p.2.1)]
        exact_mod_cast hyn
      have hle_b : tbl.b 903 ≤ tbl.b j := by
        have hj342 : j ≤ 342 := hthr.2.1
        exact tbl_WF.b_anti (by omega) (by change 903 ≤ 903; omega)
      linarith [hthr.2.2.1]

noncomputable def mkRP (r : DualRow) (fn fd : Nat) : RowParams where
  x := (r.xn : ℝ) / r.xd
  y := (r.yn : ℝ) / r.yd
  u := (r.un : ℝ) / r.ud
  v := (r.vn : ℝ) / r.vd
  w := (r.wn : ℝ) / r.wd
  f := (fn : ℝ) / fd
  anc := if 0 < r.anc then some r.anc else none

lemma class_wt_other (hrows : checkAllRowsOK = true) {st : SweepState} {done todo : List EvItem}
    (hinv : SweepInv st done todo) {t : ℝ} (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (r : DualRow) (fn fd : Nat) (_hwd : 0 < r.wd) (_hwn : r.wn ≤ r.wd)
    {c : ClassSt} (hc : c ∈ flatCls st.blocks)
    (hnot_thr : ¬ tbl.IsThr t c.j) (hnot_anc : (mkRP r fn fd).anc ≠ some c.j)
    {x : Item} (hbx : tbl.b c.j < x.size) (hxub : x.size ≤ tbl.ub c.j) :
    wt tbl t (mkRP r fn fd) x = ((c.P : ℝ) * (1 - (r.wn : ℝ) / r.wd) + (c.Q : ℝ) * ((r.wn : ℝ) / r.wd)) / c.M := by
  have hinfo := checkAllRowsOK_spec hrows
  obtain ⟨hcv, hsum⟩ := (charge_sum_eq_PQ hrows hinv t ((r.wn : ℝ) / r.wd) hd_lt ht_lt).1 c hc
  by_cases h342 : c.j ≤ 342
  · have hwl := tbl_WF.wt_large t (mkRP r fn fd) hcv.1 h342 hbx hxub
    rw [ite_eq_right hnot_thr, ite_eq_right hnot_anc] at hwl
    rw [hwl, zL_eq_classSum hinfo t ((mkRP r fn fd).w) hcv.1 h342]
    change (((classRow c.j).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t ((r.wn : ℝ) / r.wd) (e.1 * tbl.ub c.j))).sum) /
        (((classRow c.j).2.foldl (fun acc e => acc + e.1 * e.2.2.2) 0 : Nat) : ℝ) = _
    rw [hsum, ← hcv.2.2.2.2.1]
  · have h343 : 343 ≤ c.j := by omega
    have hws := tbl_WF.wt_small t (mkRP r fn fd) hcv.1 (by change 342 < c.j; omega) hcv.2.1 hbx hxub
    rw [hws, zS_eq_classSum hinfo t ((mkRP r fn fd).w) h343 hcv.2.1]
    change (((classRow c.j).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t ((r.wn : ℝ) / r.wd) (e.1 * tbl.ub c.j))).sum) /
        (((classRow c.j).2.foldl (fun acc e => acc + e.1 * e.2.2.2) 0 : Nat) : ℝ) = _
    rw [hsum, ← hcv.2.2.2.2.1]

def AfterLastS (lastS : ℝ) (rest : List ClassSt) : Prop :=
  lastS ≤ 1 / 2 ∧ ∀ c ∈ rest, lastS ≤ (c.bjn : ℝ) / c.bjd

def ClassCoveredInt (r : DualRow) (t : ℝ) (fn fd Dint : Nat)
    (ents : List (Nat × Nat × Nat)) (j : Nat) : Prop :=
  ∀ x : Item, x.size < 1 - t → tbl.b tbl.M < x.size → x.size ≤ 1 / 2 → tbl.cls x.size = j →
    wt tbl t (mkRP r fn fd) x ≤ ((Dint : ℝ) / SV) * x.size ∨
    ∃ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
      wt tbl t (mkRP r fn fd) x - ((Dint : ℝ) / SV) * x.size ≤ (e.2.2 : ℝ) / SV

def GapClassCoveredInt (r : DualRow) (t : ℝ) (fn fd Dint : Nat)
    (ents : List (Nat × Nat × Nat)) (j : Nat) : Prop :=
  ∀ x : Item, x.size ≤ t → tbl.b tbl.M < x.size → x.size ≤ 1 / 2 → tbl.cls x.size = j →
    wt tbl t (mkRP r fn fd) x ≤ ((Dint : ℝ) / SV) * x.size ∨
    ∃ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
      wt tbl t (mkRP r fn fd) x - ((Dint : ℝ) / SV) * x.size ≤ (e.2.2 : ℝ) / SV

lemma afterLastS_of_le_ub (hrows : checkAllRowsOK = true) {c : ClassSt} (hcv : initClassValid c)
    {s : ℝ} (hs : s ≤ tbl.ub c.j) (rest : List ClassSt)
    (hrest_cv : ∀ c' ∈ rest, initClassValid c')
    (hrest_lt : ∀ c' ∈ rest, c'.j < c.j) :
    AfterLastS s rest := by
  refine ⟨le_trans hs (tbl_WF.ub_le_half hcv.1 hcv.2.1), fun c' hc' => ?_⟩
  have hcv' := hrest_cv c' hc'
  have hp' := initClassValid_pos hrows hcv'
  have hlt := hrest_lt c' hc'
  have hub_le : tbl.ub c.j ≤ tbl.b c'.j := by
    have hcM : c.j ≤ 903 := hcv.2.1
    unfold Table.ub; exact tbl_WF.b_anti (by omega) (by change c.j - 1 ≤ 903; omega)
  rw [hp'.2.2.2.2.1]
  exact le_trans hs hub_le

lemma pushIntCap_pos (capN capD Dint sn sd pNum pDen bestV : Nat) (acc : List (Nat × Nat × Nat))
    (hsn : 0 < sn) (hsd : 0 < sd) (hacc : ∀ e ∈ acc, 0 < e.1 ∧ 0 < e.2.1) :
    ∀ e ∈ (pushIntCap capN capD Dint sn sd pNum pDen bestV acc).2, 0 < e.1 ∧ 0 < e.2.1 := by
  intro e he
  unfold pushIntCap at he
  cases h : Nat.blt (sn * capD) (capN * sd) <;> simp only [h] at he
  · exact hacc e he
  · unfold pushInt1 at he
    cases h2 : Nat.ble (pNum * sd) (pDen * (bestV * sd + Dint * sn)) <;> simp only [h2] at he
    · rcases List.mem_cons.1 he with rfl | he'
      · exact ⟨hsn, hsd⟩
      · exact hacc e he'
    · exact hacc e he

lemma scanBlockInt_sound (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd : Nat} (Dint : Nat)
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (hk_ex : r.k ≤ 903 → ∃ c ∈ flatCls st.blocks, c.j = r.k ∧ checkThrClass r c = true)
    (hk904 : r.k = 904 → ∃ c0 ∈ flatCls st.blocks, c0.j = 903 ∧ r.yn * c0.bjd ≤ c0.bjn * r.yd)
    (hcv_blk : ∀ c ∈ flatCls st.blocks, initClassValid c) :
    ∀ (cs tailCls : List ClassSt) (bU : Nat) (aU : List (Nat × Nat × Nat))
      (bG : Nat) (aG : List (Nat × Nat × Nat)) (sK sA : Bool) (lastS : ℝ),
    (∀ c ∈ cs, c ∈ flatCls st.blocks) →
    (∀ c ∈ tailCls, c ∈ flatCls st.blocks) →
    ((cs.map (·.j) ++ tailCls.map (·.j)).Pairwise (· > ·)) →
    (∀ c ∈ cs,
      (r.k < c.j → c.bjn * r.yd < r.yn * c.bjd) ∧
      (c.j = r.k → checkThrClass r c = true) ∧
      (0 < r.anc ∧ c.j = r.anc → checkAncClass r c = true)) →
    (r.k ≤ 903 →
      (sK = false → bG = bU ∧ aG = aU ∧ ∃ cK ∈ cs ++ tailCls, cK.j = r.k) ∧
      (sK = true → (∀ c ∈ cs ++ tailCls, c.j < r.k) ∧
        ∃ cK ∈ flatCls st.blocks, cK.j = r.k ∧ checkThrClass r cK = true)) →
    AfterLastS lastS (cs ++ tailCls) →
    DomInt lastS bU aU →
    (∀ e ∈ aG, 0 < e.1 ∧ 0 < e.2.1) →
    let wLo := (SV * r.wn) / r.wd
    let wHi := (SV * r.wn + r.wd - 1) / r.wd
    let res := scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA
    (∀ e ∈ aU, e ∈ res.2.2.2.1) ∧
    (r.k ≤ 903 → ∀ e ∈ aG, e ∈ res.2.2.2.2.2) ∧
    (∀ e ∈ res.2.2.2.2.2, 0 < e.1 ∧ 0 < e.2.1) ∧
    (∃ lastS', AfterLastS lastS' tailCls ∧ DomInt lastS' res.2.2.1 res.2.2.2.1) ∧
    (∀ c ∈ cs, ClassCoveredInt r t fn fd Dint res.2.2.2.1 c.j) ∧
    (r.k ≤ 903 →
      (res.1 = false → res.2.2.2.2.1 = res.2.2.1 ∧ res.2.2.2.2.2 = res.2.2.2.1 ∧
        ∃ cK ∈ tailCls, cK.j = r.k) ∧
      (res.1 = true → (∀ c ∈ tailCls, c.j < r.k) ∧
        ∃ cK ∈ flatCls st.blocks, cK.j = r.k ∧ checkThrClass r cK = true) ∧
      (∀ c ∈ cs, GapClassCoveredInt r t fn fd Dint res.2.2.2.2.2 c.j))
  | [], tailCls, bU, aU, bG, aG, sK, sA, lastS, _, _, _, _, hsK_rel, hlast, hdomU, haG_pos => by
    simp only [scanBlockInt, List.nil_append] at hlast hsK_rel ⊢
    refine ⟨fun _ h => h, fun _ _ h => h, haG_pos, ⟨lastS, hlast, hdomU⟩, (fun _ hc => by cases hc), fun hrk => ?_⟩
    exact ⟨(hsK_rel hrk).1, (hsK_rel hrk).2, fun _ hc => by cases hc⟩
  | c :: cs, tailCls, bU, aU, bG, aG, sK, sA, lastS, hmem_cs, hmem_tail, hpw, hprops, hsK_rel, hlast, hdomU, haG_pos => by
    have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo hbasic
    rcases hbf with ⟨hxpos, hypos, hud_pos, hvd_pos, hwd_pos, hfd_pos, hxy_nat, _, h2y, huv_nat, hv_le, hw_le, _, _, hrk_range, hanc_facts⟩
    have hc_mem : c ∈ flatCls st.blocks := hmem_cs c (by simp)
    have hcv := hcv_blk c hc_mem
    have hcp := initClassValid_pos hrows hcv
    have hprops_c := hprops c (by simp)
    have hpw_cons : ∀ c' ∈ cs ++ tailCls, c'.j < c.j := by
      have hp1 := hpw
      simp only [List.cons_append, List.map_cons, List.pairwise_cons] at hp1
      intro c' hc'
      rcases List.mem_append.1 hc' with hm | hm
      · exact hp1.1 c'.j (List.mem_append_left _ (List.mem_map_of_mem hm))
      · exact hp1.1 c'.j (List.mem_append_right _ (List.mem_map_of_mem hm))
    have hpw_tail : (cs.map (·.j) ++ tailCls.map (·.j)).Pairwise (· > ·) := by
      have hp1 := hpw; simp only [List.cons_append, List.map_cons, List.pairwise_cons] at hp1; exact hp1.2
    have hlast_c : lastS ≤ (c.bjn : ℝ) / c.bjd := hlast.2 c (by simp)
    have hb_le_ub : (c.bjn : ℝ) / c.bjd ≤ tbl.ub c.j := by
      rw [hcp.2.2.2.2.1]; exact le_of_lt (tbl_WF.ub_gt_b (by have := hcv.1; omega) hcv.2.1)
    have hc_other_bound : ∀ wUse, wUse = (if Nat.ble c.P c.Q then (SV * r.wn + r.wd - 1) / r.wd else (SV * r.wn) / r.wd) →
        ((c.P : ℝ) * (1 - (r.wn : ℝ) / r.wd) + (c.Q : ℝ) * ((r.wn : ℝ) / r.wd)) / c.M ≤
          ((c.P * (SV - wUse) + c.Q * wUse : Nat) : ℝ) / ((c.M : ℝ) * SV) := by
      intro wUse hwU
      have hwu := w_int_upper_sound c.P c.Q r.wn r.wd hwd_pos hw_le
      dsimp only at hwu
      rw [← hwU] at hwu
      have hMR : (0 : ℝ) < c.M := by exact_mod_cast hcv.2.2.2.2.2.1
      simpa [div_div, mul_comm] using div_le_div_of_nonneg_right hwu.2.2 hMR.le
    rcases c with ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩
    dsimp only at hcv hcp hprops_c hpw_cons hlast_c hb_le_ub hc_other_bound
    have hj903 : j ≤ 903 := hcv.2.1
    have hrk_le904 : r.k ≤ 904 := by rcases hrk_range with h904 | ⟨_, hle⟩ <;> omega
    set wLo := (SV * r.wn) / r.wd
    set wHi := (SV * r.wn + r.wd - 1) / r.wd
    set wUse := match Nat.ble P Q with | true => wHi | false => wLo
    set num := P * (SV - wUse) + Q * wUse
    have hM_pos : 0 < M := hcv.2.2.2.2.2.1
    have hwu_eq : wUse = (if Nat.ble P Q then wHi else wLo) := by
      dsimp only [wUse]; cases Nat.ble P Q <;> rfl
    dsimp only [scanBlockInt]
    by_cases hrkj : r.k < j
    · have hblt : Nat.blt r.k j = true := Nat.ble_eq.mpr hrkj
      have hby_lt : bjn * r.yd < r.yn * bjd := hprops_c.1 hrkj
      have hby_bl : Nat.blt (bjn * r.yd) (r.yn * bjd) = true := Nat.ble_eq.mpr hby_lt
      rw [hblt, hby_bl]; dsimp only
      have hrk903 : r.k ≤ 903 := by omega
      have hsK_false : sK = false := by
        by_contra hsKt
        have hst : sK = true := by cases sK <;> simp_all
        have hltj : j < r.k := ((hsK_rel hrk903).2 hst).1 ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩ (by simp)
        omega
      obtain ⟨hbGU, haGU, cK_mem⟩ := (hsK_rel hrk903).1 hsK_false
      have hcK_tail : ∃ cK ∈ cs ++ tailCls, cK.j = r.k := by
        obtain ⟨cK, hcK, hKeq⟩ := cK_mem
        rcases List.mem_cons.1 hcK with rfl | hcK'
        · exfalso; dsimp only at hKeq; omega
        · exact ⟨cK, hcK', hKeq⟩
      obtain ⟨hdom1, hcov1⟩ := pushInt1_spec Dint bjn bjd num M bU aU hcp.1 hcp.2.1 hM_pos hlast_c hdomU
      set p1 := pushInt1 Dint bjn bjd num M bU aU
      have hlast1 := afterLastS_of_le_ub hrows hcv hb_le_ub (cs ++ tailCls)
        (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
        hpw_cons
      have haG1_pos : ∀ e ∈ p1.2, 0 < e.1 ∧ 0 < e.2.1 := fun e he => let h := hdom1.1 e he; ⟨h.1, h.2.1⟩
      have ih := scanBlockInt_sound hrows hinv r Dint hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
        cs tailCls p1.1 p1.2 p1.1 p1.2 sK sA ((bjn : ℝ) / bjd)
        (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
        (fun c' hc' => hprops c' (by simp [hc']))
        (fun _ => ⟨fun _ => ⟨rfl, rfl, hcK_tail⟩, fun hst => absurd hst (by simp [hsK_false])⟩) hlast1 hdom1 haG1_pos
      refine ⟨fun e he => ih.1 e (pushInt1_sub Dint bjn bjd num M bU aU e he),
              fun _ e he => ih.2.1 hrk903 e (by rw [haGU] at he; exact pushInt1_sub Dint bjn bjd num M bU aU e he),
              ih.2.2.1, ih.2.2.2.1, fun c' hc' => ?_, fun hrk => ?_⟩
      · rcases List.mem_cons.1 hc' with rfl | hc''
        · intro x _ hbx hx_half hcls
          have hcls' := tbl_WF.cls_spec hbx hx_half
          rw [hcls] at hcls'
          have hnot_thr := not_isThr_of_ne_k hrows hcv_blk hk_ex hk904 hrk_le904 hxpos hypos ht_lo ht_hi (by omega : j ≠ r.k)
          have hnot_anc : (mkRP r fn fd).anc ≠ some j := by
            intro ha; unfold mkRP at ha
            split_ifs at ha with hanc0
            have := hanc_facts hanc0; simp only [Option.some.injEq] at ha; omega
          have hwt := class_wt_other hrows hinv hd_lt ht_lt r fn fd hwd_pos hw_le hc_mem hnot_thr hnot_anc hcls'.2.2.1 hcls'.2.2.2
          have hwx : wt tbl t (mkRP r fn fd) x ≤ (num : ℝ) / ((M : ℝ) * SV) := by
            rw [hwt]; exact hc_other_bound wUse hwu_eq
          have hxgt : (bjn : ℝ) / bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcls'.2.2.1
          rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hwx with h1 | ⟨e, he, a, b, d1, d2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨e, ih.1 e he, a, b, d1, d2⟩
        · exact ih.2.2.2.2.1 c' hc''
      · refine ⟨(ih.2.2.2.2.2 hrk).1, (ih.2.2.2.2.2 hrk).2.1, fun c' hc' => ?_⟩
        rcases List.mem_cons.1 hc' with rfl | hc''
        · intro x _ hbx hx_half hcls
          have hcls' := tbl_WF.cls_spec hbx hx_half
          rw [hcls] at hcls'
          have hnot_thr := not_isThr_of_ne_k hrows hcv_blk hk_ex hk904 hrk_le904 hxpos hypos ht_lo ht_hi (by omega : j ≠ r.k)
          have hnot_anc : (mkRP r fn fd).anc ≠ some j := by
            intro ha; unfold mkRP at ha
            split_ifs at ha with hanc0
            have := hanc_facts hanc0; simp only [Option.some.injEq] at ha; omega
          have hwt := class_wt_other hrows hinv hd_lt ht_lt r fn fd hwd_pos hw_le hc_mem hnot_thr hnot_anc hcls'.2.2.1 hcls'.2.2.2
          have hwx : wt tbl t (mkRP r fn fd) x ≤ (num : ℝ) / ((M : ℝ) * SV) := by
            rw [hwt]; exact hc_other_bound wUse hwu_eq
          have hxgt : (bjn : ℝ) / bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcls'.2.2.1
          rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hwx with h1 | ⟨e, he, a, b, d1, d2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨e, ih.2.1 hrk e he, a, b, d1, d2⟩
        · exact (ih.2.2.2.2.2 hrk).2.2 c' hc''
    · have hblt : Nat.blt r.k j = false := by
        cases hb : Nat.blt r.k j
        · rfl
        · exact absurd (Nat.ble_eq.mp hb) hrkj
      rw [hblt]; dsimp only
      by_cases hjrk : j = r.k
      · have heq : Nat.beq j r.k = true := nat_beq_true hjrk
        have hct : checkThrClass r ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩ = true := hprops_c.2.1 hjrk
        rw [heq, hct]; dsimp only
        have hrk903 : r.k ≤ 903 := by omega
        have hsK_false : sK = false := by
          by_contra hsKt
          have hst : sK = true := by cases sK <;> simp_all
          have hltj : j < r.k := ((hsK_rel hrk903).2 hst).1 ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩ (by simp)
          omega
        obtain ⟨hbGU, haGU, _⟩ := (hsK_rel hrk903).1 hsK_false
        rw [hbGU, haGU]
        have htc := chkThrClass_facts hrows r hcv hct ht_lo ht_hi hxpos hypos hud_pos hvd_pos hwd_pos hw_le
        set pGap := if h342 : r.k ≤ 342 then pushIntCap r.yn r.yd Dint bjn bjd (SV * r.un) r.ud bU aU
                    else pushIntCap r.yn r.yd Dint bjn bjd num M bU aU
        have hgap_sub : ∀ e ∈ aU, e ∈ pGap.2 := by
          intro e he; dsimp only [pGap]; split_ifs <;> exact pushIntCap_sub _ _ _ _ _ _ _ _ _ e he
        by_cases h342 : r.k ≤ 342
        · have hbl342 : Nat.ble r.k 342 = true := Nat.ble_eq.mpr h342
          rw [hbl342]; dsimp only
          have hK_thr : tbl.IsThr t j := ⟨hcv.1, by change j ≤ 342; omega, htc.1, htc.2.1⟩
          have huniv : ∀ (x : Item), tbl.b tbl.M < x.size → x.size ≤ 1 / 2 → tbl.cls x.size = j →
              wt tbl t (mkRP r fn fd) x = if x.size ≤ t then (r.un : ℝ) / r.ud else (r.vn : ℝ) / r.vd := by
            intro x hbx hx_half hcls
            have hcs := tbl_WF.cls_spec hbx hx_half
            rw [hcls] at hcs
            have hwl := tbl_WF.wt_large t (mkRP r fn fd) hcv.1 (by change j ≤ 342; omega) hcs.2.2.1 hcs.2.2.2
            rw [ite_eq_left hK_thr] at hwl
            exact hwl
          by_cases hbx_eq : bjn * r.xd = r.xn * bjd
          · have hbeq : Nat.beq (bjn * r.xd) (r.xn * bjd) = true := nat_beq_true hbx_eq
            rw [hbeq]; dsimp only
            obtain ⟨hdom1, hcov1⟩ := pushInt1_spec Dint bjn bjd (SV * r.vn) r.vd bU aU hcp.1 hcp.2.1 hvd_pos hlast_c hdomU
            set p1 := pushInt1 Dint bjn bjd (SV * r.vn) r.vd bU aU
            have hlast1 := afterLastS_of_le_ub hrows hcv hb_le_ub (cs ++ tailCls)
              (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
              hpw_cons
            have haG1_pos := pushIntCap_pos r.yn r.yd Dint bjn bjd (SV * r.vn) r.vd bU aU hcp.1 hcp.2.1
              (fun e he => let h := hdomU.1 e he; ⟨h.1, h.2.1⟩)
            have haG1'_pos := pushIntCap_pos r.yn r.yd Dint bjn bjd (SV * r.un) r.ud bU aU hcp.1 hcp.2.1
              (fun e he => let h := hdomU.1 e he; ⟨h.1, h.2.1⟩)
            have ih := scanBlockInt_sound hrows hinv r Dint hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
              cs tailCls p1.1 p1.2 0 (pushIntCap r.yn r.yd Dint bjn bjd (SV * r.un) r.ud bU aU).2 true sA
              ((bjn : ℝ) / bjd) (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
              (fun c' hc' => hprops c' (by simp [hc']))
              (fun _ => ⟨fun hf => absurd hf (by simp),
                fun _ => ⟨fun c' hc' => by have := hpw_cons c' hc'; omega, ⟨_, hc_mem, hjrk, hct⟩⟩⟩)
              hlast1 hdom1 haG1'_pos
            refine ⟨fun e he => ih.1 e (pushInt1_sub _ _ _ _ _ _ _ e he),
                    fun _ e he => ih.2.1 hrk903 e (pushIntCap_sub _ _ _ _ _ _ _ _ _ e he),
                    ih.2.2.1, ih.2.2.2.1, fun c' hc' => ?_, fun hrk => ?_⟩
            · rcases List.mem_cons.1 hc' with rfl | hc''
              · intro x _ hbx hx_half hcls
                have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
                have hwt := huniv x hbx hx_half hcls
                have huvR : (r.un : ℝ) / r.ud ≤ (r.vn : ℝ) / r.vd := by
                  rw [div_le_div_iff₀ (by exact_mod_cast hud_pos) (by exact_mod_cast hvd_pos)]
                  exact_mod_cast huv_nat
                have hwx : wt tbl t (mkRP r fn fd) x ≤ ((SV * r.vn : Nat) : ℝ) / ((r.vd : ℝ) * SV) := by
                  rw [Nat.cast_mul, show ((SV : ℝ) * r.vn) / ((r.vd : ℝ) * SV) = (r.vn : ℝ) / r.vd by
                    have : (SV : ℝ) ≠ 0 := by exact_mod_cast SV_pos.ne'
                    field_simp]
                  rw [hwt]; split_ifs <;> [exact huvR; exact le_rfl]
                have hxgt : (bjn : ℝ) / bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
                rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hwx with h1 | ⟨e, he, a, b, d1, d2⟩
                · exact Or.inl h1
                · exact Or.inr ⟨e, ih.1 e he, a, b, d1, d2⟩
              · exact ih.2.2.2.2.1 c' hc''
            · refine ⟨(ih.2.2.2.2.2 hrk).1, (ih.2.2.2.2.2 hrk).2.1, fun c' hc' => ?_⟩
              rcases List.mem_cons.1 hc' with rfl | hc''
              · intro x hxt hbx hx_half hcls
                have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
                have hwt := huniv x hbx hx_half hcls
                rw [ite_eq_left hxt] at hwt
                have hwx : wt tbl t (mkRP r fn fd) x ≤ ((SV * r.un : Nat) : ℝ) / ((r.ud : ℝ) * SV) := by
                  rw [Nat.cast_mul, hwt]
                  have : (SV : ℝ) ≠ 0 := by exact_mod_cast SV_pos.ne'
                  field_simp; rfl
                have hxgt : (bjn : ℝ) / bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
                have hx_cap : x.size ≤ (r.yn : ℝ) / r.yd := le_trans hxt ht_hi.le
                rcases pushIntCap_spec r.yn r.yd Dint bjn bjd (SV * r.un) r.ud bU aU hypos hcp.1 hcp.2.1 hud_pos hlast_c hdomU
                    x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap hwx with h1 | ⟨e, he, a, b, d1, d2⟩
                · exact Or.inl h1
                · exact Or.inr ⟨e, ih.2.1 hrk e he, a, b, d1, d2⟩
              · exact (ih.2.2.2.2.2 hrk).2.2 c' hc''
          · have hbeq : Nat.beq (bjn * r.xd) (r.xn * bjd) = false := nat_beq_false hbx_eq
            rw [hbeq]; dsimp only
            have hbx_lt_R : (bjn : ℝ) / bjd < (r.xn : ℝ) / r.xd :=
              lt_of_le_of_ne htc.2.2.1 (fun heq => hbx_eq (by
                have := (div_eq_div_iff (by exact_mod_cast hcp.2.1.ne') (by exact_mod_cast hxpos.ne')).1 heq
                exact_mod_cast this))
            have hxn_pos : 0 < r.xn := by
              by_contra hxn0
              have hxnz : r.xn = 0 := by omega
              have : (bjn : ℝ) / bjd ≤ 0 := by simpa [hxnz] using htc.2.2.1
              have : (0 : ℝ) < (bjn : ℝ) / bjd := div_pos (by exact_mod_cast hcp.1) (by exact_mod_cast hcp.2.1)
              linarith
            obtain ⟨hdom1, hcov1⟩ := pushInt1_spec Dint bjn bjd (SV * r.un) r.ud bU aU hcp.1 hcp.2.1 hud_pos hlast_c hdomU
            set p1 := pushInt1 Dint bjn bjd (SV * r.un) r.ud bU aU
            obtain ⟨hdom2, hcov2⟩ := pushInt1_spec Dint r.xn r.xd (SV * r.vn) r.vd p1.1 p1.2 hxn_pos hxpos hvd_pos hbx_lt_R.le hdom1
            set p2 := pushInt1 Dint r.xn r.xd (SV * r.vn) r.vd p1.1 p1.2
            have hlast2 := afterLastS_of_le_ub hrows hcv (le_trans ht_lo.le htc.2.1) (cs ++ tailCls)
              (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
              hpw_cons
            have haG1'_pos := pushIntCap_pos r.yn r.yd Dint bjn bjd (SV * r.un) r.ud bU aU hcp.1 hcp.2.1
              (fun e he => let h := hdomU.1 e he; ⟨h.1, h.2.1⟩)
            have ih := scanBlockInt_sound hrows hinv r Dint hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
              cs tailCls p2.1 p2.2 0 (pushIntCap r.yn r.yd Dint bjn bjd (SV * r.un) r.ud bU aU).2 true sA
              ((r.xn : ℝ) / r.xd) (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
              (fun c' hc' => hprops c' (by simp [hc']))
              (fun _ => ⟨fun hf => absurd hf (by simp),
                fun _ => ⟨fun c' hc' => by have := hpw_cons c' hc'; omega, ⟨_, hc_mem, hjrk, hct⟩⟩⟩)
              hlast2 hdom2 haG1'_pos
            refine ⟨fun e he => ih.1 e (pushInt1_sub _ _ _ _ _ _ _ e (pushInt1_sub _ _ _ _ _ _ _ e he)),
                    fun _ e he => ih.2.1 hrk903 e (pushIntCap_sub _ _ _ _ _ _ _ _ _ e he),
                    ih.2.2.1, ih.2.2.2.1, fun c' hc' => ?_, fun hrk => ?_⟩
            · rcases List.mem_cons.1 hc' with rfl | hc''
              · intro x _ hbx hx_half hcls
                have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
                have hwt := huniv x hbx hx_half hcls
                by_cases hxt : x.size ≤ t
                · rw [ite_eq_left hxt] at hwt
                  have hwx : wt tbl t (mkRP r fn fd) x ≤ ((SV * r.un : Nat) : ℝ) / ((r.ud : ℝ) * SV) := by
                    rw [Nat.cast_mul, hwt]
                    have : (SV : ℝ) ≠ 0 := by exact_mod_cast SV_pos.ne'
                    field_simp; rfl
                  have hxgt : (bjn : ℝ) / bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
                  rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hwx with h1 | ⟨e, he, a, b, d1, d2⟩
                  · exact Or.inl h1
                  · exact Or.inr ⟨e, ih.1 e (pushInt1_sub _ _ _ _ _ _ _ e he), a, b, d1, d2⟩
                · rw [ite_eq_right hxt] at hwt
                  have hwx : wt tbl t (mkRP r fn fd) x ≤ ((SV * r.vn : Nat) : ℝ) / ((r.vd : ℝ) * SV) := by
                    rw [Nat.cast_mul, hwt]
                    have : (SV : ℝ) ≠ 0 := by exact_mod_cast SV_pos.ne'
                    field_simp; rfl
                  have hxgt : (r.xn : ℝ) / r.xd < x.size := lt_trans ht_lo (not_le.1 hxt)
                  rcases hcov2 x.size (wt tbl t (mkRP r fn fd) x) hxgt hwx with h1 | ⟨e, he, a, b, d1, d2⟩
                  · exact Or.inl h1
                  · exact Or.inr ⟨e, ih.1 e he, a, b, d1, d2⟩
              · exact ih.2.2.2.2.1 c' hc''
            · refine ⟨(ih.2.2.2.2.2 hrk).1, (ih.2.2.2.2.2 hrk).2.1, fun c' hc' => ?_⟩
              rcases List.mem_cons.1 hc' with rfl | hc''
              · intro x hxt hbx hx_half hcls
                have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
                have hwt := huniv x hbx hx_half hcls
                rw [ite_eq_left hxt] at hwt
                have hwx : wt tbl t (mkRP r fn fd) x ≤ ((SV * r.un : Nat) : ℝ) / ((r.ud : ℝ) * SV) := by
                  rw [Nat.cast_mul, hwt]
                  have : (SV : ℝ) ≠ 0 := by exact_mod_cast SV_pos.ne'
                  field_simp; rfl
                have hxgt : (bjn : ℝ) / bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
                have hx_cap : x.size ≤ (r.yn : ℝ) / r.yd := le_trans hxt ht_hi.le
                rcases pushIntCap_spec r.yn r.yd Dint bjn bjd (SV * r.un) r.ud bU aU hypos hcp.1 hcp.2.1 hud_pos hlast_c hdomU
                    x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap hwx with h1 | ⟨e, he, a, b, d1, d2⟩
                · exact Or.inl h1
                · exact Or.inr ⟨e, ih.2.1 hrk e he, a, b, d1, d2⟩
              · exact (ih.2.2.2.2.2 hrk).2.2 c' hc''
        · have hbl342 : Nat.ble r.k 342 = false := by
            cases hb : Nat.ble r.k 342
            · rfl
            · exact absurd (Nat.ble_eq.mp hb) h342
          rw [hbl342]; dsimp only
          obtain ⟨hdom1, hcov1⟩ := pushInt1_spec Dint bjn bjd num M bU aU hcp.1 hcp.2.1 hM_pos hlast_c hdomU
          set p1 := pushInt1 Dint bjn bjd num M bU aU
          have hlast1 := afterLastS_of_le_ub hrows hcv hb_le_ub (cs ++ tailCls)
            (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
            hpw_cons
          have haG1'_pos := pushIntCap_pos r.yn r.yd Dint bjn bjd num M bU aU hcp.1 hcp.2.1
            (fun e he => let h := hdomU.1 e he; ⟨h.1, h.2.1⟩)
          have ih := scanBlockInt_sound hrows hinv r Dint hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
            cs tailCls p1.1 p1.2 0 (pushIntCap r.yn r.yd Dint bjn bjd num M bU aU).2 true sA
            ((bjn : ℝ) / bjd) (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
            (fun c' hc' => hprops c' (by simp [hc']))
            (fun _ => ⟨fun hf => absurd hf (by simp),
              fun _ => ⟨fun c' hc' => by have := hpw_cons c' hc'; omega, ⟨_, hc_mem, hjrk, hct⟩⟩⟩)
            hlast1 hdom1 haG1'_pos
          have hnot_thr : ¬ tbl.IsThr t j := fun h => by have : j ≤ 342 := h.2.1; omega
          have hnot_anc : (mkRP r fn fd).anc ≠ some j := by
            intro ha; unfold mkRP at ha
            split_ifs at ha with hanc0
            have := hanc_facts hanc0; simp only [Option.some.injEq] at ha; omega
          refine ⟨fun e he => ih.1 e (pushInt1_sub _ _ _ _ _ _ _ e he),
                  fun _ e he => ih.2.1 hrk903 e (pushIntCap_sub _ _ _ _ _ _ _ _ _ e he),
                  ih.2.2.1, ih.2.2.2.1, fun c' hc' => ?_, fun hrk => ?_⟩
          · rcases List.mem_cons.1 hc' with rfl | hc''
            · intro x _ hbx hx_half hcls
              have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
              have hwt := class_wt_other hrows hinv hd_lt ht_lt r fn fd hwd_pos hw_le hc_mem hnot_thr hnot_anc hcs.2.2.1 hcs.2.2.2
              have hwx : wt tbl t (mkRP r fn fd) x ≤ (num : ℝ) / ((M : ℝ) * SV) := by
                rw [hwt]; exact hc_other_bound wUse hwu_eq
              have hxgt : (bjn : ℝ) / bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
              rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hwx with h1 | ⟨e, he, a, b, d1, d2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨e, ih.1 e he, a, b, d1, d2⟩
            · exact ih.2.2.2.2.1 c' hc''
          · refine ⟨(ih.2.2.2.2.2 hrk).1, (ih.2.2.2.2.2 hrk).2.1, fun c' hc' => ?_⟩
            rcases List.mem_cons.1 hc' with rfl | hc''
            · intro x hxt hbx hx_half hcls
              have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
              have hwt := class_wt_other hrows hinv hd_lt ht_lt r fn fd hwd_pos hw_le hc_mem hnot_thr hnot_anc hcs.2.2.1 hcs.2.2.2
              have hwx : wt tbl t (mkRP r fn fd) x ≤ (num : ℝ) / ((M : ℝ) * SV) := by
                rw [hwt]; exact hc_other_bound wUse hwu_eq
              have hxgt : (bjn : ℝ) / bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
              have hx_cap : x.size ≤ (r.yn : ℝ) / r.yd := le_trans hxt ht_hi.le
              rcases pushIntCap_spec r.yn r.yd Dint bjn bjd num M bU aU hypos hcp.1 hcp.2.1 hM_pos hlast_c hdomU
                  x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap hwx with h1 | ⟨e, he, a, b, d1, d2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨e, ih.2.1 hrk e he, a, b, d1, d2⟩
            · exact (ih.2.2.2.2.2 hrk).2.2 c' hc''
      · have heq : Nat.beq j r.k = false := nat_beq_false hjrk
        rw [heq]; dsimp only
        have hgap_sK_true : r.k ≤ 903 → sK = true := by
          intro hrk
          cases hsK_v : sK
          · obtain ⟨_, _, cK, hcK, hKeq⟩ := (hsK_rel hrk).1 hsK_v
            rcases List.mem_cons.1 hcK with rfl | hcK'
            · dsimp only at hKeq; exact absurd hKeq hjrk
            · have := hpw_cons cK hcK'; omega
          · rfl
        have hsK_next : r.k ≤ 903 →
            (sK = false → bG = bU ∧ aG = aU ∧ ∃ cK ∈ cs ++ tailCls, cK.j = r.k) ∧
            (sK = true → (∀ c' ∈ cs ++ tailCls, c'.j < r.k) ∧
              ∃ cK ∈ flatCls st.blocks, cK.j = r.k ∧ checkThrClass r cK = true) := by
          intro hrk
          have hst := hgap_sK_true hrk
          have h0 := (hsK_rel hrk).2 hst
          refine ⟨fun hf => absurd hst (by simp [hf]),
                  fun _ => ⟨fun c' hc' => h0.1 c' (by simp [hc']), h0.2⟩⟩
        have hgap_vacuous : ∀ hrk : r.k ≤ 903, sK = true → GapClassCoveredInt r t fn fd Dint aG j := by
          intro hrk hst x hxt hbx hx_half hcls
          have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
          have hj_lt : j < r.k := ((hsK_rel hrk).2 hst).1 ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩ (by simp)
          obtain ⟨cK, hcK, hKeq, hKthr⟩ := ((hsK_rel hrk).2 hst).2
          have hKcv := hcv_blk cK hcK
          have hKp := initClassValid_pos hrows hKcv
          unfold checkThrClass at hKthr
          simp only [Bool.and_eq_true, Nat.ble_eq] at hKthr
          have hu : (r.yn : ℝ) / r.yd ≤ tbl.ub r.k := by
            rw [← hKeq, ← hKp.2.2.2.2.2, div_le_div_iff₀ (by exact_mod_cast hypos) (by exact_mod_cast hKp.2.2.2.1)]
            exact_mod_cast hKthr.1.2
          have hle_b : tbl.ub r.k ≤ tbl.b j := by
            unfold Table.ub; exact tbl_WF.b_anti (by omega) (by change r.k - 1 ≤ 903; omega)
          linarith [hcs.2.2.1]
        by_cases hanc_match : 0 < r.anc ∧ j = r.anc
        · have hanc_b : (Nat.blt 0 r.anc && Nat.beq j r.anc) = true := by
            simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
            exact hanc_match
          have hca : checkAncClass r ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩ = true := hprops_c.2.2 hanc_match
          rw [hanc_b, hca]; dsimp only
          have hj342 : j ≤ 342 := by have := (hanc_facts hanc_match.1).2.1; omega
          have haf := chkAncClass_facts hrows r hcv hca hj342 hxpos hypos hwd_pos hw_le
          dsimp only at haf
          set gn := r.yd * ubd - r.yn * ubd - ubn * r.yd
          set gd := r.yd * ubd
          set bnNum := (r.wd - r.wn) * (gn * bjd - bjn * gd)
          set bnDen := r.wd * gd * bjd
          set ancD := (dd + dn) * bnDen
          set lowN := dd * bnDen - dn * bnNum
          set hiN := dd * bnDen + dd * bnNum
          obtain ⟨hdom1, hcov1⟩ := pushInt1_spec Dint bjn bjd (SV * lowN) ancD bU aU hcp.1 hcp.2.1 haf.2.2.1 hlast_c hdomU
          set p1 := pushInt1 Dint bjn bjd (SV * lowN) ancD bU aU
          have hb_lt_g : (bjn : ℝ) / bjd < (gn : ℝ) / gd := by
            rw [hcp.2.2.2.2.1, ← haf.2.2.2.2.2.1]; exact haf.2.2.2.2.1
          obtain ⟨hdom2, hcov2⟩ := pushInt1_spec Dint gn gd (SV * hiN) ancD p1.1 p1.2 haf.1 haf.2.1 haf.2.2.1 hb_lt_g.le hdom1
          set p2 := pushInt1 Dint gn gd (SV * hiN) ancD p1.1 p1.2
          have hlast2 := afterLastS_of_le_ub hrows hcv haf.2.2.2.2.2.2.1.le (cs ++ tailCls)
            (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
            hpw_cons
          have ih := scanBlockInt_sound hrows hinv r Dint hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
            cs tailCls p2.1 p2.2 bG aG sK true ((gn : ℝ) / gd)
            (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
            (fun c' hc' => hprops c' (by simp [hc']))
            (fun hrk =>
              let hst := hgap_sK_true hrk
              let h0 := (hsK_rel hrk).2 hst
              ⟨fun hf => absurd hst (by simp [hf]), fun _ => ⟨fun c' hc' => h0.1 c' (by simp [hc']), h0.2⟩⟩)
            hlast2 hdom2 haG_pos
          refine ⟨fun e he => ih.1 e (pushInt1_sub _ _ _ _ _ _ _ e (pushInt1_sub _ _ _ _ _ _ _ e he)),
                  fun hrk e he => ih.2.1 hrk e he,
                  ih.2.2.1, ih.2.2.2.1, fun c' hc' => ?_, fun hrk => ?_⟩
          · rcases List.mem_cons.1 hc' with rfl | hc''
            · intro x _ hbx hx_half hcls
              have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
              have hnot_thr := not_isThr_of_ne_k hrows hcv_blk hk_ex hk904 hrk_le904 hxpos hypos ht_lo ht_hi hjrk
              have hwl := tbl_WF.wt_large t (mkRP r fn fd) hcv.1 hj342 hcs.2.2.1 hcs.2.2.2
              have hanc_eq : (mkRP r fn fd).anc = some j := by
                unfold mkRP; simp [hanc_match.1, hanc_match.2]
              rw [ite_eq_right hnot_thr, ite_eq_left hanc_eq] at hwl
              have hancG_eq : tbl.ancG (mkRP r fn fd).y j = (gn : ℝ) / gd := haf.2.2.2.2.2.1
              have hzA_eq : tbl.zA (mkRP r fn fd).y (mkRP r fn fd).w j = (lowN : ℝ) / ancD := haf.2.2.2.2.2.2.2.1
              have hzAB_eq : tbl.zA (mkRP r fn fd).y (mkRP r fn fd).w j +
                  tbl.ancB (mkRP r fn fd).y (mkRP r fn fd).w j = (hiN : ℝ) / ancD := haf.2.2.2.2.2.2.2.2
              rw [hancG_eq, hzA_eq] at hwl
              by_cases hxg : (gn : ℝ) / gd < x.size
              · rw [ite_eq_left hxg, show (lowN : ℝ) / ancD + tbl.ancB (mkRP r fn fd).y (mkRP r fn fd).w j =
                    tbl.zA (mkRP r fn fd).y (mkRP r fn fd).w j + tbl.ancB (mkRP r fn fd).y (mkRP r fn fd).w j by
                    rw [hzA_eq], hzAB_eq] at hwl
                have hwx : wt tbl t (mkRP r fn fd) x ≤ ((SV * hiN : Nat) : ℝ) / ((ancD : ℝ) * SV) := by
                  rw [Nat.cast_mul, hwl]
                  have : (SV : ℝ) ≠ 0 := by exact_mod_cast SV_pos.ne'
                  field_simp; rfl
                rcases hcov2 x.size (wt tbl t (mkRP r fn fd) x) hxg hwx with h1 | ⟨e, he, a, b, d1, d2⟩
                · exact Or.inl h1
                · exact Or.inr ⟨e, ih.1 e he, a, b, d1, d2⟩
              · rw [ite_eq_right hxg, add_zero] at hwl
                have hwx : wt tbl t (mkRP r fn fd) x ≤ ((SV * lowN : Nat) : ℝ) / ((ancD : ℝ) * SV) := by
                  rw [Nat.cast_mul, hwl]
                  have : (SV : ℝ) ≠ 0 := by exact_mod_cast SV_pos.ne'
                  field_simp; rfl
                have hxgt : (bjn : ℝ) / bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
                rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hwx with h1 | ⟨e, he, a, b, d1, d2⟩
                · exact Or.inl h1
                · exact Or.inr ⟨e, ih.1 e (pushInt1_sub _ _ _ _ _ _ _ e he), a, b, d1, d2⟩
            · exact ih.2.2.2.2.1 c' hc''
          · refine ⟨(ih.2.2.2.2.2 hrk).1, (ih.2.2.2.2.2 hrk).2.1, fun c' hc' => ?_⟩
            rcases List.mem_cons.1 hc' with rfl | hc''
            · intro x hxt hbx hx_half hcls
              rcases hgap_vacuous hrk (hgap_sK_true hrk) x hxt hbx hx_half hcls with h1 | ⟨e, he, a, b, d1, d2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨e, ih.2.1 hrk e he, a, b, d1, d2⟩
            · exact (ih.2.2.2.2.2 hrk).2.2 c' hc''
        · have hanc_b : (Nat.blt 0 r.anc && Nat.beq j r.anc) = false := by
            cases h1 : Nat.blt 0 r.anc <;> cases h2 : Nat.beq j r.anc
            · rfl
            · rfl
            · rfl
            · exact absurd ⟨Nat.ble_eq.mp h1, Nat.eq_of_beq_eq_true h2⟩ hanc_match
          rw [hanc_b]; dsimp only
          obtain ⟨hdom1, hcov1⟩ := pushInt1_spec Dint bjn bjd num M bU aU hcp.1 hcp.2.1 hM_pos hlast_c hdomU
          set p1 := pushInt1 Dint bjn bjd num M bU aU
          have hlast1 := afterLastS_of_le_ub hrows hcv hb_le_ub (cs ++ tailCls)
            (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
            hpw_cons
          have ih := scanBlockInt_sound hrows hinv r Dint hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
            cs tailCls p1.1 p1.2 bG aG sK sA ((bjn : ℝ) / bjd)
            (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
            (fun c' hc' => hprops c' (by simp [hc']))
            (fun hrk =>
              let hst := hgap_sK_true hrk
              let h0 := (hsK_rel hrk).2 hst
              ⟨fun hf => absurd hst (by simp [hf]), fun _ => ⟨fun c' hc' => h0.1 c' (by simp [hc']), h0.2⟩⟩)
            hlast1 hdom1 haG_pos
          refine ⟨fun e he => ih.1 e (pushInt1_sub _ _ _ _ _ _ _ e he),
                  fun hrk e he => ih.2.1 hrk e he,
                  ih.2.2.1, ih.2.2.2.1, fun c' hc' => ?_, fun hrk => ?_⟩
          · rcases List.mem_cons.1 hc' with rfl | hc''
            · intro x _ hbx hx_half hcls
              have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
              have hnot_thr := not_isThr_of_ne_k hrows hcv_blk hk_ex hk904 hrk_le904 hxpos hypos ht_lo ht_hi hjrk
              have hnot_anc : (mkRP r fn fd).anc ≠ some j := by
                intro ha; unfold mkRP at ha
                split_ifs at ha with hanc0
                simp only [Option.some.injEq] at ha; exact hanc_match ⟨hanc0, ha.symm⟩
              have hwt := class_wt_other hrows hinv hd_lt ht_lt r fn fd hwd_pos hw_le hc_mem hnot_thr hnot_anc hcs.2.2.1 hcs.2.2.2
              have hwx : wt tbl t (mkRP r fn fd) x ≤ (num : ℝ) / ((M : ℝ) * SV) := by
                rw [hwt]; exact hc_other_bound wUse hwu_eq
              have hxgt : (bjn : ℝ) / bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
              rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hwx with h1 | ⟨e, he, a, b, d1, d2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨e, ih.1 e he, a, b, d1, d2⟩
            · exact ih.2.2.2.2.1 c' hc''
          · refine ⟨(ih.2.2.2.2.2 hrk).1, (ih.2.2.2.2.2 hrk).2.1, fun c' hc' => ?_⟩
            rcases List.mem_cons.1 hc' with rfl | hc''
            · intro x hxt hbx hx_half hcls
              rcases hgap_vacuous hrk (hgap_sK_true hrk) x hxt hbx hx_half hcls with h1 | ⟨e, he, a, b, d1, d2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨e, ih.2.1 hrk e he, a, b, d1, d2⟩
            · exact (ih.2.2.2.2.2 hrk).2.2 c' hc''

lemma scanBlocksInt_sound_aux (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd : Nat} (Dint : Nat)
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (hk_ex : r.k ≤ 903 → ∃ c ∈ flatCls st.blocks, c.j = r.k ∧ checkThrClass r c = true)
    (hk904 : r.k = 904 → ∃ c0 ∈ flatCls st.blocks, c0.j = 903 ∧ r.yn * c0.bjd ≤ c0.bjn * r.yd)
    (hcv_blk : ∀ c ∈ flatCls st.blocks, initClassValid c)
    (hprops_blk : ∀ c ∈ flatCls st.blocks,
      (r.k < c.j → c.bjn * r.yd < r.yn * c.bjd) ∧
      (c.j = r.k → checkThrClass r c = true) ∧
      (0 < r.anc ∧ c.j = r.anc → checkAncClass r c = true)) :
    ∀ (blocks : List (Nat × List ClassSt)) (bU : Nat) (aU : List (Nat × Nat × Nat))
      (bG : Nat) (aG : List (Nat × Nat × Nat)) (sK sA : Bool) (lastS : ℝ),
    (∀ c ∈ flatCls blocks, c ∈ flatCls st.blocks) →
    ((flatCls blocks).map (·.j)).Pairwise (· > ·) →
    (r.k ≤ 903 →
      (sK = false → bG = bU ∧ aG = aU ∧ ∃ cK ∈ flatCls blocks, cK.j = r.k) ∧
      (sK = true → (∀ c ∈ flatCls blocks, c.j < r.k) ∧
        ∃ cK ∈ flatCls st.blocks, cK.j = r.k ∧ checkThrClass r cK = true)) →
    AfterLastS lastS (flatCls blocks) →
    DomInt lastS bU aU →
    (∀ e ∈ aG, 0 < e.1 ∧ 0 < e.2.1) →
    let wLo := (SV * r.wn) / r.wd
    let wHi := (SV * r.wn + r.wd - 1) / r.wd
    let res := scanBlocksInt r wLo wHi Dint blocks bU aU bG aG sK sA
    (∀ e ∈ aU, e ∈ res.2.2.1) ∧
    (r.k ≤ 903 → ∀ e ∈ aG, e ∈ res.2.2.2) ∧
    (∀ e ∈ res.2.2.1, 0 < e.1 ∧ 0 < e.2.1) ∧
    (∀ e ∈ res.2.2.2, 0 < e.1 ∧ 0 < e.2.1) ∧
    (∀ c ∈ flatCls blocks, ClassCoveredInt r t fn fd Dint res.2.2.1 c.j) ∧
    (∀ x : Item, x.size < 1 - t → 1 / 2 < x.size →
      wt tbl t (mkRP r fn fd) x ≤ ((Dint : ℝ) / SV) * x.size ∨
      ∃ e ∈ res.2.2.1, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
        wt tbl t (mkRP r fn fd) x - ((Dint : ℝ) / SV) * x.size ≤ (e.2.2 : ℝ) / SV) ∧
    (r.k ≤ 903 → ∀ c ∈ flatCls blocks, GapClassCoveredInt r t fn fd Dint res.2.2.2 c.j)
  | [], bU, aU, bG, aG, sK, sA, lastS, _, _, _, hlast, hdomU, haG_pos => by
    have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo hbasic
    rcases hbf with ⟨_, _, _, _, hwd_pos, _, _, _, _, _, _, hw_le, _, _, _, _⟩
    dsimp only [scanBlocksInt, flatCls]
    set wHi := (SV * r.wn + r.wd - 1) / r.wd
    have hp1 := pushInt1_spec Dint 1 2 wHi 1 bU aU (by omega) (by omega) (by omega) (by simpa using hlast.1) hdomU
    set aU' := (pushInt1 Dint 1 2 wHi 1 bU aU).2
    have hwu := w_int_upper_sound 0 1 r.wn r.wd hwd_pos hw_le
    dsimp only at hwu
    refine ⟨?_, ?_, ?_, ?_, fun _ hc => by simp at hc, ?_, fun _ _ hc => by simp at hc⟩
    · intro e he; rw [List.mem_reverse]; exact pushInt1_sub _ _ _ _ _ _ _ e he
    · intro _ e he; rwa [List.mem_reverse]
    · intro e he; rw [List.mem_reverse] at he; have h := hp1.1.1 e he; exact ⟨h.1, h.2.1⟩
    · intro e he; rw [List.mem_reverse] at he; exact haG_pos e he
    · intro x hxt hhalf
      have hwt := Table.WF.wt_huge (τ := tbl) t (mkRP r fn fd) hhalf
      have hcw : chargeOf t ((r.wn : ℝ) / r.wd) x.size = (r.wn : ℝ) / r.wd := by
        unfold chargeOf
        rw [ite_eq_left hhalf, ite_eq_right (not_le.2 hxt)]
      have hwx : wt tbl t (mkRP r fn fd) x ≤ (wHi : ℝ) / ((1 : Nat) * SV) := by
        rw [hwt, show (mkRP r fn fd).w = (r.wn : ℝ) / r.wd by rfl, hcw]
        simpa using hwu.2.1
      have hxgt : ((1 : Nat) : ℝ) / (2 : Nat) < x.size := by simpa using hhalf
      rcases hp1.2 x.size (wt tbl t (mkRP r fn fd) x) hxgt hwx with h1 | ⟨e, he, a, b, c1, d1⟩
      · exact Or.inl h1
      · exact Or.inr ⟨e, List.mem_reverse.2 he, a, b, c1, d1⟩
  | (minJ, cs) :: rest, bU, aU, bG, aG, sK, sA, lastS, hmem, hpw, hsK_rel, hlast, hdomU, haG_pos => by
    dsimp only [scanBlocksInt]
    rw [flatCls, List.flatMap_cons] at hmem hpw hsK_rel hlast ⊢
    dsimp only at hmem hpw hsK_rel hlast ⊢
    rw [List.map_append] at hpw
    have hb := scanBlockInt_sound hrows hinv r Dint hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
      cs (flatCls rest) bU aU bG aG sK sA lastS
      (fun c hc => hmem c (List.mem_append_left _ hc))
      (fun c hc => hmem c (List.mem_append_right _ hc))
      hpw
      (fun c hc => hprops_blk c (hmem c (List.mem_append_left _ hc)))
      hsK_rel hlast hdomU haG_pos
    set rb := scanBlockInt r ((SV * r.wn) / r.wd) ((SV * r.wn + r.wd - 1) / r.wd) Dint cs bU aU bG aG sK sA
    obtain ⟨lastS', hlast', hdom'⟩ := hb.2.2.2.1
    have hp_rest : ((flatCls rest).map (·.j)).Pairwise (· > ·) :=
      (List.pairwise_append.1 hpw).2.1
    have ih := scanBlocksInt_sound_aux hrows hinv r Dint hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk hprops_blk
      rest rb.2.2.1 rb.2.2.2.1 rb.2.2.2.2.1 rb.2.2.2.2.2 rb.1 rb.2.1 lastS'
      (fun c hc => hmem c (List.mem_append_right _ hc)) hp_rest (fun hrk => ⟨(hb.2.2.2.2.2 hrk).1, (hb.2.2.2.2.2 hrk).2.1⟩)
      hlast' hdom' hb.2.2.1
    refine ⟨fun e he => ih.1 e (hb.1 e he),
            fun hrk e he => ih.2.1 hrk e (hb.2.1 hrk e he),
            ih.2.2.1, ih.2.2.2.1, fun c hc => ?_, ih.2.2.2.2.2.1, fun hrk c hc => ?_⟩
    · rw [List.mem_append] at hc
      rcases hc with hcs | hrest
      · intro x hxt hbx hx_half hcls
        rcases hb.2.2.2.2.1 c hcs x hxt hbx hx_half hcls with h1 | ⟨e, he, a, b, d1, d2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨e, ih.1 e he, a, b, d1, d2⟩
      · exact ih.2.2.2.2.1 c hrest
    · rw [List.mem_append] at hc
      rcases hc with hcs | hrest
      · intro x hxt hbx hx_half hcls
        rcases (hb.2.2.2.2.2 hrk).2.2 c hcs x hxt hbx hx_half hcls with h1 | ⟨e, he, a, b, d1, d2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨e, ih.2.1 hrk e he, a, b, d1, d2⟩
      · exact ih.2.2.2.2.2.2 hrk c hrest

theorem scanBlocksInt_sound (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd Dint : Nat}
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (hDint_tiny : (fn : ℝ) / fd * tbl.tinyD t ((r.wn : ℝ) / r.wd) ≤ (Dint : ℝ) / SV)
    (hk904 : r.k = 904 → ∃ c0 ∈ flatCls st.blocks, c0.j = 903 ∧ r.yn * c0.bjd ≤ c0.bjn * r.yd)
    {uEnts gEnts : List (Nat × Nat × Nat)}
    (hscan : scanBlocksInt r ((SV * r.wn) / r.wd) ((SV * r.wn + r.wd - 1) / r.wd) Dint
      st.blocks 0 [] 0 [] (Nat.beq r.k 904) (Nat.beq r.anc 0) = (true, true, uEnts, gEnts)) :
    (∀ e ∈ uEnts, 0 < e.1 ∧ 0 < e.2.1) ∧
    (∀ e ∈ gEnts, 0 < e.1 ∧ 0 < e.2.1) ∧
    (∀ x : Item, x.size < 1 - t →
      wt tbl t (mkRP r fn fd) x ≤ ((Dint : ℝ) / SV) * x.size ∨
      ∃ e ∈ uEnts, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
        wt tbl t (mkRP r fn fd) x - ((Dint : ℝ) / SV) * x.size ≤ (e.2.2 : ℝ) / SV) ∧
    (r.k ≤ 903 → ∀ x : Item, x.size ≤ t →
      wt tbl t (mkRP r fn fd) x ≤ ((Dint : ℝ) / SV) * x.size ∨
      ∃ e ∈ gEnts, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
        wt tbl t (mkRP r fn fd) x - ((Dint : ℝ) / SV) * x.size ≤ (e.2.2 : ℝ) / SV) := by
  have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo hbasic
  rcases hbf with ⟨hxpos, hypos, _, _, _, _, hxy_nat, _, h2y, _, _, _, _, _, hrk_range, _⟩
  obtain ⟨hcv_all, hpw, _, hk_ex, _, hprops⟩ :=
    scan_classes_all_props hrows hinv.1 hxpos hypos hxy_nat hrk_range hscan
  have hlast0 : AfterLastS 0 (flatCls st.blocks) :=
    ⟨by norm_num, fun c _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  have haux := scanBlocksInt_sound_aux hrows hinv r Dint hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_all hprops
    st.blocks 0 [] 0 [] (Nat.beq r.k 904) (Nat.beq r.anc 0) 0
    (fun _ h => h) hpw
    (fun hrk => by
      have hne904 : Nat.beq r.k 904 = false := nat_beq_false (by omega)
      refine ⟨fun _ => ⟨rfl, rfl, ?_⟩, fun ht => by rw [hne904] at ht; cases ht⟩
      obtain ⟨cK, hcK, hKeq, _⟩ := hk_ex hrk
      exact ⟨cK, hcK, hKeq⟩)
    hlast0 domInt_nil (fun _ h => by simp at h)
  dsimp only at haux
  rw [hscan] at haux
  dsimp only at haux
  have hspec := initSweepState_spec hrows
  have hmapj : (flatCls st.blocks).map (·.j) = (List.range' 2 902).reverse := by
    rw [← flatCls_j_map_eq hinv.1, hspec.1]
  have htiny_wt : ∀ x : Item, ¬ tbl.b tbl.M < x.size →
      wt tbl t (mkRP r fn fd) x ≤ ((Dint : ℝ) / SV) * x.size := by
    intro x hx
    have hnot_half : ¬ 1 / 2 < x.size := by
      have := tbl_WF.b_le_half tbl_WF.M_ge le_rfl; linarith
    unfold wt
    rw [ite_eq_right hnot_half, ite_eq_right hx]
    exact mul_le_mul_of_nonneg_right hDint_tiny x.pos.le
  refine ⟨haux.2.2.1, haux.2.2.2.1, fun x hx1t => ?_, fun hrk x hxt => ?_⟩
  · by_cases hxM : tbl.b tbl.M < x.size
    · by_cases hxhalf : 1 / 2 < x.size
      · exact haux.2.2.2.2.2.1 x hx1t hxhalf
      · have hcs := tbl_WF.cls_spec hxM (not_lt.1 hxhalf)
        have hjmem : tbl.cls x.size ∈ (flatCls st.blocks).map (·.j) := by
          rw [hmapj, List.mem_reverse, List.mem_range'_1]
          have hcM : tbl.cls x.size ≤ 903 := hcs.2.1
          exact ⟨hcs.1, by omega⟩
        obtain ⟨c, hc, hcj⟩ := List.mem_map.1 hjmem
        exact haux.2.2.2.2.1 c hc x hx1t hxM (not_lt.1 hxhalf) hcj.symm
    · exact Or.inl (htiny_wt x hxM)
  · by_cases hxM : tbl.b tbl.M < x.size
    · have hhalf : x.size ≤ 1 / 2 := by
        have hy_half : (r.yn : ℝ) / r.yd ≤ 1 / 2 := by
          rw [div_le_iff₀ (by exact_mod_cast hypos)]
          have : (2 : ℝ) * r.yn ≤ r.yd := by exact_mod_cast h2y
          linarith
        linarith
      have hcs := tbl_WF.cls_spec hxM hhalf
      have hjmem : tbl.cls x.size ∈ (flatCls st.blocks).map (·.j) := by
        rw [hmapj, List.mem_reverse, List.mem_range'_1]
        have hcM : tbl.cls x.size ≤ 903 := hcs.2.1
        exact ⟨hcs.1, by omega⟩
      obtain ⟨c, hc, hcj⟩ := List.mem_map.1 hjmem
      exact haux.2.2.2.2.2.2 hrk c hc x hxt hxM hhalf hcj.symm
    · exact Or.inl (htiny_wt x hxM)

lemma wLo_wHi_le_SV (wn wd : Nat) (hwd : 0 < wd) (hw : wn ≤ wd) :
    (SV * wn) / wd ≤ SV ∧ (SV * wn + wd - 1) / wd ≤ SV := by
  have hmul : SV * wn ≤ SV * wd := Nat.mul_le_mul_left SV hw
  refine ⟨Nat.div_le_of_le_mul (by rwa [Nat.mul_comm wd SV]), ?_⟩
  have hlt : SV * wn + wd - 1 < wd * (SV + 1) := by
    have : wd * (SV + 1) = SV * wd + wd := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm wd SV]
    omega
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)

lemma num_eq_pq (wLo wHi swLo swHi P Q : Nat) (hwHi : wHi ≤ SV)
    (hswLo : swLo = SV - wLo) (hswHi : swHi = SV - wHi) :
    (match Nat.beq P Q with
     | true => P * SV
     | false => match Nat.ble P Q with | true => P * swHi + Q * wHi | false => P * swLo + Q * wLo) =
    (let wUse := match Nat.ble P Q with | true => wHi | false => wLo
     P * (SV - wUse) + Q * wUse) := by
  cases hbeq : Nat.beq P Q
  · dsimp only
    cases hble : Nat.ble P Q <;> simp [hswLo, hswHi]
  · have heq : P = Q := Nat.eq_of_beq_eq_true hbeq
    subst heq
    have hble : Nat.ble P P = true := Nat.ble_eq.mpr le_rfl
    dsimp only
    rw [hble]; dsimp only
    rw [← Nat.mul_add, Nat.sub_add_cancel hwHi]

lemma scanBlockPlain_eq_above (r : DualRow) (wLo wHi swLo swHi Dint : Nat)
    (hwHi : wHi ≤ SV) (hswLo : swLo = SV - wLo) (hswHi : swHi = SV - wHi) :
    ∀ (cs : List ClassSt) (bU : Nat) (aU : List (Nat × Nat × Nat))
      (bG : Nat) (aG : List (Nat × Nat × Nat)) (sK sA : Bool),
    (∀ c ∈ cs, r.k < c.j ∧ c.bjn * r.yd < r.yn * c.bjd) →
    (cs = [] → bG = bU ∧ aG = aU) →
    scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA =
      let res := scanBlockPlain wLo wHi swLo swHi Dint cs bU aU
      (sK, sA, res.1, res.2, res.1, res.2)
  | [], bU, aU, bG, aG, sK, sA, _, hnil => by
    obtain ⟨rfl, rfl⟩ := hnil rfl
    rfl
  | c :: rest, bU, aU, bG, aG, sK, sA, hprops, _ => by
    have hc := hprops c (by simp)
    have hlt1 : Nat.blt r.k c.j = true := Nat.ble_eq.mpr hc.1
    have hlt2 : Nat.blt (c.bjn * r.yd) (r.yn * c.bjd) = true := Nat.ble_eq.mpr hc.2
    rcases c with ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩
    dsimp only at hlt1 hlt2
    dsimp only [scanBlockInt, scanBlockPlain]
    rw [hlt1]; dsimp only
    rw [hlt2]; dsimp only
    have hnum := num_eq_pq wLo wHi swLo swHi P Q hwHi hswLo hswHi
    dsimp only at hnum
    rw [hnum]
    unfold pushInt1
    dsimp only
    cases hble : Nat.ble
      ((P * (SV - match Nat.ble P Q with | true => wHi | false => wLo) +
        Q * match Nat.ble P Q with | true => wHi | false => wLo) * bjd)
      (M * (bU * bjd + Dint * bjn))
    · dsimp only
      exact scanBlockPlain_eq_above r wLo wHi swLo swHi Dint hwHi hswLo hswHi
        rest _ _ _ _ sK sA (fun c' hc' => hprops c' (by simp [hc'])) (fun _ => ⟨rfl, rfl⟩)
    · dsimp only
      exact scanBlockPlain_eq_above r wLo wHi swLo swHi Dint hwHi hswLo hswHi
        rest bU aU bU aU sK sA (fun c' hc' => hprops c' (by simp [hc'])) (fun _ => ⟨rfl, rfl⟩)

lemma scanBlockPlain_eq_below (r : DualRow) (wLo wHi swLo swHi Dint : Nat)
    (hwHi : wHi ≤ SV) (hswLo : swLo = SV - wLo) (hswHi : swHi = SV - wHi) :
    ∀ (cs : List ClassSt) (bU : Nat) (aU : List (Nat × Nat × Nat))
      (bG : Nat) (aG : List (Nat × Nat × Nat)),
    (∀ c ∈ cs, c.j < r.k ∧ (0 < r.anc → c.j < r.anc)) →
    scanBlockInt r wLo wHi Dint cs bU aU bG aG true true =
      let res := scanBlockPlain wLo wHi swLo swHi Dint cs bU aU
      (true, true, res.1, res.2, bG, aG)
  | [], bU, aU, bG, aG, _ => rfl
  | c :: rest, bU, aU, bG, aG, hprops => by
    have hc := hprops c (by simp)
    have hlt1 : Nat.blt r.k c.j = false := by
      cases h : Nat.blt r.k c.j
      · rfl
      · have : r.k < c.j := Nat.ble_eq.mp h; omega
    have heq1 : Nat.beq c.j r.k = false := nat_beq_false (by omega)
    have hanc1 : (Nat.blt 0 r.anc && Nat.beq c.j r.anc) = false := by
      cases h1 : Nat.blt 0 r.anc <;> cases h2 : Nat.beq c.j r.anc
      · rfl
      · rfl
      · rfl
      · have ha0 : 0 < r.anc := Nat.ble_eq.mp h1
        have haeq : c.j = r.anc := Nat.eq_of_beq_eq_true h2
        have := hc.2 ha0; omega
    rcases c with ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩
    dsimp only at hlt1 heq1 hanc1
    dsimp only [scanBlockInt, scanBlockPlain]
    rw [hlt1]; dsimp only
    rw [heq1]; dsimp only
    rw [hanc1]; dsimp only
    have hnum := num_eq_pq wLo wHi swLo swHi P Q hwHi hswLo hswHi
    dsimp only at hnum
    rw [hnum]
    unfold pushInt1
    dsimp only
    cases hble : Nat.ble
      ((P * (SV - match Nat.ble P Q with | true => wHi | false => wLo) +
        Q * match Nat.ble P Q with | true => wHi | false => wLo) * bjd)
      (M * (bU * bjd + Dint * bjn))
    · dsimp only
      exact scanBlockPlain_eq_below r wLo wHi swLo swHi Dint hwHi hswLo hswHi
        rest _ _ bG aG (fun c' hc' => hprops c' (by simp [hc']))
    · dsimp only
      exact scanBlockPlain_eq_below r wLo wHi swLo swHi Dint hwHi hswLo hswHi
        rest bU aU bG aG (fun c' hc' => hprops c' (by simp [hc']))

lemma scanBlocksOpt_meta (r : DualRow) (wLo wHi swLo swHi Dint : Nat) :
    ∀ blocks bU aU bG aG sK sA,
    let res := scanBlocksOpt r wLo wHi swLo swHi Dint blocks bU aU bG aG sK sA
    (res.1 = true → sK = true ∨ ∃ c ∈ flatCls blocks, c.j = r.k ∧ checkThrClass r c = true) ∧
    (res.2.1 = true → sA = true ∨ ∃ c ∈ flatCls blocks, 0 < r.anc ∧ c.j = r.anc ∧ checkAncClass r c = true)
  | [], bU, aU, bG, aG, sK, sA => by
    simp [scanBlocksOpt, flatCls]
  | (minJ, cs) :: rest, bU, aU, bG, aG, sK, sA => by
    dsimp only [scanBlocksOpt]
    by_cases hlt : r.k < minJ
    · have hblt : Nat.blt r.k minJ = true := Nat.ble_eq.mpr hlt
      rw [hblt]; dsimp only
      have ih := scanBlocksOpt_meta r wLo wHi swLo swHi Dint rest
        (scanBlockPlain wLo wHi swLo swHi Dint cs bU aU).1
        (scanBlockPlain wLo wHi swLo swHi Dint cs bU aU).2
        (scanBlockPlain wLo wHi swLo swHi Dint cs bU aU).1
        (scanBlockPlain wLo wHi swLo swHi Dint cs bU aU).2 sK sA
      refine ⟨fun h1 => ?_, fun h2 => ?_⟩
      · rcases ih.1 h1 with hs | ⟨c, hc, h⟩
        · exact Or.inl hs
        · exact Or.inr ⟨c, by simp only [flatCls, List.flatMap_cons, List.mem_append]; right; exact hc, h⟩
      · rcases ih.2 h2 with hs | ⟨c, hc, h⟩
        · exact Or.inl hs
        · exact Or.inr ⟨c, by simp only [flatCls, List.flatMap_cons, List.mem_append]; right; exact hc, h⟩
    · have hblt : Nat.blt r.k minJ = false := by
        cases h : Nat.blt r.k minJ
        · rfl
        · exact absurd (Nat.ble_eq.mp h) hlt
      rw [hblt]; dsimp only
      by_cases hseen : sK = true ∧ sA = true
      · have hbs : (sK && sA) = true := by simp [hseen.1, hseen.2]
        rw [hbs]; dsimp only
        refine ⟨fun _ => Or.inl hseen.1, fun _ => Or.inl hseen.2⟩
      · have hbs : (sK && sA) = false := by
          cases sK <;> cases sA <;> simp_all
        rw [hbs]; dsimp only
        have hb := scanBlockInt_seen_mono r wLo wHi Dint cs bU aU bG aG sK sA
        have ih := scanBlocksOpt_meta r wLo wHi swLo swHi Dint rest
          (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).2.2.1
          (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).2.2.2.1
          (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).2.2.2.2.1
          (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).2.2.2.2.2
          (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).1
          (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).2.1
        refine ⟨fun h1 => ?_, fun h2 => ?_⟩
        · rcases ih.1 h1 with hsK' | ⟨c, hc, h⟩
          · rcases hb.1 hsK' with hsK | ⟨c, hc, h⟩
            · exact Or.inl hsK
            · exact Or.inr ⟨c, by simp only [flatCls, List.flatMap_cons, List.mem_append]; left; exact hc, h⟩
          · exact Or.inr ⟨c, by simp only [flatCls, List.flatMap_cons, List.mem_append]; right; exact hc, h⟩
        · rcases ih.2 h2 with hsA' | ⟨c, hc, h⟩
          · rcases hb.2 hsA' with hsA | ⟨c, hc, h⟩
            · exact Or.inl hsA
            · exact Or.inr ⟨c, by simp only [flatCls, List.flatMap_cons, List.mem_append]; left; exact hc, h⟩
          · exact Or.inr ⟨c, by simp only [flatCls, List.flatMap_cons, List.mem_append]; right; exact hc, h⟩

lemma scanBlocksOpt_eq_scanBlocksInt_aux (r : DualRow) (wLo wHi swLo swHi Dint : Nat)
    (hwHi : wHi ≤ SV) (hswLo : swLo = SV - wLo) (hswHi : swHi = SV - wHi) :
    ∀ (blocks : List (Nat × List ClassSt)) (bU : Nat) (aU : List (Nat × Nat × Nat))
      (bG : Nat) (aG : List (Nat × Nat × Nat)) (sK sA : Bool),
    BlocksSplitInv blocks →
    ((flatCls blocks).map (·.j)).Pairwise (· > ·) →
    (∀ c ∈ flatCls blocks, r.k < c.j → c.bjn * r.yd < r.yn * c.bjd) →
    (sK = true → ∀ c ∈ flatCls blocks, c.j < r.k) →
    (sA = true → 0 < r.anc → ∀ c ∈ flatCls blocks, c.j < r.anc) →
    scanBlocksOpt r wLo wHi swLo swHi Dint blocks bU aU bG aG sK sA =
      scanBlocksInt r wLo wHi Dint blocks bU aU bG aG sK sA
  | [], bU, aU, bG, aG, sK, sA, _, _, _, _, _ => rfl
  | (minJ, cs) :: rest, bU, aU, bG, aG, sK, sA, hsplit, hpw, hby, hsK, hsA => by
    have hsplit0 := hsplit [] minJ cs rest rfl
    have hsplit_rest : BlocksSplitInv rest := fun pre m c' post h =>
      hsplit ((minJ, cs) :: pre) m c' post (by simp [h])
    rw [flatCls, List.flatMap_cons] at hpw hby hsK hsA
    dsimp only at hpw hby hsK hsA
    rw [List.map_append] at hpw
    have hpw_rest : ((flatCls rest).map (·.j)).Pairwise (· > ·) :=
      (List.pairwise_append.1 hpw).2.1
    have hby_rest : ∀ c ∈ flatCls rest, r.k < c.j → c.bjn * r.yd < r.yn * c.bjd :=
      fun c hc => hby c (List.mem_append_right _ hc)
    dsimp only [scanBlocksOpt, scanBlocksInt]
    by_cases hlt : r.k < minJ
    · have hblt : Nat.blt r.k minJ = true := Nat.ble_eq.mpr hlt
      rw [hblt]; dsimp only
      have hcs_props : ∀ c ∈ cs, r.k < c.j ∧ c.bjn * r.yd < r.yn * c.bjd := by
        intro c hc
        have hrk_c : r.k < c.j := lt_of_lt_of_le hlt (hsplit0.2.1 c hc)
        exact ⟨hrk_c, hby c (List.mem_append_left _ hc) hrk_c⟩
      have heq_blk := scanBlockPlain_eq_above r wLo wHi swLo swHi Dint hwHi hswLo hswHi
        cs bU aU bG aG sK sA hcs_props (fun hnil => absurd hnil hsplit0.1)
      rw [heq_blk]; dsimp only
      have hsK_rest : sK = true → ∀ c ∈ flatCls rest, c.j < r.k := fun h c hc =>
        hsK h c (List.mem_append_right _ hc)
      have hsA_rest : sA = true → 0 < r.anc → ∀ c ∈ flatCls rest, c.j < r.anc := fun h ha c hc =>
        hsA h ha c (List.mem_append_right _ hc)
      exact scanBlocksOpt_eq_scanBlocksInt_aux r wLo wHi swLo swHi Dint hwHi hswLo hswHi
        rest _ _ _ _ sK sA hsplit_rest hpw_rest hby_rest hsK_rest hsA_rest
    · have hblt : Nat.blt r.k minJ = false := by
        cases h : Nat.blt r.k minJ
        · rfl
        · exact absurd (Nat.ble_eq.mp h) hlt
      rw [hblt]; dsimp only
      by_cases hseen : sK = true ∧ sA = true
      · rcases hseen with ⟨rfl, rfl⟩
        have hbs : (true && true) = true := rfl
        rw [hbs]; dsimp only
        have hcs_props : ∀ c ∈ cs, c.j < r.k ∧ (0 < r.anc → c.j < r.anc) := by
          intro c hc
          exact ⟨hsK rfl c (List.mem_append_left _ hc), fun ha => hsA rfl ha c (List.mem_append_left _ hc)⟩
        have heq_blk := scanBlockPlain_eq_below r wLo wHi swLo swHi Dint hwHi hswLo hswHi
          cs bU aU bG aG hcs_props
        rw [heq_blk]; dsimp only
        have hsK_rest : true = true → ∀ c ∈ flatCls rest, c.j < r.k := fun h c hc =>
          hsK h c (List.mem_append_right _ hc)
        have hsA_rest : true = true → 0 < r.anc → ∀ c ∈ flatCls rest, c.j < r.anc := fun h ha c hc =>
          hsA h ha c (List.mem_append_right _ hc)
        exact scanBlocksOpt_eq_scanBlocksInt_aux r wLo wHi swLo swHi Dint hwHi hswLo hswHi
          rest _ _ bG aG true true hsplit_rest hpw_rest hby_rest hsK_rest hsA_rest
      · have hbs : (sK && sA) = false := by
          cases sK <;> cases sA <;> simp_all
        rw [hbs]; dsimp only
        have hmono := scanBlockInt_seen_mono r wLo wHi Dint cs bU aU bG aG sK sA
        set rb := scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA
        have hsK_rest : rb.1 = true → ∀ c ∈ flatCls rest, c.j < r.k := by
          intro h1 c hc
          rcases hmono.1 h1 with hprev | ⟨c₀, hc₀, hc₀j, _⟩
          · exact hsK hprev c (List.mem_append_right _ hc)
          · have hcross := (List.pairwise_append.1 hpw).2.2 c₀.j (List.mem_map_of_mem hc₀) c.j (List.mem_map_of_mem hc)
            omega
        have hsA_rest : rb.2.1 = true → 0 < r.anc → ∀ c ∈ flatCls rest, c.j < r.anc := by
          intro h2 ha c hc
          rcases hmono.2 h2 with hprev | ⟨c₀, hc₀, _, hc₀a, _⟩
          · exact hsA hprev ha c (List.mem_append_right _ hc)
          · have hcross := (List.pairwise_append.1 hpw).2.2 c₀.j (List.mem_map_of_mem hc₀) c.j (List.mem_map_of_mem hc)
            omega
        exact scanBlocksOpt_eq_scanBlocksInt_aux r wLo wHi swLo swHi Dint hwHi hswLo hswHi
          rest rb.2.2.1 rb.2.2.2.1 rb.2.2.2.2.1 rb.2.2.2.2.2 rb.1 rb.2.1
          hsplit_rest hpw_rest hby_rest hsK_rest hsA_rest

theorem scanBlocksOpt_eq_scanBlocksInt (hrows : checkAllRowsOK = true) {blocks : List (Nat × List ClassSt)}
    (hskel : sameSkeleton initSweepState.blocks blocks)
    {r : DualRow} (hxpos : 0 < r.xd) (hypos : 0 < r.yd) (hxy : r.xn * r.yd < r.yn * r.xd)
    (hwd_pos : 0 < r.wd) (hw_le : r.wn ≤ r.wd) (_hrk_range : r.k = 904 ∨ (2 ≤ r.k ∧ r.k ≤ 903))
    {Dint : Nat} {uEnts gEnts : List (Nat × Nat × Nat)}
    (hopt : scanBlocksOpt r ((SV * r.wn) / r.wd) ((SV * r.wn + r.wd - 1) / r.wd)
      (SV - (SV * r.wn) / r.wd) (SV - (SV * r.wn + r.wd - 1) / r.wd) Dint
      blocks 0 [] 0 [] (Nat.beq r.k 904) (Nat.beq r.anc 0) = (true, true, uEnts, gEnts)) :
    scanBlocksInt r ((SV * r.wn) / r.wd) ((SV * r.wn + r.wd - 1) / r.wd) Dint
      blocks 0 [] 0 [] (Nat.beq r.k 904) (Nat.beq r.anc 0) = (true, true, uEnts, gEnts) := by
  have hspec := initSweepState_spec hrows
  have hsplit : BlocksSplitInv blocks := sameSkeleton_blocksSplitInv hskel hspec.2.1
  have hmapj : (flatCls blocks).map (·.j) = (List.range' 2 902).reverse := by
    rw [← flatCls_j_map_eq hskel, hspec.1]
  have hpw : ((flatCls blocks).map (·.j)).Pairwise (· > ·) := by
    rw [hmapj]; exact range_desc_pairwise 2 902
  have hcv_all : ∀ c ∈ flatCls blocks, initClassValid c := fun c hc => by
    obtain ⟨c₀, hc₀, hm⟩ := forall₂_mem_right (sameSkeleton_flatCls_forall hskel) c hc
    exact sameClsMeta_initClassValid hm (hspec.2.2.1 c₀ hc₀).1
  have hwHi := (wLo_wHi_le_SV r.wn r.wd hwd_pos hw_le).2
  have hm := scanBlocksOpt_meta r ((SV * r.wn) / r.wd) ((SV * r.wn + r.wd - 1) / r.wd)
    (SV - (SV * r.wn) / r.wd) (SV - (SV * r.wn + r.wd - 1) / r.wd) Dint
    blocks 0 [] 0 [] (Nat.beq r.k 904) (Nat.beq r.anc 0)
  have hs1 : (scanBlocksOpt r ((SV * r.wn) / r.wd) ((SV * r.wn + r.wd - 1) / r.wd)
      (SV - (SV * r.wn) / r.wd) (SV - (SV * r.wn + r.wd - 1) / r.wd) Dint
      blocks 0 [] 0 [] (Nat.beq r.k 904) (Nat.beq r.anc 0)).1 = true := by rw [hopt]
  have hby : ∀ c ∈ flatCls blocks, r.k < c.j → c.bjn * r.yd < r.yn * c.bjd := by
    intro c hc hlt
    have hcv := hcv_all c hc
    have hcp := initClassValid_pos hrows hcv
    have hrk' : r.k ≤ 903 := by have := hcv.2.1; omega
    have hk_ex : ∃ cK ∈ flatCls blocks, cK.j = r.k ∧ checkThrClass r cK = true := by
      rcases hm.1 hs1 with h904 | hfound
      · have := Nat.eq_of_beq_eq_true h904; omega
      · exact hfound
    obtain ⟨cK, hcK, hKeq, hKthr⟩ := hk_ex
    have hKp := initClassValid_pos hrows (hcv_all cK hcK)
    have hKb : (cK.bjn : ℝ) / cK.bjd ≤ (r.xn : ℝ) / r.xd := by
      unfold checkThrClass at hKthr
      simp only [Bool.and_eq_true, Nat.ble_eq] at hKthr
      rw [div_le_div_iff₀ (by exact_mod_cast hKp.2.1) (by exact_mod_cast hxpos)]
      exact_mod_cast hKthr.1.1
    have hxyR : (r.xn : ℝ) / r.xd < (r.yn : ℝ) / r.yd := by
      rw [div_lt_div_iff₀ (by exact_mod_cast hxpos) (by exact_mod_cast hypos)]
      exact_mod_cast hxy
    have hlt_b : tbl.b c.j < tbl.b cK.j :=
      tbl_WF.b_strict (by rw [hKeq]; exact hlt) hcv.2.1
    have hcb : (c.bjn : ℝ) / c.bjd < (r.yn : ℝ) / r.yd := by
      calc (c.bjn : ℝ) / c.bjd = tbl.b c.j := hcp.2.2.2.2.1
        _ < tbl.b cK.j := hlt_b
        _ = (cK.bjn : ℝ) / cK.bjd := hKp.2.2.2.2.1.symm
        _ ≤ (r.xn : ℝ) / r.xd := hKb
        _ < (r.yn : ℝ) / r.yd := hxyR
    rw [div_lt_div_iff₀ (by exact_mod_cast hcp.2.1) (by exact_mod_cast hypos)] at hcb
    exact_mod_cast hcb
  have hsK_init : Nat.beq r.k 904 = true → ∀ c ∈ flatCls blocks, c.j < r.k := by
    intro h904 c hc
    have := Nat.eq_of_beq_eq_true h904
    have := (hcv_all c hc).2.1
    omega
  have hsA_init : Nat.beq r.anc 0 = true → 0 < r.anc → ∀ c ∈ flatCls blocks, c.j < r.anc := by
    intro ha0 ha
    have := Nat.eq_of_beq_eq_true ha0
    omega
  rw [← scanBlocksOpt_eq_scanBlocksInt_aux r _ _ _ _ Dint hwHi rfl rfl blocks 0 [] 0 []
    (Nat.beq r.k 904) (Nat.beq r.anc 0) hsplit hpw hby hsK_init hsA_init]
  exact hopt

def ClassCoveredEx (r : DualRow) (t : ℝ) (fn fd Dn Dd : Nat)
    (ents : List (Nat × Nat × Nat × Nat)) (j : Nat) : Prop :=
  ∀ x : Item, x.size < 1 - t → tbl.b tbl.M < x.size → x.size ≤ 1 / 2 → tbl.cls x.size = j →
    wt tbl t (mkRP r fn fd) x ≤ ((Dn : ℝ) / Dd) * x.size ∨
    ∃ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
      wt tbl t (mkRP r fn fd) x - ((Dn : ℝ) / Dd) * x.size ≤ (e.2.2.1 : ℝ) / e.2.2.2

def GapClassCoveredEx (r : DualRow) (t : ℝ) (fn fd Dn Dd : Nat)
    (ents : List (Nat × Nat × Nat × Nat)) (j : Nat) : Prop :=
  ∀ x : Item, x.size ≤ t → tbl.b tbl.M < x.size → x.size ≤ 1 / 2 → tbl.cls x.size = j →
    wt tbl t (mkRP r fn fd) x ≤ ((Dn : ℝ) / Dd) * x.size ∨
    ∃ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
      wt tbl t (mkRP r fn fd) x - ((Dn : ℝ) / Dd) * x.size ≤ (e.2.2.1 : ℝ) / e.2.2.2

lemma scanUnitExCls_sound (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd : Nat} (Dn Dd wLo wHi swLo swHi Dlo : Nat) (hDd : 0 < Dd)
    (hwLo : wLo = (SV * r.wn) / r.wd) (hwHi : wHi = (SV * r.wn + r.wd - 1) / r.wd)
    (hswLo : swLo = SV - wLo) (hswHi : swHi = SV - wHi) (hDlo : Dlo = (SV * Dn) / Dd)
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (hk_ex : r.k ≤ 903 → ∃ c ∈ flatCls st.blocks, c.j = r.k ∧ checkThrClass r c = true)
    (hk904 : r.k = 904 → ∃ c0 ∈ flatCls st.blocks, c0.j = 903 ∧ r.yn * c0.bjd ≤ c0.bjn * r.yd)
    (hcv_blk : ∀ c ∈ flatCls st.blocks, initClassValid c) :
    ∀ (cs tailCls : List ClassSt) (accSt : Nat × Nat × List (Nat × Nat × Nat × Nat)) (lastS : ℝ),
    (∀ c ∈ cs, c ∈ flatCls st.blocks) →
    (∀ c ∈ tailCls, c ∈ flatCls st.blocks) →
    ((cs.map (·.j) ++ tailCls.map (·.j)).Pairwise (· > ·)) →
    (∀ c ∈ cs,
      (c.j = r.k → checkThrClass r c = true) ∧
      (0 < r.anc ∧ c.j = r.anc → checkAncClass r c = true)) →
    AfterLastS lastS (cs ++ tailCls) →
    DomEx lastS accSt.1 accSt.2.1 accSt.2.2 →
    let res := scanUnitExCls r Dn Dd wLo wHi swLo swHi Dlo cs accSt
    (∀ e ∈ accSt.2.2, e ∈ res.2.2) ∧
    (∃ lastS', AfterLastS lastS' tailCls ∧ DomEx lastS' res.1 res.2.1 res.2.2) ∧
    (∀ c ∈ cs, ClassCoveredEx r t fn fd Dn Dd res.2.2 c.j)
  | [], tailCls, ⟨bN, bD, acc⟩, lastS, _, _, _, _, hlast, hdom => by
    exact ⟨fun _ h => h, ⟨lastS, hlast, hdom⟩, fun _ hc => by cases hc⟩
  | c :: cs, tailCls, ⟨bN, bD, acc⟩, lastS, hmem_cs, hmem_tail, hpw, hprops, hlast, hdom => by
    have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo hbasic
    rcases hbf with ⟨hxpos, hypos, hud_pos, hvd_pos, hwd_pos, _, _, _, _, huv_nat, _, hw_le, _, _, hrk_range, hanc_facts⟩
    have hc_mem : c ∈ flatCls st.blocks := hmem_cs c (by simp)
    have hcv := hcv_blk c hc_mem
    have hcp := initClassValid_pos hrows hcv
    have hprops_c := hprops c (by simp)
    have hpw_cons : ∀ c' ∈ cs ++ tailCls, c'.j < c.j := by
      have hp1 := hpw
      simp only [List.cons_append, List.map_cons, List.pairwise_cons] at hp1
      intro c' hc'
      rcases List.mem_append.1 hc' with hm | hm
      · exact hp1.1 c'.j (List.mem_append_left _ (List.mem_map_of_mem hm))
      · exact hp1.1 c'.j (List.mem_append_right _ (List.mem_map_of_mem hm))
    have hpw_tail : (cs.map (·.j) ++ tailCls.map (·.j)).Pairwise (· > ·) := by
      have hp1 := hpw; simp only [List.cons_append, List.map_cons, List.pairwise_cons] at hp1; exact hp1.2
    have hlast_c : lastS ≤ (c.bjn : ℝ) / c.bjd := hlast.2 c (by simp)
    have hb_le_ub : (c.bjn : ℝ) / c.bjd ≤ tbl.ub c.j := by
      rw [hcp.2.2.2.2.1]; exact le_of_lt (tbl_WF.ub_gt_b (by have := hcv.1; omega) hcv.2.1)
    have hc_other_ex : ∀ (x : Item), ¬ tbl.IsThr t c.j → (mkRP r fn fd).anc ≠ some c.j →
        tbl.b c.j < x.size → x.size ≤ tbl.ub c.j →
        wt tbl t (mkRP r fn fd) x =
          ((c.P * (r.wd - r.wn) + c.Q * r.wn : Nat) : ℝ) / (c.M * r.wd) := by
      intro x hnt hna hbx hxub
      rw [class_wt_other hrows hinv hd_lt ht_lt r fn fd hwd_pos hw_le hc_mem hnt hna hbx hxub]
      push_cast [Nat.cast_sub hw_le]
      have : (r.wd : ℝ) ≠ 0 := by exact_mod_cast hwd_pos.ne'
      have : (c.M : ℝ) ≠ 0 := by exact_mod_cast hcv.2.2.2.2.2.1.ne'
      field_simp
    have hMwd_pos : 0 < c.M * r.wd := Nat.mul_pos hcv.2.2.2.2.2.1 hwd_pos
    dsimp only [scanUnitExCls]
    by_cases hthr_match : c.j = r.k ∧ r.k ≤ 342
    · have hbl : (Nat.beq c.j r.k && Nat.ble r.k 342) = true := by
        simp [nat_beq_true hthr_match.1, Nat.ble_eq.mpr hthr_match.2]
      rw [hbl]; dsimp only
      have hct := hprops_c.1 hthr_match.1
      have htc := chkThrClass_facts hrows r hcv hct ht_lo ht_hi hxpos hypos hud_pos hvd_pos hwd_pos hw_le
      have hK_thr : tbl.IsThr t c.j := ⟨hcv.1, by change c.j ≤ 342; omega, htc.1, htc.2.1⟩
      have huniv : ∀ (x : Item), tbl.b tbl.M < x.size → x.size ≤ 1 / 2 → tbl.cls x.size = c.j →
          wt tbl t (mkRP r fn fd) x = if x.size ≤ t then (r.un : ℝ) / r.ud else (r.vn : ℝ) / r.vd := by
        intro x hbx hx_half hcls
        have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
        have hwl := tbl_WF.wt_large t (mkRP r fn fd) hcv.1 (by change c.j ≤ 342; omega) hcs.2.2.1 hcs.2.2.2
        rw [ite_eq_left hK_thr] at hwl; exact hwl
      by_cases hbx_eq : c.bjn * r.xd = r.xn * c.bjd
      · have hbeq : Nat.beq (c.bjn * r.xd) (r.xn * c.bjd) = true := nat_beq_true hbx_eq
        rw [hbeq]; dsimp only
        obtain ⟨hdom1, hcov1⟩ := pushSurpEx_spec 1 1 Dn Dd c.bjn c.bjd r.vn r.vd bN bD acc
          (by omega) hDd hcp.1 hcp.2.1 hvd_pos hlast_c hdom
        set p1 := pushSurpEx 1 1 Dn Dd c.bjn c.bjd r.vn r.vd (bN, bD, acc)
        have hlast1 := afterLastS_of_le_ub hrows hcv hb_le_ub (cs ++ tailCls)
          (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
          hpw_cons
        have ih := scanUnitExCls_sound hrows hinv r Dn Dd wLo wHi swLo swHi Dlo hDd hwLo hwHi hswLo hswHi hDlo
          hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
          cs tailCls p1 ((c.bjn : ℝ) / c.bjd)
          (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
          (fun c' hc' => hprops c' (by simp [hc'])) hlast1 hdom1
        refine ⟨fun e he => ih.1 e (pushSurpEx_sub _ _ _ _ _ _ _ _ _ e he), ih.2.1, fun c' hc' => ?_⟩
        rcases List.mem_cons.1 hc' with hc_eq | hc''
        · rw [hc_eq]
          intro x hx1t hbx hx_half hcls
          have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
          have hwt := huniv x hbx hx_half hcls
          have huvR : (r.un : ℝ) / r.ud ≤ (r.vn : ℝ) / r.vd := by
            rw [div_le_div_iff₀ (by exact_mod_cast hud_pos) (by exact_mod_cast hvd_pos)]
            exact_mod_cast huv_nat
          have hwx : wt tbl t (mkRP r fn fd) x ≤ (r.vn : ℝ) / r.vd := by
            rw [hwt]; split_ifs <;> [exact huvR; exact le_rfl]
          have hxgt : (c.bjn : ℝ) / c.bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
          have hx_cap : x.size ≤ ((1 : Nat) : ℝ) / (1 : Nat) := by
            simp only [Nat.cast_one, div_one]; exact x.le_one
          rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap hwx with h1 | ⟨e, he, a, b, c1, d1, d2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨e, ih.1 e he, a, b, c1, d1, d2⟩
        · exact ih.2.2 c' hc''
      · have hbeq : Nat.beq (c.bjn * r.xd) (r.xn * c.bjd) = false := nat_beq_false hbx_eq
        rw [hbeq]; dsimp only
        have hbx_lt_R : (c.bjn : ℝ) / c.bjd < (r.xn : ℝ) / r.xd :=
          lt_of_le_of_ne htc.2.2.1 (fun heq => hbx_eq (by
            have := (div_eq_div_iff (by exact_mod_cast hcp.2.1.ne') (by exact_mod_cast hxpos.ne')).1 heq
            exact_mod_cast this))
        have hxn_pos : 0 < r.xn := by
          by_contra hxn0
          have hxnz : r.xn = 0 := by omega
          have : (0 : ℝ) < (c.bjn : ℝ) / c.bjd := div_pos (by exact_mod_cast hcp.1) (by exact_mod_cast hcp.2.1)
          have : (r.xn : ℝ) / r.xd = 0 := by simp [hxnz]
          linarith
        obtain ⟨hdom1, hcov1⟩ := pushSurpEx_spec 1 1 Dn Dd c.bjn c.bjd r.un r.ud bN bD acc
          (by omega) hDd hcp.1 hcp.2.1 hud_pos hlast_c hdom
        set p1 := pushSurpEx 1 1 Dn Dd c.bjn c.bjd r.un r.ud (bN, bD, acc)
        obtain ⟨hdom2, hcov2⟩ := pushSurpEx_spec 1 1 Dn Dd r.xn r.xd r.vn r.vd p1.1 p1.2.1 p1.2.2
          (by omega) hDd hxn_pos hxpos hvd_pos hbx_lt_R.le hdom1
        set p2 := pushSurpEx 1 1 Dn Dd r.xn r.xd r.vn r.vd p1
        have hlast2 := afterLastS_of_le_ub hrows hcv (le_trans ht_lo.le htc.2.1) (cs ++ tailCls)
          (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
          hpw_cons
        have ih := scanUnitExCls_sound hrows hinv r Dn Dd wLo wHi swLo swHi Dlo hDd hwLo hwHi hswLo hswHi hDlo
          hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
          cs tailCls p2 ((r.xn : ℝ) / r.xd)
          (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
          (fun c' hc' => hprops c' (by simp [hc'])) hlast2 hdom2
        refine ⟨fun e he => ih.1 e (pushSurpEx_sub _ _ _ _ _ _ _ _ _ e (pushSurpEx_sub _ _ _ _ _ _ _ _ _ e he)),
                ih.2.1, fun c' hc' => ?_⟩
        rcases List.mem_cons.1 hc' with hc_eq | hc''
        · rw [hc_eq]
          intro x hx1t hbx hx_half hcls
          have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
          have hwt := huniv x hbx hx_half hcls
          have hx_cap : x.size ≤ ((1 : Nat) : ℝ) / (1 : Nat) := by
            simp only [Nat.cast_one, div_one]; exact x.le_one
          by_cases hxt : x.size ≤ t
          · rw [ite_eq_left hxt] at hwt
            have hxgt : (c.bjn : ℝ) / c.bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
            rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap (by rw [hwt]) with h1 | ⟨e, he, a, b, c1, d1, d2⟩
            · exact Or.inl h1
            · exact Or.inr ⟨e, ih.1 e (pushSurpEx_sub _ _ _ _ _ _ _ _ _ e he), a, b, c1, d1, d2⟩
          · rw [ite_eq_right hxt] at hwt
            have hxgt : (r.xn : ℝ) / r.xd < x.size := lt_trans ht_lo (not_le.1 hxt)
            rcases hcov2 x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap (by rw [hwt]) with h1 | ⟨e, he, a, b, c1, d1, d2⟩
            · exact Or.inl h1
            · exact Or.inr ⟨e, ih.1 e he, a, b, c1, d1, d2⟩
        · exact ih.2.2 c' hc''
    · have hbl : (Nat.beq c.j r.k && Nat.ble r.k 342) = false := by
        cases h1 : Nat.beq c.j r.k <;> cases h2 : Nat.ble r.k 342
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨Nat.eq_of_beq_eq_true h1, Nat.ble_eq.mp h2⟩ hthr_match
      rw [hbl]; dsimp only
      have hnot_thr : ¬ tbl.IsThr t c.j := by
        by_cases hjk : c.j = r.k
        · intro ht'; have : c.j ≤ 342 := ht'.2.1; exact absurd (by omega : r.k ≤ 342) (fun h => hthr_match ⟨hjk, h⟩)
        · exact not_isThr_of_ne_k hrows hcv_blk hk_ex hk904 (by rcases hrk_range with h904 | ⟨_, hle⟩ <;> omega) hxpos hypos ht_lo ht_hi hjk
      by_cases hanc_match : 0 < r.anc ∧ c.j = r.anc
      · have hanc_b : (Nat.blt 0 r.anc && Nat.beq c.j r.anc) = true := by
          simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
          exact hanc_match
        rw [hanc_b]; dsimp only
        have hca := hprops_c.2 hanc_match
        have hj342 : c.j ≤ 342 := by have := (hanc_facts hanc_match.1).2.1; omega
        have haf := chkAncClass_facts hrows r hcv hca hj342 hxpos hypos hwd_pos hw_le
        dsimp only at haf
        set gn := r.yd * c.ubd - r.yn * c.ubd - c.ubn * r.yd
        set gd := r.yd * c.ubd
        set bnNum := (r.wd - r.wn) * (gn * c.bjd - c.bjn * gd)
        set bnDen := r.wd * gd * c.bjd
        set ancD := (c.dd + c.dn) * bnDen
        set lowN := c.dd * bnDen - c.dn * bnNum
        set hiN := c.dd * bnDen + c.dd * bnNum
        obtain ⟨hdom1, hcov1⟩ := pushSurpEx_spec 1 1 Dn Dd c.bjn c.bjd lowN ancD bN bD acc
          (by omega) hDd hcp.1 hcp.2.1 haf.2.2.1 hlast_c hdom
        set p1 := pushSurpEx 1 1 Dn Dd c.bjn c.bjd lowN ancD (bN, bD, acc)
        have hb_lt_g : (c.bjn : ℝ) / c.bjd < (gn : ℝ) / gd := by
          rw [hcp.2.2.2.2.1, ← haf.2.2.2.2.2.1]; exact haf.2.2.2.2.1
        obtain ⟨hdom2, hcov2⟩ := pushSurpEx_spec 1 1 Dn Dd gn gd hiN ancD p1.1 p1.2.1 p1.2.2
          (by omega) hDd haf.1 haf.2.1 haf.2.2.1 hb_lt_g.le hdom1
        set p2 := pushSurpEx 1 1 Dn Dd gn gd hiN ancD p1
        have hlast2 := afterLastS_of_le_ub hrows hcv haf.2.2.2.2.2.2.1.le (cs ++ tailCls)
          (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
          hpw_cons
        have ih := scanUnitExCls_sound hrows hinv r Dn Dd wLo wHi swLo swHi Dlo hDd hwLo hwHi hswLo hswHi hDlo
          hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
          cs tailCls p2 ((gn : ℝ) / gd)
          (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
          (fun c' hc' => hprops c' (by simp [hc'])) hlast2 hdom2
        refine ⟨fun e he => ih.1 e (pushSurpEx_sub _ _ _ _ _ _ _ _ _ e (pushSurpEx_sub _ _ _ _ _ _ _ _ _ e he)),
                ih.2.1, fun c' hc' => ?_⟩
        rcases List.mem_cons.1 hc' with hc_eq | hc''
        · rw [hc_eq]
          intro x hx1t hbx hx_half hcls
          have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
          have hwl := tbl_WF.wt_large t (mkRP r fn fd) hcv.1 hj342 hcs.2.2.1 hcs.2.2.2
          have hanc_eq : (mkRP r fn fd).anc = some c.j := by
            unfold mkRP; simp [hanc_match.1, hanc_match.2]
          rw [ite_eq_right hnot_thr, ite_eq_left hanc_eq] at hwl
          have hx_cap : x.size ≤ ((1 : Nat) : ℝ) / (1 : Nat) := by
            simp only [Nat.cast_one, div_one]; exact x.le_one
          have hancG_eq : tbl.ancG (mkRP r fn fd).y c.j = (gn : ℝ) / gd := haf.2.2.2.2.2.1
          have hzA_eq : tbl.zA (mkRP r fn fd).y (mkRP r fn fd).w c.j = (lowN : ℝ) / ancD := haf.2.2.2.2.2.2.2.1
          have hzAB_eq : tbl.zA (mkRP r fn fd).y (mkRP r fn fd).w c.j +
              tbl.ancB (mkRP r fn fd).y (mkRP r fn fd).w c.j = (hiN : ℝ) / ancD := haf.2.2.2.2.2.2.2.2
          rw [hancG_eq, hzA_eq] at hwl
          by_cases hxg : (gn : ℝ) / gd < x.size
          · rw [ite_eq_left hxg, show (lowN : ℝ) / ancD + tbl.ancB (mkRP r fn fd).y (mkRP r fn fd).w c.j =
                tbl.zA (mkRP r fn fd).y (mkRP r fn fd).w c.j + tbl.ancB (mkRP r fn fd).y (mkRP r fn fd).w c.j by
                rw [hzA_eq], hzAB_eq] at hwl
            rcases hcov2 x.size (wt tbl t (mkRP r fn fd) x) hxg hx_cap (by rw [hwl]) with h1 | ⟨e, he, a, b, c1, d1, d2⟩
            · exact Or.inl h1
            · exact Or.inr ⟨e, ih.1 e he, a, b, c1, d1, d2⟩
          · rw [ite_eq_right hxg, add_zero] at hwl
            have hxgt : (c.bjn : ℝ) / c.bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
            rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap (by rw [hwl]) with h1 | ⟨e, he, a, b, c1, d1, d2⟩
            · exact Or.inl h1
            · exact Or.inr ⟨e, ih.1 e (pushSurpEx_sub _ _ _ _ _ _ _ _ _ e he), a, b, c1, d1, d2⟩
        · exact ih.2.2 c' hc''
      · have hanc_b : (Nat.blt 0 r.anc && Nat.beq c.j r.anc) = false := by
          cases h1 : Nat.blt 0 r.anc <;> cases h2 : Nat.beq c.j r.anc
          · rfl
          · rfl
          · rfl
          · exact absurd ⟨Nat.ble_eq.mp h1, Nat.eq_of_beq_eq_true h2⟩ hanc_match
        rw [hanc_b]; dsimp only
        set num := match Nat.beq c.P c.Q with
          | true => c.P * SV
          | false => match Nat.ble c.P c.Q with
            | true => c.P * swHi + c.Q * wHi
            | false => c.P * swLo + c.Q * wLo
        by_cases hskip : num * c.bjd ≤ c.M * Dlo * c.bjn
        · have hbl_skip : Nat.ble (num * c.bjd) (c.M * Dlo * c.bjn) = true := Nat.ble_eq.mpr hskip
          rw [hbl_skip]; dsimp only
          have hlast1 := afterLastS_of_le_ub hrows hcv hb_le_ub (cs ++ tailCls)
            (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
            hpw_cons
          have ih := scanUnitExCls_sound hrows hinv r Dn Dd wLo wHi swLo swHi Dlo hDd hwLo hwHi hswLo hswHi hDlo
            hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
            cs tailCls (bN, bD, acc) ((c.bjn : ℝ) / c.bjd)
            (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
            (fun c' hc' => hprops c' (by simp [hc'])) hlast1 (domEx_mono hdom hlast_c)
          refine ⟨ih.1, ih.2.1, fun c' hc' => ?_⟩
          rcases List.mem_cons.1 hc' with hc_eq | hc''
          · rw [hc_eq]
            intro x _ hbx hx_half hcls
            have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
            have hnot_anc : (mkRP r fn fd).anc ≠ some c.j := by
              intro ha; unfold mkRP at ha
              split_ifs at ha with hanc0
              simp only [Option.some.injEq] at ha; exact hanc_match ⟨hanc0, ha.symm⟩
            have hwt := class_wt_other hrows hinv hd_lt ht_lt r fn fd hwd_pos hw_le hc_mem hnot_thr hnot_anc hcs.2.2.1 hcs.2.2.2
            have hwu_le := (wLo_wHi_le_SV r.wn r.wd hwd_pos hw_le).2
            have hnum_eq : num =
                c.P * (SV - match Nat.ble c.P c.Q with | true => wHi | false => wLo) +
                c.Q * (match Nat.ble c.P c.Q with | true => wHi | false => wLo) :=
              num_eq_pq wLo wHi swLo swHi c.P c.Q (hwHi ▸ hwu_le) hswLo hswHi
            have hwu := w_int_upper_sound c.P c.Q r.wn r.wd hwd_pos hw_le
            dsimp only at hwu
            have hM_pos : 0 < c.M := hcv.2.2.2.2.2.1
            have hMR : (0 : ℝ) < c.M := by exact_mod_cast hM_pos
            have hSVR : (0 : ℝ) < SV := by exact_mod_cast SV_pos
            have hbjdR : (0 : ℝ) < c.bjd := by exact_mod_cast hcp.2.1
            have hDdR : (0 : ℝ) < Dd := by exact_mod_cast hDd
            have hwx_num : wt tbl t (mkRP r fn fd) x ≤ (num : ℝ) / ((c.M : ℝ) * SV) := by
              rw [hwt]
              have hdiv_M : ((c.P : ℝ) * (1 - (r.wn : ℝ) / r.wd) + (c.Q : ℝ) * ((r.wn : ℝ) / r.wd)) / c.M ≤
                  (num : ℝ) / ((c.M : ℝ) * SV) := by
                rw [hnum_eq, hwLo, hwHi, mul_comm (c.M : ℝ) SV, ← div_div]
                have h2 := hwu.2.2
                cases hb_pq : Nat.ble c.P c.Q <;> simp only [hb_pq, ↓reduceIte] at h2 ⊢ <;>
                  exact div_le_div_of_nonneg_right h2 hMR.le
              exact hdiv_M
            have hskipR : (num : ℝ) / ((c.M : ℝ) * SV) ≤ ((Dlo : ℝ) / SV) * ((c.bjn : ℝ) / c.bjd) := by
              have hcast : ((num * c.bjd : Nat) : ℝ) ≤ (c.M * Dlo * c.bjn : Nat) := by exact_mod_cast hskip
              push_cast at hcast
              rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hMR hSVR) (mul_pos hSVR hbjdR)]
              have hcast' : (num : ℝ) * (SV * c.bjd) = (num * c.bjd) * SV := by ring
              have hcast'' : (Dlo : ℝ) * c.bjn * (c.M * SV) = (c.M * Dlo * c.bjn) * SV := by ring
              rw [hcast', hcast'']
              exact mul_le_mul_of_nonneg_right hcast hSVR.le
            have hDlo_le : (Dlo : ℝ) / SV ≤ (Dn : ℝ) / Dd := by
              have hdiv : Dlo * Dd ≤ SV * Dn := by rw [hDlo]; exact Nat.div_mul_le_self _ _
              have hcast : ((Dlo * Dd : Nat) : ℝ) ≤ (SV * Dn : Nat) := by exact_mod_cast hdiv
              push_cast at hcast
              rw [div_le_div_iff₀ hSVR hDdR]; linarith
            have hxgt : (c.bjn : ℝ) / c.bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
            have hb_nn : 0 ≤ (c.bjn : ℝ) / c.bjd := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            have hDn_nn : 0 ≤ (Dn : ℝ) / Dd := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            left
            calc wt tbl t (mkRP r fn fd) x
                ≤ (num : ℝ) / ((c.M : ℝ) * SV) := hwx_num
              _ ≤ ((Dlo : ℝ) / SV) * ((c.bjn : ℝ) / c.bjd) := hskipR
              _ ≤ ((Dn : ℝ) / Dd) * ((c.bjn : ℝ) / c.bjd) := mul_le_mul_of_nonneg_right hDlo_le hb_nn
              _ ≤ ((Dn : ℝ) / Dd) * x.size := mul_le_mul_of_nonneg_left hxgt.le hDn_nn
          · exact ih.2.2 c' hc''
        · have hbl_skip : Nat.ble (num * c.bjd) (c.M * Dlo * c.bjn) = false := by
            cases hb : Nat.ble (num * c.bjd) (c.M * Dlo * c.bjn)
            · rfl
            · exact absurd (Nat.ble_eq.mp hb) hskip
          rw [hbl_skip]; dsimp only
          obtain ⟨hdom1, hcov1⟩ := pushSurpEx_spec 1 1 Dn Dd c.bjn c.bjd (c.P * (r.wd - r.wn) + c.Q * r.wn)
            (c.M * r.wd) bN bD acc (by omega) hDd hcp.1 hcp.2.1 hMwd_pos hlast_c hdom
          set p1 := pushSurpEx 1 1 Dn Dd c.bjn c.bjd (c.P * (r.wd - r.wn) + c.Q * r.wn) (c.M * r.wd) (bN, bD, acc)
          have hlast1 := afterLastS_of_le_ub hrows hcv hb_le_ub (cs ++ tailCls)
            (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
            hpw_cons
          have ih := scanUnitExCls_sound hrows hinv r Dn Dd wLo wHi swLo swHi Dlo hDd hwLo hwHi hswLo hswHi hDlo
            hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
            cs tailCls p1 ((c.bjn : ℝ) / c.bjd)
            (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
            (fun c' hc' => hprops c' (by simp [hc'])) hlast1 hdom1
          refine ⟨fun e he => ih.1 e (pushSurpEx_sub _ _ _ _ _ _ _ _ _ e he), ih.2.1, fun c' hc' => ?_⟩
          rcases List.mem_cons.1 hc' with hc_eq | hc''
          · rw [hc_eq]
            intro x hx1t hbx hx_half hcls
            have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
            have hnot_anc : (mkRP r fn fd).anc ≠ some c.j := by
              intro ha; unfold mkRP at ha
              split_ifs at ha with hanc0
              simp only [Option.some.injEq] at ha; exact hanc_match ⟨hanc0, ha.symm⟩
            have hwt := hc_other_ex x hnot_thr hnot_anc hcs.2.2.1 hcs.2.2.2
            have hxgt : (c.bjn : ℝ) / c.bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
            have hx_cap : x.size ≤ ((1 : Nat) : ℝ) / (1 : Nat) := by
              simp only [Nat.cast_one, div_one]; exact x.le_one
            rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap (by rw [hwt, Nat.cast_mul]) with h1 | ⟨e, he, a, b, c1, d1, d2⟩
            · exact Or.inl h1
            · exact Or.inr ⟨e, ih.1 e he, a, b, c1, d1, d2⟩
          · exact ih.2.2 c' hc''

lemma scanUnitExBlocks_sound_aux (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd : Nat} (Dn Dd wLo wHi swLo swHi Dlo : Nat) (hDd : 0 < Dd)
    (hwLo : wLo = (SV * r.wn) / r.wd) (hwHi : wHi = (SV * r.wn + r.wd - 1) / r.wd)
    (hswLo : swLo = SV - wLo) (hswHi : swHi = SV - wHi) (hDlo : Dlo = (SV * Dn) / Dd)
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (hk_ex : r.k ≤ 903 → ∃ c ∈ flatCls st.blocks, c.j = r.k ∧ checkThrClass r c = true)
    (hk904 : r.k = 904 → ∃ c0 ∈ flatCls st.blocks, c0.j = 903 ∧ r.yn * c0.bjd ≤ c0.bjn * r.yd)
    (hcv_blk : ∀ c ∈ flatCls st.blocks, initClassValid c)
    (hprops_blk : ∀ c ∈ flatCls st.blocks,
      (c.j = r.k → checkThrClass r c = true) ∧
      (0 < r.anc ∧ c.j = r.anc → checkAncClass r c = true)) :
    ∀ (blocks : List (Nat × List ClassSt)) (accSt : Nat × Nat × List (Nat × Nat × Nat × Nat)) (lastS : ℝ),
    (∀ c ∈ flatCls blocks, c ∈ flatCls st.blocks) →
    ((flatCls blocks).map (·.j)).Pairwise (· > ·) →
    AfterLastS lastS (flatCls blocks) →
    DomEx lastS accSt.1 accSt.2.1 accSt.2.2 →
    let res := scanUnitExBlocks r Dn Dd wLo wHi swLo swHi Dlo blocks accSt
    (∀ e ∈ accSt.2.2, e ∈ res) ∧
    (∀ e ∈ res, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2) ∧
    (∀ c ∈ flatCls blocks, ClassCoveredEx r t fn fd Dn Dd res c.j) ∧
    (∀ x : Item, x.size < 1 - t → 1 / 2 < x.size →
      wt tbl t (mkRP r fn fd) x ≤ ((Dn : ℝ) / Dd) * x.size ∨
      ∃ e ∈ res, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
        wt tbl t (mkRP r fn fd) x - ((Dn : ℝ) / Dd) * x.size ≤ (e.2.2.1 : ℝ) / e.2.2.2)
  | [], ⟨bN, bD, acc⟩, lastS, _, _, hlast, hdom => by
    have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo hbasic
    rcases hbf with ⟨_, _, _, _, hwd_pos, _, _, _, _, _, _, hw_le, _, _, _, _⟩
    dsimp only [scanUnitExBlocks, flatCls]
    have hp1 := pushSurpEx_spec 1 1 Dn Dd 1 2 r.wn r.wd bN bD acc (by omega) hDd (by omega) (by omega) hwd_pos (by simpa using hlast.1) hdom
    set resSt := pushSurpEx 1 1 Dn Dd 1 2 r.wn r.wd (bN, bD, acc)
    refine ⟨?_, ?_, fun _ hc => by simp at hc, ?_⟩
    · intro e he; rw [List.mem_reverse]; exact pushSurpEx_sub _ _ _ _ _ _ _ _ _ e he
    · intro e he; rw [List.mem_reverse] at he; have h := hp1.1.2.1 e he; exact ⟨h.1, h.2.1, h.2.2.1⟩
    · intro x hx1t hhalf
      have hwt := Table.WF.wt_huge (τ := tbl) t (mkRP r fn fd) hhalf
      have hcw : chargeOf t ((r.wn : ℝ) / r.wd) x.size = (r.wn : ℝ) / r.wd := by
        unfold chargeOf; rw [ite_eq_left hhalf, ite_eq_right (not_le.2 hx1t)]
      have hwx : wt tbl t (mkRP r fn fd) x = (r.wn : ℝ) / r.wd := by
        rw [hwt]; exact hcw
      have hx_cap : x.size ≤ ((1 : Nat) : ℝ) / (1 : Nat) := by
        simp only [Nat.cast_one, div_one]; exact x.le_one
      have hxgt : ((1 : Nat) : ℝ) / (2 : Nat) < x.size := by simpa using hhalf
      rcases hp1.2 x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap (by rw [hwx]) with h1 | ⟨e, he, a, b, c1, d1, d2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨e, List.mem_reverse.2 he, a, b, c1, d1, d2⟩
  | (minJ, cs) :: rest, accSt, lastS, hmem, hpw, hlast, hdom => by
    dsimp only [scanUnitExBlocks]
    rw [flatCls, List.flatMap_cons] at hmem hpw hlast ⊢
    dsimp only at hmem hpw hlast ⊢
    rw [List.map_append] at hpw
    have hb := scanUnitExCls_sound hrows hinv r Dn Dd wLo wHi swLo swHi Dlo hDd hwLo hwHi hswLo hswHi hDlo
      hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
      cs (flatCls rest) accSt lastS (fun c hc => hmem c (List.mem_append_left _ hc)) (fun c hc => hmem c (List.mem_append_right _ hc))
      hpw (fun c hc => hprops_blk c (hmem c (List.mem_append_left _ hc))) hlast hdom
    set accSt' := scanUnitExCls r Dn Dd wLo wHi swLo swHi Dlo cs accSt
    obtain ⟨lastS', hlast', hdom'⟩ := hb.2.1
    have ih := scanUnitExBlocks_sound_aux hrows hinv r Dn Dd wLo wHi swLo swHi Dlo hDd hwLo hwHi hswLo hswHi hDlo
      hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk hprops_blk
      rest accSt' lastS' (fun c hc => hmem c (List.mem_append_right _ hc)) (List.pairwise_append.1 hpw).2.1 hlast' hdom'
    refine ⟨fun e he => ih.1 e (hb.1 e he), ih.2.1, fun c hc => ?_, ih.2.2.2⟩
    rw [List.mem_append] at hc
    rcases hc with hcs | hrest
    · intro x hxt hbx hx_half hcls
      rcases hb.2.2 c hcs x hxt hbx hx_half hcls with h1 | ⟨e, he, a, b, c1, d1, d2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨e, ih.1 e he, a, b, c1, d1, d2⟩
    · exact ih.2.2.1 c hrest

theorem scanUnitExBlocks_sound (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd Dn Dd wLo wHi swLo swHi Dlo : Nat} (hDd : 0 < Dd)
    (hwLo : wLo = (SV * r.wn) / r.wd) (hwHi : wHi = (SV * r.wn + r.wd - 1) / r.wd)
    (hswLo : swLo = SV - wLo) (hswHi : swHi = SV - wHi) (hDlo : Dlo = (SV * Dn) / Dd)
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (hD_tiny : (fn : ℝ) / fd * tbl.tinyD t ((r.wn : ℝ) / r.wd) ≤ (Dn : ℝ) / Dd)
    (hk904 : r.k = 904 → ∃ c0 ∈ flatCls st.blocks, c0.j = 903 ∧ r.yn * c0.bjd ≤ c0.bjn * r.yd)
    {Dint : Nat} {uEnts gEnts : List (Nat × Nat × Nat)}
    (hscan : scanBlocksInt r wLo wHi Dint st.blocks 0 [] 0 [] (Nat.beq r.k 904) (Nat.beq r.anc 0) =
      (true, true, uEnts, gEnts)) :
    let uEx := scanUnitExBlocks r Dn Dd wLo wHi swLo swHi Dlo st.blocks (0, 1, [])
    (∀ e ∈ uEx, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2) ∧
    (∀ x : Item, x.size < 1 - t →
      wt tbl t (mkRP r fn fd) x ≤ ((Dn : ℝ) / Dd) * x.size ∨
      ∃ e ∈ uEx, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
        wt tbl t (mkRP r fn fd) x - ((Dn : ℝ) / Dd) * x.size ≤ (e.2.2.1 : ℝ) / e.2.2.2) := by
  have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo hbasic
  rcases hbf with ⟨hxpos, hypos, _, _, _, _, hxy_nat, _, _, _, _, _, _, _, hrk_range, _⟩
  rw [hwLo, hwHi] at hscan
  obtain ⟨hcv_all, hpw, _, hk_ex, _, hprops⟩ :=
    scan_classes_all_props hrows hinv.1 hxpos hypos hxy_nat hrk_range hscan
  have hlast0 : AfterLastS 0 (flatCls st.blocks) :=
    ⟨by norm_num, fun c _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  have haux := scanUnitExBlocks_sound_aux hrows hinv r Dn Dd wLo wHi swLo swHi Dlo hDd hwLo hwHi hswLo hswHi hDlo
    hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_all
    (fun c hc => ⟨(hprops c hc).2.1, (hprops c hc).2.2⟩) st.blocks (0, 1, []) 0
    (fun _ h => h) hpw hlast0 domEx_init
  have hspec := initSweepState_spec hrows
  have hmapj : (flatCls st.blocks).map (·.j) = (List.range' 2 902).reverse := by
    rw [← flatCls_j_map_eq hinv.1, hspec.1]
  refine ⟨haux.2.1, fun x hx1t => ?_⟩
  by_cases hxM : tbl.b tbl.M < x.size
  · by_cases hxhalf : 1 / 2 < x.size
    · exact haux.2.2.2 x hx1t hxhalf
    · have hcs := tbl_WF.cls_spec hxM (not_lt.1 hxhalf)
      have hjmem : tbl.cls x.size ∈ (flatCls st.blocks).map (·.j) := by
        rw [hmapj, List.mem_reverse, List.mem_range'_1]
        have hcM : tbl.cls x.size ≤ 903 := hcs.2.1
        exact ⟨hcs.1, by omega⟩
      obtain ⟨c, hc, hcj⟩ := List.mem_map.1 hjmem
      exact haux.2.2.1 c hc x hx1t hxM (not_lt.1 hxhalf) hcj.symm
  · have hnot_half : ¬ 1 / 2 < x.size := by
      have := tbl_WF.b_le_half tbl_WF.M_ge le_rfl; linarith
    unfold wt; rw [ite_eq_right hnot_half, ite_eq_right hxM]
    exact Or.inl (mul_le_mul_of_nonneg_right hD_tiny x.pos.le)

lemma scanGapExCls_sound (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd : Nat} (Dn Dd : Nat) (hDd : 0 < Dd) (hrk903 : r.k ≤ 903)
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (hk_ex : ∃ c ∈ flatCls st.blocks, c.j = r.k ∧ checkThrClass r c = true)
    (hcv_blk : ∀ c ∈ flatCls st.blocks, initClassValid c) :
    ∀ (cs tailCls : List ClassSt) (accSt : Nat × Nat × List (Nat × Nat × Nat × Nat)) (lastS : ℝ),
    (∀ c ∈ cs, c ∈ flatCls st.blocks) →
    (∀ c ∈ tailCls, c ∈ flatCls st.blocks) →
    ((cs.map (·.j) ++ tailCls.map (·.j)).Pairwise (· > ·)) →
    (∀ c ∈ cs, c.j = r.k → checkThrClass r c = true) →
    AfterLastS lastS (cs ++ tailCls) →
    DomEx lastS accSt.1 accSt.2.1 accSt.2.2 →
    let res := scanGapExCls r Dn Dd cs accSt
    (∀ e ∈ accSt.2.2, e ∈ res.2.2) ∧
    (∃ lastS', AfterLastS lastS' tailCls ∧ DomEx lastS' res.1 res.2.1 res.2.2) ∧
    (∀ c ∈ cs, GapClassCoveredEx r t fn fd Dn Dd res.2.2 c.j)
  | [], tailCls, ⟨bN, bD, acc⟩, lastS, _, _, _, _, hlast, hdom => by
    exact ⟨fun _ h => h, ⟨lastS, hlast, hdom⟩, fun _ hc => by cases hc⟩
  | c :: cs, tailCls, ⟨bN, bD, acc⟩, lastS, hmem_cs, hmem_tail, hpw, hprops, hlast, hdom => by
    have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo hbasic
    rcases hbf with ⟨hxpos, hypos, hud_pos, hvd_pos, hwd_pos, _, _, _, _, _, _, hw_le, _, _, _, hanc_facts⟩
    have hc_mem : c ∈ flatCls st.blocks := hmem_cs c (by simp)
    have hcv := hcv_blk c hc_mem
    have hcp := initClassValid_pos hrows hcv
    have hpw_cons : ∀ c' ∈ cs ++ tailCls, c'.j < c.j := by
      have hp1 := hpw
      simp only [List.cons_append, List.map_cons, List.pairwise_cons] at hp1
      intro c' hc'
      rcases List.mem_append.1 hc' with hm | hm
      · exact hp1.1 c'.j (List.mem_append_left _ (List.mem_map_of_mem hm))
      · exact hp1.1 c'.j (List.mem_append_right _ (List.mem_map_of_mem hm))
    have hpw_tail : (cs.map (·.j) ++ tailCls.map (·.j)).Pairwise (· > ·) := by
      have hp1 := hpw; simp only [List.cons_append, List.map_cons, List.pairwise_cons] at hp1; exact hp1.2
    have hlast_c : lastS ≤ (c.bjn : ℝ) / c.bjd := hlast.2 c (by simp)
    have hb_le_ub : (c.bjn : ℝ) / c.bjd ≤ tbl.ub c.j := by
      rw [hcp.2.2.2.2.1]; exact le_of_lt (tbl_WF.ub_gt_b (by have := hcv.1; omega) hcv.2.1)
    have hMwd_pos : 0 < c.M * r.wd := Nat.mul_pos hcv.2.2.2.2.2.1 hwd_pos
    dsimp only [scanGapExCls]
    by_cases hlt : c.j < r.k
    · have hblt : Nat.blt c.j r.k = true := Nat.ble_eq.mpr hlt
      rw [hblt]; dsimp only
      have hlast' : AfterLastS lastS (cs ++ tailCls) :=
        ⟨hlast.1, fun c' hc' => hlast.2 c' (by simp [hc'])⟩
      have ih := scanGapExCls_sound hrows hinv r Dn Dd hDd hrk903 hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hcv_blk
        cs tailCls (bN, bD, acc) lastS (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
        (fun c' hc' => hprops c' (by simp [hc'])) hlast' hdom
      refine ⟨ih.1, ih.2.1, fun c' hc' => ?_⟩
      rcases List.mem_cons.1 hc' with hc_eq | hc''
      · rw [hc_eq]
        intro x hxt hbx hx_half hcls
        exfalso
        have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
        obtain ⟨cK, hcK, hKeq, hKthr⟩ := hk_ex
        have hKcv := hcv_blk cK hcK
        have hKp := initClassValid_pos hrows hKcv
        unfold checkThrClass at hKthr
        simp only [Bool.and_eq_true, Nat.ble_eq] at hKthr
        have hu : (r.yn : ℝ) / r.yd ≤ tbl.ub r.k := by
          rw [← hKeq, ← hKp.2.2.2.2.2, div_le_div_iff₀ (by exact_mod_cast hypos) (by exact_mod_cast hKp.2.2.2.1)]
          exact_mod_cast hKthr.1.2
        have hle_b : tbl.ub r.k ≤ tbl.b c.j := by
          unfold Table.ub; exact tbl_WF.b_anti (by omega) (by change r.k - 1 ≤ 903; omega)
        linarith [hcs.2.2.1]
      · exact ih.2.2 c' hc''
    · have hblt : Nat.blt c.j r.k = false := by
        cases hb : Nat.blt c.j r.k
        · rfl
        · exact absurd (Nat.ble_eq.mp hb) hlt
      rw [hblt]; dsimp only
      have hlast1 := afterLastS_of_le_ub hrows hcv hb_le_ub (cs ++ tailCls)
        (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
        hpw_cons
      by_cases hthr : c.j = r.k ∧ r.k ≤ 342
      · have hbl : (Nat.beq c.j r.k && Nat.ble r.k 342) = true := by
          simp [nat_beq_true hthr.1, Nat.ble_eq.mpr hthr.2]
        rw [hbl]; dsimp only
        have hct := hprops c (by simp) hthr.1
        have htc := chkThrClass_facts hrows r hcv hct ht_lo ht_hi hxpos hypos hud_pos hvd_pos hwd_pos hw_le
        have hK_thr : tbl.IsThr t c.j := ⟨hcv.1, by change c.j ≤ 342; omega, htc.1, htc.2.1⟩
        obtain ⟨hdom1, hcov1⟩ := pushSurpEx_spec r.yn r.yd Dn Dd c.bjn c.bjd r.un r.ud bN bD acc
          hypos hDd hcp.1 hcp.2.1 hud_pos hlast_c hdom
        set p1 := pushSurpEx r.yn r.yd Dn Dd c.bjn c.bjd r.un r.ud (bN, bD, acc)
        have ih := scanGapExCls_sound hrows hinv r Dn Dd hDd hrk903 hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hcv_blk
          cs tailCls p1 ((c.bjn : ℝ) / c.bjd) (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
          (fun c' hc' => hprops c' (by simp [hc'])) hlast1 hdom1
        refine ⟨fun e he => ih.1 e (pushSurpEx_sub _ _ _ _ _ _ _ _ _ e he), ih.2.1, fun c' hc' => ?_⟩
        rcases List.mem_cons.1 hc' with hc_eq | hc''
        · rw [hc_eq]
          intro x hxt hbx hx_half hcls
          have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
          have hwl := tbl_WF.wt_large t (mkRP r fn fd) hcv.1 (by change c.j ≤ 342; omega) hcs.2.2.1 hcs.2.2.2
          rw [ite_eq_left hK_thr, ite_eq_left hxt] at hwl
          have hxgt : (c.bjn : ℝ) / c.bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
          have hx_cap : x.size ≤ (r.yn : ℝ) / r.yd := le_trans hxt ht_hi.le
          rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap (by rw [hwl]; rfl) with h1 | ⟨e, he, a, b, c1, d1, d2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨e, ih.1 e he, a, b, c1, d1, d2⟩
        · exact ih.2.2 c' hc''
      · have hbl : (Nat.beq c.j r.k && Nat.ble r.k 342) = false := by
          cases h1 : Nat.beq c.j r.k <;> cases h2 : Nat.ble r.k 342
          · rfl
          · rfl
          · rfl
          · exact absurd ⟨Nat.eq_of_beq_eq_true h1, Nat.ble_eq.mp h2⟩ hthr
        rw [hbl]; dsimp only
        obtain ⟨hdom1, hcov1⟩ := pushSurpEx_spec r.yn r.yd Dn Dd c.bjn c.bjd (c.P * (r.wd - r.wn) + c.Q * r.wn)
          (c.M * r.wd) bN bD acc hypos hDd hcp.1 hcp.2.1 hMwd_pos hlast_c hdom
        set p1 := pushSurpEx r.yn r.yd Dn Dd c.bjn c.bjd (c.P * (r.wd - r.wn) + c.Q * r.wn) (c.M * r.wd) (bN, bD, acc)
        have ih := scanGapExCls_sound hrows hinv r Dn Dd hDd hrk903 hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hcv_blk
          cs tailCls p1 ((c.bjn : ℝ) / c.bjd) (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
          (fun c' hc' => hprops c' (by simp [hc'])) hlast1 hdom1
        refine ⟨fun e he => ih.1 e (pushSurpEx_sub _ _ _ _ _ _ _ _ _ e he), ih.2.1, fun c' hc' => ?_⟩
        rcases List.mem_cons.1 hc' with hc_eq | hc''
        · rw [hc_eq]
          intro x hxt hbx hx_half hcls
          have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
          have hnot_thr : ¬ tbl.IsThr t c.j := by
            by_cases hjk : c.j = r.k
            · intro ht'; have : c.j ≤ 342 := ht'.2.1; exact absurd (by omega : r.k ≤ 342) (fun h => hthr ⟨hjk, h⟩)
            · exact not_isThr_of_ne_k hrows hcv_blk (fun _ => hk_ex) (fun h => by omega) (by omega) hxpos hypos ht_lo ht_hi hjk
          have hnot_anc : (mkRP r fn fd).anc ≠ some c.j := by
            intro ha; unfold mkRP at ha
            split_ifs at ha with hanc0
            have := hanc_facts hanc0; simp only [Option.some.injEq] at ha; omega
          have hwt := class_wt_other hrows hinv hd_lt ht_lt r fn fd hwd_pos hw_le hc_mem hnot_thr hnot_anc hcs.2.2.1 hcs.2.2.2
          have hwx : wt tbl t (mkRP r fn fd) x = ((c.P * (r.wd - r.wn) + c.Q * r.wn : Nat) : ℝ) / (c.M * r.wd) := by
            rw [hwt]
            push_cast [Nat.cast_sub hw_le]
            have : (r.wd : ℝ) ≠ 0 := by exact_mod_cast hwd_pos.ne'
            have : (c.M : ℝ) ≠ 0 := by exact_mod_cast hcv.2.2.2.2.2.1.ne'
            field_simp
          have hxgt : (c.bjn : ℝ) / c.bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
          have hx_cap : x.size ≤ (r.yn : ℝ) / r.yd := le_trans hxt ht_hi.le
          rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap (by rw [hwx, Nat.cast_mul]) with h1 | ⟨e, he, a, b, c1, d1, d2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨e, ih.1 e he, a, b, c1, d1, d2⟩
        · exact ih.2.2 c' hc''

lemma scanGapExBlocks_sound_aux (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd : Nat} (Dn Dd : Nat) (hDd : 0 < Dd) (hrk903 : r.k ≤ 903)
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (hk_ex : ∃ c ∈ flatCls st.blocks, c.j = r.k ∧ checkThrClass r c = true)
    (hcv_blk : ∀ c ∈ flatCls st.blocks, initClassValid c)
    (hprops_blk : ∀ c ∈ flatCls st.blocks, c.j = r.k → checkThrClass r c = true) :
    ∀ (blocks : List (Nat × List ClassSt)) (accSt : Nat × Nat × List (Nat × Nat × Nat × Nat)) (lastS : ℝ),
    (∀ c ∈ flatCls blocks, c ∈ flatCls st.blocks) →
    ((flatCls blocks).map (·.j)).Pairwise (· > ·) →
    AfterLastS lastS (flatCls blocks) →
    DomEx lastS accSt.1 accSt.2.1 accSt.2.2 →
    let res := scanGapExBlocks r Dn Dd blocks accSt
    (∀ e ∈ accSt.2.2, e ∈ res) ∧
    (∀ e ∈ res, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2) ∧
    (∀ c ∈ flatCls blocks, GapClassCoveredEx r t fn fd Dn Dd res c.j)
  | [], ⟨bN, bD, acc⟩, _, _, _, _, hdom => by
    refine ⟨fun _ h => by simpa [scanGapExBlocks] using h,
            fun e he => by rw [scanGapExBlocks, List.mem_reverse] at he; have h := hdom.2.1 e he; exact ⟨h.1, h.2.1, h.2.2.1⟩,
            fun _ hc => by simp [flatCls] at hc⟩
  | (minJ, cs) :: rest, accSt, lastS, hmem, hpw, hlast, hdom => by
    dsimp only [scanGapExBlocks]
    rw [flatCls, List.flatMap_cons] at hmem hpw hlast ⊢
    dsimp only at hmem hpw hlast ⊢
    rw [List.map_append] at hpw
    have hb := scanGapExCls_sound hrows hinv r Dn Dd hDd hrk903 hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hcv_blk
      cs (flatCls rest) accSt lastS (fun c hc => hmem c (List.mem_append_left _ hc)) (fun c hc => hmem c (List.mem_append_right _ hc))
      hpw (fun c hc => hprops_blk c (hmem c (List.mem_append_left _ hc))) hlast hdom
    set accSt' := scanGapExCls r Dn Dd cs accSt
    obtain ⟨lastS', hlast', hdom'⟩ := hb.2.1
    have ih := scanGapExBlocks_sound_aux hrows hinv r Dn Dd hDd hrk903 hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hcv_blk hprops_blk
      rest accSt' lastS' (fun c hc => hmem c (List.mem_append_right _ hc)) (List.pairwise_append.1 hpw).2.1 hlast' hdom'
    refine ⟨fun e he => ih.1 e (hb.1 e he), ih.2.1, fun c hc => ?_⟩
    rw [List.mem_append] at hc
    rcases hc with hcs | hrest
    · intro x hxt hbx hx_half hcls
      rcases hb.2.2 c hcs x hxt hbx hx_half hcls with h1 | ⟨e, he, a, b, c1, d1, d2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨e, ih.1 e he, a, b, c1, d1, d2⟩
    · exact ih.2.2 c hrest

theorem scanGapExBlocks_sound (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd Dn Dd : Nat} (hDd : 0 < Dd) (hrk903 : r.k ≤ 903)
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (hD_tiny : (fn : ℝ) / fd * tbl.tinyD t ((r.wn : ℝ) / r.wd) ≤ (Dn : ℝ) / Dd)
    {wLo wHi Dint : Nat} {uEnts gEnts : List (Nat × Nat × Nat)}
    (hscan : scanBlocksInt r wLo wHi Dint st.blocks 0 [] 0 [] (Nat.beq r.k 904) (Nat.beq r.anc 0) =
      (true, true, uEnts, gEnts)) :
    let gEx := scanGapExBlocks r Dn Dd st.blocks (0, 1, [])
    (∀ e ∈ gEx, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2) ∧
    (∀ x : Item, x.size ≤ t →
      wt tbl t (mkRP r fn fd) x ≤ ((Dn : ℝ) / Dd) * x.size ∨
      ∃ e ∈ gEx, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
        wt tbl t (mkRP r fn fd) x - ((Dn : ℝ) / Dd) * x.size ≤ (e.2.2.1 : ℝ) / e.2.2.2) := by
  have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo hbasic
  rcases hbf with ⟨hxpos, hypos, _, _, _, _, hxy_nat, _, h2y, _, _, _, _, _, hrk_range, _⟩
  obtain ⟨hcv_all, hpw, _, hk_ex, _, hprops⟩ :=
    scan_classes_all_props hrows hinv.1 hxpos hypos hxy_nat hrk_range hscan
  have hlast0 : AfterLastS 0 (flatCls st.blocks) :=
    ⟨by norm_num, fun c _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  have haux := scanGapExBlocks_sound_aux hrows hinv r Dn Dd hDd hrk903 hbasic ht_lo ht_hi hd_lt ht_lt
    (hk_ex hrk903) hcv_all (fun c hc => (hprops c hc).2.1) st.blocks (0, 1, []) 0
    (fun _ h => h) hpw hlast0 domEx_init
  have hspec := initSweepState_spec hrows
  have hmapj : (flatCls st.blocks).map (·.j) = (List.range' 2 902).reverse := by
    rw [← flatCls_j_map_eq hinv.1, hspec.1]
  refine ⟨haux.2.1, fun x hxt => ?_⟩
  by_cases hxM : tbl.b tbl.M < x.size
  · have hhalf : x.size ≤ 1 / 2 := by
      have hy_half : (r.yn : ℝ) / r.yd ≤ 1 / 2 := by
        rw [div_le_iff₀ (by exact_mod_cast hypos)]
        have : (2 : ℝ) * r.yn ≤ r.yd := by exact_mod_cast h2y
        linarith
      linarith
    have hcs := tbl_WF.cls_spec hxM hhalf
    have hjmem : tbl.cls x.size ∈ (flatCls st.blocks).map (·.j) := by
      rw [hmapj, List.mem_reverse, List.mem_range'_1]
      have hcM : tbl.cls x.size ≤ 903 := hcs.2.1
      exact ⟨hcs.1, by omega⟩
    obtain ⟨c, hc, hcj⟩ := List.mem_map.1 hjmem
    exact haux.2.2 c hc x hxt hxM hhalf hcj.symm
  · have hnot_half : ¬ 1 / 2 < x.size := by
      have := tbl_WF.b_le_half tbl_WF.M_ge le_rfl; linarith
    unfold wt; rw [ite_eq_right hnot_half, ite_eq_right hxM]
    exact Or.inl (mul_le_mul_of_nonneg_right hD_tiny x.pos.le)

/-! ### Section 4B: End-to-End `checkRowG2Core` and `checkG2Chunk` Soundness -/

/-- Validated basic checks and full block scan yield `RowValid tbl t (mkRP r fn fd)`. -/
theorem rowValid_of_checkBasicRow (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd : Nat}
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hk904 : r.k = 904 → ∃ c0 ∈ flatCls st.blocks, c0.j = 903 ∧ r.yn * c0.bjd ≤ c0.bjn * r.yd)
    {wLo wHi Dint : Nat} {uEnts gEnts : List (Nat × Nat × Nat)}
    (hscan : scanBlocksInt r wLo wHi Dint st.blocks 0 [] 0 [] (Nat.beq r.k 904) (Nat.beq r.anc 0) =
      (true, true, uEnts, gEnts)) :
    RowValid tbl t (mkRP r fn fd) := by
  have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo hbasic
  rcases hbf with ⟨hxpos, hypos, hud_pos, hvd_pos, hwd_pos, hfd_pos, hxy_nat, _, _,
    huv_nat, hv_le, hw_le, hf_le, _, hrk_range, hanc_facts⟩
  obtain ⟨hcv_all, _, _, hk_ex, ha_ex, _⟩ :=
    scan_classes_all_props hrows hinv.1 hxpos hypos hxy_nat hrk_range hscan
  have hrk_le : r.k ≤ 904 := by rcases hrk_range with h | ⟨_, h⟩ <;> omega
  refine ⟨ht_lo, ht_hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · show (r.un : ℝ) / r.ud ≤ (r.vn : ℝ) / r.vd
    rw [div_le_div_iff₀ (by exact_mod_cast hud_pos) (by exact_mod_cast hvd_pos)]
    exact_mod_cast huv_nat
  · show (r.vn : ℝ) / r.vd ≤ 1
    rw [div_le_one (by exact_mod_cast hvd_pos)]
    exact_mod_cast hv_le
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · show (r.wn : ℝ) / r.wd ≤ 1
    rw [div_le_one (by exact_mod_cast hwd_pos)]
    exact_mod_cast hw_le
  · show 1 ≤ (fn : ℝ) / fd
    rw [one_le_div (by exact_mod_cast hfd_pos)]
    exact_mod_cast hf_le
  · intro k hthr
    have hk_eq : k = r.k := by
      by_contra hne
      exact not_isThr_of_ne_k hrows hcv_all hk_ex hk904 hrk_le hxpos hypos ht_lo ht_hi hne hthr
    have hk342 : k ≤ 342 := hthr.2.1
    obtain ⟨c, hc, hcj, hct⟩ := hk_ex (by omega)
    have htc := (chkThrClass_facts hrows r (hcv_all c hc) hct ht_lo ht_hi hxpos hypos hud_pos
      hvd_pos hwd_pos hw_le).2.2.2.2 hcj (by omega)
    rw [hcj, ← hk_eq] at htc
    exact htc
  · intro j ha
    unfold mkRP at ha
    split_ifs at ha with hanc_pos
    simp only [Option.some.injEq] at ha
    subst ha
    obtain ⟨h2j, hj342, _, h3y⟩ := hanc_facts hanc_pos
    obtain ⟨c, hc, hcj, hca⟩ := ha_ex hanc_pos
    have haf := chkAncClass_facts hrows r (hcv_all c hc) hca (by omega) hxpos hypos hwd_pos hw_le
    rw [hcj] at haf
    have hy3 : (r.yn : ℝ) / r.yd ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by exact_mod_cast hypos) (by norm_num)]
      have : (3 : ℝ) * r.yn ≤ r.yd := by exact_mod_cast h3y
      linarith
    exact ⟨h2j, by change r.anc ≤ 342; omega, hy3, haf.2.2.2.1, haf.2.2.2.2.1,
      by rw [show (mkRP r fn fd).y = (r.yn : ℝ) / r.yd from rfl, haf.2.2.2.2.2.1]; exact haf.2.2.2.2.2.2.1⟩

/-- Surplus pricing package for small/medium items `< 1 - t`. -/
def UnitPricingOK (wt : Item → ℝ) (t R : ℝ) : Prop :=
  ∃ (n : Nat) (D : ℝ) (ps sv : Fin n → ℝ) (prox : Item → Option (Fin n)) (K : ℝ),
    0 ≤ D ∧
    (∀ x : Item, x.size < 1 - t → prox x = none → wt x ≤ D * x.size) ∧
    (∀ (x : Item) (j : Fin n), x.size < 1 - t → prox x = some j →
      ps j < x.size ∧ wt x - D * x.size ≤ sv j) ∧
    (∀ m : Fin n → ℕ, ((∀ j, m j = 0) ∨ (∑ j, (m j : ℝ) * ps j) < 1) →
      ∑ j, (m j : ℝ) * sv j ≤ K) ∧
    D + K ≤ R

/-- Surplus pricing package for gap items `≤ t`. -/
def GapPricingOK (wt : Item → ℝ) (t y R : ℝ) : Prop :=
  ∃ (n : Nat) (D : ℝ) (ps sv : Fin n → ℝ) (prox : Item → Option (Fin n)) (K : ℝ),
    0 ≤ D ∧
    (∀ x : Item, x.size ≤ t → prox x = none → wt x ≤ D * x.size) ∧
    (∀ (x : Item) (j : Fin n), x.size ≤ t → prox x = some j →
      ps j < x.size ∧ wt x - D * x.size ≤ sv j) ∧
    (∀ m : Fin n → ℕ, ((∀ j, m j = 0) ∨ (∑ j, (m j : ℝ) * ps j) < y) →
      ∑ j, (m j : ℝ) * sv j ≤ K) ∧
    1 + y * D + K ≤ R

lemma bin_weight_le_of_unit_gap (wt : Item → ℝ) (t y R : ℝ) (hty : t < y)
    (hbig : ∀ x : Item, 1 - t ≤ x.size → wt x ≤ 1)
    (hU : UnitPricingOK wt t R) (hG : GapPricingOK wt t y R)
    (B : List Item) (hB : load B ≤ 1) : weightOf wt B ≤ R := by
  rcases hU with ⟨n₁, D₁, ps₁, sv₁, prox₁, K₁, hD₁, htiny₁, hdisc₁, hknap₁, hR₁⟩
  rcases hG with ⟨n₂, D₂, ps₂, sv₂, prox₂, K₂, hD₂, htiny₂, hdisc₂, hknap₂, hR₂⟩
  exact bin_weight_le_of_pricing_surp wt t y D₁ D₂ R hty hD₁ hD₂
    Finset.univ ps₁ sv₁ prox₁ K₁ htiny₁
    (fun x j hx hp => let h := hdisc₁ x j hx hp; ⟨Finset.mem_univ _, h.1, h.2⟩)
    (fun m hm => hknap₁ m (hm.imp (fun h j => h j (Finset.mem_univ _)) id))
    hR₁ hbig
    Finset.univ ps₂ sv₂ prox₂ K₂ htiny₂
    (fun x j hx hp => let h := hdisc₂ x j hx hp; ⟨Finset.mem_univ _, h.1, h.2⟩)
    (fun m hm => hknap₂ m (hm.imp (fun h j => h j (Finset.mem_univ _)) id))
    hR₂ B hB

lemma unit_pricing_of_int (wt : Item → ℝ) (t R : ℝ) (D : ℝ) (hD : 0 ≤ D)
    (ents : List (Nat × Nat × Nat)) (budInt : Nat) (sp? : Option (List (Nat × Nat × Nat)))
    (hpos : ∀ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1)
    (hok : solveIntList ents 1 1 budInt sp? = true)
    (hcov : ∀ x : Item, x.size < 1 - t → wt x ≤ D * x.size ∨
      ∃ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
        wt x - D * x.size ≤ (e.2.2 : ℝ) / SV)
    (hbud : D + (budInt : ℝ) / SV ≤ R) : UnitPricingOK wt t R := by
  classical
  let ps : Fin ents.length → ℝ := fun i => (ents[i].1 : ℝ) / ents[i].2.1
  let sv : Fin ents.length → ℝ := fun i => (ents[i].2.2 : ℝ) / SV
  let prox : Item → Option (Fin ents.length) := fun x =>
    if h : ∃ i : Fin ents.length, ps i < x.size ∧ wt x - D * x.size ≤ sv i then
      some (Classical.choose h)
    else none
  refine ⟨ents.length, D, ps, sv, prox, (budInt : ℝ) / SV, hD, ?_, ?_, ?_, hbud⟩
  · intro x hx hp
    dsimp only [prox] at hp
    split_ifs at hp with h
    rcases hcov x hx with hwt | ⟨e, he, _, _, hlt, hle⟩
    · exact hwt
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
      exact absurd ⟨⟨i, hi⟩, hlt, hle⟩ h
  · intro x j _ hp
    dsimp only [prox] at hp
    split_ifs at hp with h
    simp only [Option.some.injEq] at hp
    subst hp
    exact Classical.choose_spec h
  · intro m hm
    rcases hm with hz | hsum
    · have h0 : ∑ j : Fin ents.length, (m j : ℝ) * sv j = 0 :=
        Finset.sum_eq_zero (fun j _ => by simp [hz j])
      rw [h0]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have hcap : listCapInt ents (List.ofFn m) < ((1 : Nat) : ℝ) / (1 : Nat) := by
        rw [listCapInt_ofFn]
        simpa [ps] using hsum
      have hval := solveIntList_sound ents 1 1 budInt sp? Nat.one_pos hpos hok (List.ofFn m) hcap
      have hvalR : (listValNat ents (List.ofFn m) : ℝ) ≤ budInt := by exact_mod_cast hval
      have hSV : (0 : ℝ) < SV := by exact_mod_cast SV_pos
      calc ∑ j : Fin ents.length, (m j : ℝ) * sv j
          = (∑ j : Fin ents.length, (m j : ℝ) * (ents[j].2.2 : ℝ)) / SV := by
              simp only [sv, mul_div_assoc']; rw [← Finset.sum_div]
        _ = (listValNat ents (List.ofFn m) : ℝ) / SV := by rw [← listValNat_ofFn ents m]
        _ ≤ (budInt : ℝ) / SV := div_le_div_of_nonneg_right hvalR hSV.le

lemma gap_pricing_of_int (wt : Item → ℝ) (t R : ℝ) (D : ℝ) (hD : 0 ≤ D)
    (yn yd : Nat) (hyd : 0 < yd)
    (ents : List (Nat × Nat × Nat)) (budInt : Nat) (sp? : Option (List (Nat × Nat × Nat)))
    (hpos : ∀ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1)
    (hok : solveIntList ents yn yd budInt sp? = true)
    (hcov : ∀ x : Item, x.size ≤ t → wt x ≤ D * x.size ∨
      ∃ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
        wt x - D * x.size ≤ (e.2.2 : ℝ) / SV)
    (hbud : 1 + ((yn : ℝ) / yd) * D + (budInt : ℝ) / SV ≤ R) :
    GapPricingOK wt t ((yn : ℝ) / yd) R := by
  classical
  let ps : Fin ents.length → ℝ := fun i => (ents[i].1 : ℝ) / ents[i].2.1
  let sv : Fin ents.length → ℝ := fun i => (ents[i].2.2 : ℝ) / SV
  let prox : Item → Option (Fin ents.length) := fun x =>
    if h : ∃ i : Fin ents.length, ps i < x.size ∧ wt x - D * x.size ≤ sv i then
      some (Classical.choose h)
    else none
  refine ⟨ents.length, D, ps, sv, prox, (budInt : ℝ) / SV, hD, ?_, ?_, ?_, hbud⟩
  · intro x hx hp
    dsimp only [prox] at hp
    split_ifs at hp with h
    rcases hcov x hx with hwt | ⟨e, he, _, _, hlt, hle⟩
    · exact hwt
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
      exact absurd ⟨⟨i, hi⟩, hlt, hle⟩ h
  · intro x j _ hp
    dsimp only [prox] at hp
    split_ifs at hp with h
    simp only [Option.some.injEq] at hp
    subst hp
    exact Classical.choose_spec h
  · intro m hm
    rcases hm with hz | hsum
    · have h0 : ∑ j : Fin ents.length, (m j : ℝ) * sv j = 0 :=
        Finset.sum_eq_zero (fun j _ => by simp [hz j])
      rw [h0]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have hcap : listCapInt ents (List.ofFn m) < (yn : ℝ) / yd := by
        rw [listCapInt_ofFn]
        simpa [ps] using hsum
      have hval := solveIntList_sound ents yn yd budInt sp? hyd hpos hok (List.ofFn m) hcap
      have hvalR : (listValNat ents (List.ofFn m) : ℝ) ≤ budInt := by exact_mod_cast hval
      have hSV : (0 : ℝ) < SV := by exact_mod_cast SV_pos
      calc ∑ j : Fin ents.length, (m j : ℝ) * sv j
          = (∑ j : Fin ents.length, (m j : ℝ) * (ents[j].2.2 : ℝ)) / SV := by
              simp only [sv, mul_div_assoc']; rw [← Finset.sum_div]
        _ = (listValNat ents (List.ofFn m) : ℝ) / SV := by rw [← listValNat_ofFn ents m]
        _ ≤ (budInt : ℝ) / SV := div_le_div_of_nonneg_right hvalR hSV.le

lemma unit_pricing_of_exact (wt : Item → ℝ) (t R : ℝ) (D : ℝ) (hD : 0 ≤ D)
    (ents : List (Nat × Nat × Nat × Nat)) (budN budD : Nat) (hbudD : 0 < budD)
    (hpos : ∀ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2)
    (hok : solveExactList ents 1 1 budN budD = true)
    (hcov : ∀ x : Item, x.size < 1 - t → wt x ≤ D * x.size ∨
      ∃ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
        wt x - D * x.size ≤ (e.2.2.1 : ℝ) / e.2.2.2)
    (hbud : D + (budN : ℝ) / budD ≤ R) : UnitPricingOK wt t R := by
  classical
  let ps : Fin ents.length → ℝ := fun i => (ents[i].1 : ℝ) / ents[i].2.1
  let sv : Fin ents.length → ℝ := fun i => (ents[i].2.2.1 : ℝ) / ents[i].2.2.2
  let prox : Item → Option (Fin ents.length) := fun x =>
    if h : ∃ i : Fin ents.length, ps i < x.size ∧ wt x - D * x.size ≤ sv i then
      some (Classical.choose h)
    else none
  refine ⟨ents.length, D, ps, sv, prox, (budN : ℝ) / budD, hD, ?_, ?_, ?_, hbud⟩
  · intro x hx hp
    dsimp only [prox] at hp
    split_ifs at hp with h
    rcases hcov x hx with hwt | ⟨e, he, _, _, _, hlt, hle⟩
    · exact hwt
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
      exact absurd ⟨⟨i, hi⟩, hlt, hle⟩ h
  · intro x j _ hp
    dsimp only [prox] at hp
    split_ifs at hp with h
    simp only [Option.some.injEq] at hp
    subst hp
    exact Classical.choose_spec h
  · intro m hm
    rcases hm with hz | hsum
    · have h0 : ∑ j : Fin ents.length, (m j : ℝ) * sv j = 0 :=
        Finset.sum_eq_zero (fun j _ => by simp [hz j])
      rw [h0]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have hcap : listCapEx ents (List.ofFn m) < ((1 : Nat) : ℝ) / (1 : Nat) := by
        rw [listCapEx_ofFn]
        simpa [ps] using hsum
      have hval := solveExactList_sound ents 1 1 budN budD Nat.one_pos hbudD hpos hok (List.ofFn m) hcap
      simpa [listValEx_ofFn, sv] using hval

lemma gap_pricing_of_exact (wt : Item → ℝ) (t R : ℝ) (D : ℝ) (hD : 0 ≤ D)
    (yn yd : Nat) (hyd : 0 < yd)
    (ents : List (Nat × Nat × Nat × Nat)) (budN budD : Nat) (hbudD : 0 < budD)
    (hpos : ∀ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2)
    (hok : solveExactList ents yn yd budN budD = true)
    (hcov : ∀ x : Item, x.size ≤ t → wt x ≤ D * x.size ∨
      ∃ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
        wt x - D * x.size ≤ (e.2.2.1 : ℝ) / e.2.2.2)
    (hbud : 1 + ((yn : ℝ) / yd) * D + (budN : ℝ) / budD ≤ R) :
    GapPricingOK wt t ((yn : ℝ) / yd) R := by
  classical
  let ps : Fin ents.length → ℝ := fun i => (ents[i].1 : ℝ) / ents[i].2.1
  let sv : Fin ents.length → ℝ := fun i => (ents[i].2.2.1 : ℝ) / ents[i].2.2.2
  let prox : Item → Option (Fin ents.length) := fun x =>
    if h : ∃ i : Fin ents.length, ps i < x.size ∧ wt x - D * x.size ≤ sv i then
      some (Classical.choose h)
    else none
  refine ⟨ents.length, D, ps, sv, prox, (budN : ℝ) / budD, hD, ?_, ?_, ?_, hbud⟩
  · intro x hx hp
    dsimp only [prox] at hp
    split_ifs at hp with h
    rcases hcov x hx with hwt | ⟨e, he, _, _, _, hlt, hle⟩
    · exact hwt
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
      exact absurd ⟨⟨i, hi⟩, hlt, hle⟩ h
  · intro x j _ hp
    dsimp only [prox] at hp
    split_ifs at hp with h
    simp only [Option.some.injEq] at hp
    subst hp
    exact Classical.choose_spec h
  · intro m hm
    rcases hm with hz | hsum
    · have h0 : ∑ j : Fin ents.length, (m j : ℝ) * sv j = 0 :=
        Finset.sum_eq_zero (fun j _ => by simp [hz j])
      rw [h0]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have hcap : listCapEx ents (List.ofFn m) < (yn : ℝ) / yd := by
        rw [listCapEx_ofFn]
        simpa [ps] using hsum
      have hval := solveExactList_sound ents yn yd budN budD hyd hbudD hpos hok (List.ofFn m) hcap
      simpa [listValEx_ofFn, sv] using hval

lemma gap_pricing_of_k904 (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd : Nat}
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hk904 : ∃ c0 ∈ flatCls st.blocks, c0.j = 903 ∧ r.yn * c0.bjd ≤ c0.bjn * r.yd)
    (D : ℝ) (hD : 0 ≤ D)
    (hD_tiny : (fn : ℝ) / fd * tbl.tinyD t ((r.wn : ℝ) / r.wd) ≤ D)
    (hbud : 1 + ((r.yn : ℝ) / r.yd) * D + 0 ≤ (Rn : ℝ) / Rd) :
    GapPricingOK (wt tbl t (mkRP r fn fd)) t ((r.yn : ℝ) / r.yd) ((Rn : ℝ) / Rd) := by
  have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo hbasic
  rcases hbf with ⟨_, hypos, _, _, _, _, _, _, h2y, _, _, _, _, _, _, _⟩
  obtain ⟨c0, hc0, hc0j, hc0y⟩ := hk904
  obtain ⟨cOrig, hcOrig, hm0⟩ := forall₂_mem_right (sameSkeleton_flatCls_forall hinv.1) c0 hc0
  have hc0_cv : initClassValid c0 :=
    sameClsMeta_initClassValid hm0 ((initSweepState_spec hrows).2.2.1 cOrig hcOrig).1
  have hc0_pos := initClassValid_pos hrows hc0_cv
  have hy_le_bM : (r.yn : ℝ) / r.yd ≤ tbl.b tbl.M := by
    change (r.yn : ℝ) / r.yd ≤ tbl.b 903
    rw [← hc0j, ← hc0_pos.2.2.2.2.1, div_le_div_iff₀ (by exact_mod_cast hypos) (by exact_mod_cast hc0_pos.2.1)]
    exact_mod_cast hc0y
  have hy_half : (r.yn : ℝ) / r.yd ≤ 1 / 2 := by
    rw [div_le_iff₀ (by exact_mod_cast hypos)]
    have : (2 : ℝ) * r.yn ≤ r.yd := by exact_mod_cast h2y
    linarith
  refine ⟨0, D, Fin.elim0, Fin.elim0, fun _ => none, 0, hD, ?_, fun _ j _ hp => by simp at hp,
    fun _ _ => by simp, hbud⟩
  intro x hx _
  have hnot_half : ¬ 1 / 2 < x.size := by linarith
  have hnot_bM : ¬ tbl.b tbl.M < x.size := by linarith
  unfold wt
  rw [ite_eq_right hnot_half, ite_eq_right hnot_bM]
  exact mul_le_mul_of_nonneg_right hD_tiny x.pos.le

/-- One certified row `(r.xn/r.xd, r.yn/r.yd)` establishes both `RowValid` and bin weight `≤ Rn / Rd`. -/
theorem checkRowG2Core_sound (hrows : checkAllRowsOK = true)
    {st' : SweepState} {done todo' : List EvItem} (hinv : SweepInv st' done todo')
    (r : DualRow) {prevYn prevYd fn fd : Nat}
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo' = true)
    {exU exG : Bool} {spU spG : Option (List (Nat × Nat × Nat))}
    (hcore : checkRowG2Core r st' fn fd exU spU exG spG = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo', t < (e.bpn : ℝ) / e.bpd) :
    RowValid tbl t (mkRP r fn fd) ∧
    ∀ B : List Item, load B ≤ 1 → weightOf (wt tbl t (mkRP r fn fd)) B ≤ (Rn : ℝ) / Rd := by
  have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo' hbasic
  rcases hbf with ⟨hxpos, hypos, _, _, hwd_pos, hfd_pos, hxy_nat, _, h2y, _, _, hw_le, _, _, hrk_range, _⟩
  have htv := sameClsMeta_initTinyValid hinv.2.1 (initSweepState_spec hrows).2.2.2.1
  have htinyM : 0 < st'.tiny.M := htv.2.2
  set tnRaw := fn * (st'.tiny.P * (r.wd - r.wn) + st'.tiny.Q * r.wn) * Bd
  set tdRaw := fd * st'.tiny.M * r.wd * Bn
  have htd_pos : 0 < tdRaw :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hfd_pos htinyM) hwd_pos) Bn_pos
  set Dint := (SV * tnRaw + tdRaw - 1) / tdRaw
  set wLo := (SV * r.wn) / r.wd
  set wHi := (SV * r.wn + r.wd - 1) / r.wd
  set swLo := SV - wLo
  set swHi := SV - wHi
  obtain ⟨seenK, seenAnc, unitEnts, gapEnts, hscanOpt_eq⟩ :
      ∃ sK sA uE gE, scanBlocksOpt r wLo wHi swLo swHi Dint st'.blocks 0 [] 0 [] (Nat.beq r.k 904) (Nat.beq r.anc 0) =
        (sK, sA, uE, gE) := by
    cases h : scanBlocksOpt r wLo wHi swLo swHi Dint st'.blocks 0 [] 0 [] (Nat.beq r.k 904) (Nat.beq r.anc 0)
    exact ⟨_, _, _, _, rfl⟩
  unfold checkRowG2Core at hcore
  dsimp only at hcore
  have hscan_rw := hscanOpt_eq
  dsimp only [Dint, wLo, wHi, swLo, swHi, tnRaw, tdRaw] at hscan_rw
  rw [hscan_rw] at hcore
  dsimp only at hcore
  simp only [Bool.and_eq_true, Nat.ble_eq] at hcore
  rcases hcore with ⟨⟨⟨hk904_ok, hDint_le_R⟩, hGapInt_le_R⟩, ⟨hseenK, hseenAnc⟩, hsolve⟩
  rw [hseenK, hseenAnc] at hscanOpt_eq
  have hscan_eq : scanBlocksInt r wLo wHi Dint st'.blocks 0 [] 0 [] (Nat.beq r.k 904) (Nat.beq r.anc 0) =
      (true, true, unitEnts, gapEnts) := by
    dsimp only [wLo, wHi]
    exact scanBlocksOpt_eq_scanBlocksInt hrows hinv.1 hxpos hypos hxy_nat hwd_pos hw_le hrk_range hscanOpt_eq
  have hk904 : r.k = 904 → ∃ c0 ∈ flatCls st'.blocks, c0.j = 903 ∧ r.yn * c0.bjd ≤ c0.bjn * r.yd := by
    intro hk
    rw [nat_beq_true hk] at hk904_ok
    cases hb : st'.blocks with
    | nil => rw [hb] at hk904_ok; simp at hk904_ok
    | cons p rest =>
      rcases p with ⟨minJ, cs⟩
      cases cs with
      | nil => rw [hb] at hk904_ok; simp at hk904_ok
      | cons c0 csRest =>
        rw [hb] at hk904_ok
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hk904_ok
        refine ⟨c0, ?_, hk904_ok.1, hk904_ok.2⟩
        rw [flatCls]; simp
  have hrv := rowValid_of_checkBasicRow hrows hinv r hbasic ht_lo ht_hi hk904 hscan_eq
  refine ⟨hrv, ?_⟩
  have hDeff_tiny : (fn : ℝ) / fd * tbl.tinyD t ((r.wn : ℝ) / r.wd) ≤ (tnRaw : ℝ) / tdRaw := by
    have h0 := tinyD_le_Deff hrows hinv r.wn r.wd fn fd hwd_pos hw_le hfd_pos t hd_lt ht_lt
    dsimp only [tnRaw, tdRaw]
    push_cast at h0 ⊢
    exact h0
  have hDint_tiny : (fn : ℝ) / fd * tbl.tinyD t ((r.wn : ℝ) / r.wd) ≤ (Dint : ℝ) / SV :=
    le_trans hDeff_tiny (D_eff_le_Dint tnRaw tdRaw htd_pos)
  have hscan_snd := scanBlocksInt_sound hrows hinv r hbasic ht_lo ht_hi hd_lt ht_lt hDint_tiny hk904 hscan_eq
  rcases hscan_snd with ⟨huPos, hgPos, huCov, hgCov⟩
  have hSVR : (0 : ℝ) < SV := by exact_mod_cast SV_pos
  have hRdR : (0 : ℝ) < Rd := by exact_mod_cast Rd_pos
  have hydR : (0 : ℝ) < r.yd := by exact_mod_cast hypos
  have ht_half : t < 1 / 2 := by
    have hy_half : (r.yn : ℝ) / r.yd ≤ 1 / 2 := by
      rw [div_le_iff₀ hydR]
      have : (2 : ℝ) * r.yn ≤ r.yd := by exact_mod_cast h2y
      linarith
    linarith
  have hbig : ∀ x : Item, 1 - t ≤ x.size → wt tbl t (mkRP r fn fd) x ≤ 1 := by
    intro x hxt
    have hhalf : 1 / 2 < x.size := by linarith
    rw [Table.WF.wt_huge (τ := tbl) t (mkRP r fn fd) hhalf]
    exact chargeOf_le_one hrv.w0 hrv.w1
  have hty : t < (r.yn : ℝ) / r.yd := ht_hi
  have hDint_nn : 0 ≤ (Dint : ℝ) / SV := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hint_unit_bud : (Dint : ℝ) / SV + (((Rn * SV - Dint * Rd) / Rd : Nat) : ℝ) / SV ≤ (Rn : ℝ) / Rd := by
    have hdiv : ((Rn * SV - Dint * Rd) / Rd) * Rd ≤ Rn * SV - Dint * Rd :=
      Nat.div_mul_le_self _ _
    have hnat : (Dint + (Rn * SV - Dint * Rd) / Rd) * Rd ≤ Rn * SV := by
      calc (Dint + (Rn * SV - Dint * Rd) / Rd) * Rd
          = Dint * Rd + ((Rn * SV - Dint * Rd) / Rd) * Rd := Nat.add_mul _ _ _
        _ ≤ Dint * Rd + (Rn * SV - Dint * Rd) := Nat.add_le_add_left hdiv _
        _ = Rn * SV := Nat.add_sub_of_le hDint_le_R
    have hR : ((Dint : ℝ) + ((Rn * SV - Dint * Rd) / Rd : Nat)) * Rd ≤ Rn * SV := by
      exact_mod_cast hnat
    rw [← add_div, div_le_div_iff₀ hSVR hRdR]
    linarith
  have hint_gap_bud : 1 + ((r.yn : ℝ) / r.yd) * ((Dint : ℝ) / SV) +
      (((Rn * r.yd * SV - (r.yd * SV + r.yn * Dint) * Rd) / (Rd * r.yd) : Nat) : ℝ) / SV ≤ (Rn : ℝ) / Rd := by
    set bg := (Rn * r.yd * SV - (r.yd * SV + r.yn * Dint) * Rd) / (Rd * r.yd)
    have hdiv : bg * (Rd * r.yd) ≤ Rn * r.yd * SV - (r.yd * SV + r.yn * Dint) * Rd :=
      Nat.div_mul_le_self _ _
    have hnat : (r.yd * SV + r.yn * Dint) * Rd + bg * (Rd * r.yd) ≤ Rn * r.yd * SV := by
      calc (r.yd * SV + r.yn * Dint) * Rd + bg * (Rd * r.yd)
          ≤ (r.yd * SV + r.yn * Dint) * Rd + (Rn * r.yd * SV - (r.yd * SV + r.yn * Dint) * Rd) :=
            Nat.add_le_add_left hdiv _
        _ = Rn * r.yd * SV := Nat.add_sub_of_le hGapInt_le_R
    have hR : (((r.yd : ℝ) * SV + r.yn * Dint) + bg * r.yd) * Rd ≤ (Rn : ℝ) * (r.yd * SV) := by
      have hcast : (((r.yd * SV + r.yn * Dint) * Rd + bg * (Rd * r.yd) : Nat) : ℝ) ≤ Rn * r.yd * SV := by
        exact_mod_cast hnat
      push_cast at hcast
      linarith
    have hden_pos : 0 < (r.yd : ℝ) * SV := mul_pos hydR hSVR
    have hlhs : 1 + ((r.yn : ℝ) / r.yd) * ((Dint : ℝ) / SV) + (bg : ℝ) / SV =
        (((r.yd : ℝ) * SV + r.yn * Dint) + bg * r.yd) / ((r.yd : ℝ) * SV) := by
      field_simp
    rw [hlhs, div_le_div_iff₀ hden_pos hRdR]
    exact hR
  have hint_gap_bud0 : 1 + ((r.yn : ℝ) / r.yd) * ((Dint : ℝ) / SV) + 0 ≤ (Rn : ℝ) / Rd := by
    have hR : ((r.yd : ℝ) * SV + r.yn * Dint) * Rd ≤ (Rn : ℝ) * (r.yd * SV) := by
      have hcast : (((r.yd * SV + r.yn * Dint) * Rd : Nat) : ℝ) ≤ Rn * r.yd * SV := by
        exact_mod_cast hGapInt_le_R
      push_cast at hcast
      linarith
    have hden_pos : 0 < (r.yd : ℝ) * SV := mul_pos hydR hSVR
    have hlhs : 1 + ((r.yn : ℝ) / r.yd) * ((Dint : ℝ) / SV) + 0 =
        ((r.yd : ℝ) * SV + r.yn * Dint) / ((r.yd : ℝ) * SV) := by
      field_simp; ring
    rw [hlhs, div_le_div_iff₀ hden_pos hRdR]
    exact hR
  cases h_ex : exU || exG
  · rw [h_ex] at hsolve
    dsimp only at hsolve
    simp only [Bool.and_eq_true] at hsolve
    rcases hsolve with ⟨huOK, hgOK⟩
    have hU := unit_pricing_of_int (wt tbl t (mkRP r fn fd)) t ((Rn : ℝ) / Rd)
      ((Dint : ℝ) / SV) hDint_nn unitEnts ((Rn * SV - Dint * Rd) / Rd) spU
      huPos huOK huCov hint_unit_bud
    have hG : GapPricingOK (wt tbl t (mkRP r fn fd)) t ((r.yn : ℝ) / r.yd) ((Rn : ℝ) / Rd) := by
      rcases hrk_range with hrk904 | ⟨_, hrk903⟩
      · exact gap_pricing_of_k904 hrows hinv r hbasic ht_hi (hk904 hrk904)
          ((Dint : ℝ) / SV) hDint_nn hDint_tiny hint_gap_bud0
      · have hk_ne : Nat.beq r.k 904 = false := nat_beq_false (by omega)
        rw [hk_ne] at hgOK; simp only [Bool.false_or] at hgOK
        exact gap_pricing_of_int (wt tbl t (mkRP r fn fd)) t ((Rn : ℝ) / Rd)
          ((Dint : ℝ) / SV) hDint_nn r.yn r.yd hypos gapEnts
          ((Rn * r.yd * SV - (r.yd * SV + r.yn * Dint) * Rd) / (Rd * r.yd)) spG
          hgPos hgOK (hgCov hrk903) hint_gap_bud
    exact bin_weight_le_of_unit_gap (wt tbl t (mkRP r fn fd)) t ((r.yn : ℝ) / r.yd) ((Rn : ℝ) / Rd)
      hty hbig hU hG
  · rw [h_ex] at hsolve
    dsimp only at hsolve
    set Dn := (fracRed tnRaw tdRaw).1
    set Dd := (fracRed tnRaw tdRaw).2
    have hfr := fracRed_eq tnRaw tdRaw htd_pos
    have hDeff_eq : (Dn : ℝ) / Dd = (tnRaw : ℝ) / tdRaw := hfr.2
    have hD_tiny : (fn : ℝ) / fd * tbl.tinyD t ((r.wn : ℝ) / r.wd) ≤ (Dn : ℝ) / Dd := by
      rw [hDeff_eq]; exact hDeff_tiny
    have hDn_nn : 0 ≤ (Dn : ℝ) / Dd := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    simp only [Bool.and_eq_true, Nat.blt, Nat.ble_eq] at hsolve
    rcases hsolve with ⟨⟨⟨hDd_pos, hDn_le_R⟩, hGapEx_le_R⟩, huOK, hgOK⟩
    have hDdR : (0 : ℝ) < Dd := by exact_mod_cast hDd_pos
    have hU : UnitPricingOK (wt tbl t (mkRP r fn fd)) t ((Rn : ℝ) / Rd) := by
      cases hexU : exU
      · rw [hexU] at huOK; dsimp only at huOK
        exact unit_pricing_of_int (wt tbl t (mkRP r fn fd)) t ((Rn : ℝ) / Rd)
          ((Dint : ℝ) / SV) hDint_nn unitEnts ((Rn * SV - Dint * Rd) / Rd) spU
          huPos huOK huCov hint_unit_bud
      · rw [hexU] at huOK; dsimp only at huOK
        set Dlo := (SV * Dn) / Dd
        have huEx := scanUnitExBlocks_sound hrows hinv r hDd_pos rfl rfl rfl rfl rfl
          hbasic ht_lo ht_hi hd_lt ht_lt hD_tiny hk904 hscan_eq
        have hbud : (Dn : ℝ) / Dd + ((Rn * Dd - Dn * Rd : Nat) : ℝ) / (Rd * Dd : Nat) ≤ (Rn : ℝ) / Rd := by
          push_cast [Nat.cast_sub hDn_le_R]
          have : (Dn : ℝ) / Dd + ((Rn : ℝ) * Dd - Dn * Rd) / (Rd * Dd) = (Rn : ℝ) / Rd := by
            field_simp; ring
          exact this.le
        exact unit_pricing_of_exact (wt tbl t (mkRP r fn fd)) t ((Rn : ℝ) / Rd)
          ((Dn : ℝ) / Dd) hDn_nn (scanUnitExBlocks r Dn Dd wLo wHi swLo swHi Dlo st'.blocks (0, 1, []))
          (Rn * Dd - Dn * Rd) (Rd * Dd) (Nat.mul_pos Rd_pos hDd_pos) huEx.1 huOK huEx.2 hbud
    have hG : GapPricingOK (wt tbl t (mkRP r fn fd)) t ((r.yn : ℝ) / r.yd) ((Rn : ℝ) / Rd) := by
      rcases hrk_range with hrk904 | ⟨_, hrk903⟩
      · have hbud0 : 1 + ((r.yn : ℝ) / r.yd) * ((Dn : ℝ) / Dd) + 0 ≤ (Rn : ℝ) / Rd := by
          have hR : ((r.yd : ℝ) * Dd + r.yn * Dn) * Rd ≤ (Rn : ℝ) * (r.yd * Dd) := by
            have hcast : (((r.yd * Dd + r.yn * Dn) * Rd : Nat) : ℝ) ≤ Rn * r.yd * Dd := by
              exact_mod_cast hGapEx_le_R
            push_cast at hcast
            linarith
          have hden_pos : 0 < (r.yd : ℝ) * Dd := mul_pos hydR hDdR
          have hlhs : 1 + ((r.yn : ℝ) / r.yd) * ((Dn : ℝ) / Dd) + 0 =
              ((r.yd : ℝ) * Dd + r.yn * Dn) / ((r.yd : ℝ) * Dd) := by
            field_simp; ring
          rw [hlhs, div_le_div_iff₀ hden_pos hRdR]
          exact hR
        exact gap_pricing_of_k904 hrows hinv r hbasic ht_hi (hk904 hrk904)
          ((Dn : ℝ) / Dd) hDn_nn hD_tiny hbud0
      · have hk_ne : Nat.beq r.k 904 = false := nat_beq_false (by omega)
        rw [hk_ne] at hgOK; simp only [Bool.false_or] at hgOK
        cases hexG : exG
        · rw [hexG] at hgOK; dsimp only at hgOK
          exact gap_pricing_of_int (wt tbl t (mkRP r fn fd)) t ((Rn : ℝ) / Rd)
            ((Dint : ℝ) / SV) hDint_nn r.yn r.yd hypos gapEnts
            ((Rn * r.yd * SV - (r.yd * SV + r.yn * Dint) * Rd) / (Rd * r.yd)) spG
            hgPos hgOK (hgCov hrk903) hint_gap_bud
        · rw [hexG] at hgOK; dsimp only at hgOK
          have hgEx := scanGapExBlocks_sound hrows hinv r hDd_pos hrk903 hbasic ht_lo ht_hi hd_lt ht_lt hD_tiny hscan_eq
          have hbud : 1 + ((r.yn : ℝ) / r.yd) * ((Dn : ℝ) / Dd) +
              ((Rn * r.yd * Dd - (r.yd * Dd + r.yn * Dn) * Rd : Nat) : ℝ) / (Rd * r.yd * Dd : Nat) ≤ (Rn : ℝ) / Rd := by
            push_cast [Nat.cast_sub hGapEx_le_R]
            have : 1 + ((r.yn : ℝ) / r.yd) * ((Dn : ℝ) / Dd) +
                ((Rn : ℝ) * r.yd * Dd - (r.yd * Dd + r.yn * Dn) * Rd) / (Rd * r.yd * Dd) = (Rn : ℝ) / Rd := by
              field_simp; ring
            exact this.le
          exact gap_pricing_of_exact (wt tbl t (mkRP r fn fd)) t ((Rn : ℝ) / Rd)
            ((Dn : ℝ) / Dd) hDn_nn r.yn r.yd hypos (scanGapExBlocks r Dn Dd st'.blocks (0, 1, []))
            (Rn * r.yd * Dd - (r.yd * Dd + r.yn * Dn) * Rd) (Rd * r.yd * Dd)
            (Nat.mul_pos (Nat.mul_pos Rd_pos hypos) hDd_pos) hgEx.1 hgOK hgEx.2 hbud
    exact bin_weight_le_of_unit_gap (wt tbl t (mkRP r fn fd)) t ((r.yn : ℝ) / r.yd) ((Rn : ℝ) / Rd)
      hty hbig hU hG

/-- Soundness of `checkG2ChunkAux` across an arbitrary list of rows. -/
theorem checkG2ChunkAux_sound (hrows : checkAllRowsOK = true) :
    ∀ (rows : List DualRow) (idx : Nat) (st : SweepState) (done evs : List EvItem)
      (evIdx prevYn prevYd : Nat) (tinyC : List (Nat × Nat × Nat))
      (exC : List (Nat × Bool)) (spC : List (Nat × Bool × List (Nat × Nat × Nat)))
      (endIdx : Nat) (stEnd : SweepState) (evIdxEnd ynEnd ydEnd : Nat),
    0 < prevYd →
    SweepInv st done evs →
    (∀ e ∈ done, (e.bpn : ℝ) / e.bpd ≤ (prevYn : ℝ) / prevYd) →
    checkG2ChunkAux idx rows st evs evIdx prevYn prevYd tinyC exC spC =
      some (endIdx, stEnd, evIdxEnd, ynEnd, ydEnd) →
    ∃ extra todoEnd : List EvItem,
      evs = extra ++ todoEnd ∧
      evIdxEnd = evIdx + extra.length ∧
      0 < ydEnd ∧
      SweepInv stEnd (done ++ extra) todoEnd ∧
      (∀ e ∈ done ++ extra, (e.bpn : ℝ) / e.bpd ≤ (ynEnd : ℝ) / ydEnd) ∧
      (∀ t : ℝ, (prevYn : ℝ) / prevYd < t → t < (ynEnd : ℝ) / ydEnd →
        (∀ r ∈ rows, t ≠ (r.yn : ℝ) / r.yd) →
        ∃ rp : RowParams, RowValid tbl t rp ∧
          ∀ B : List Item, load B ≤ 1 → weightOf (wt tbl t rp) B ≤ (Rn : ℝ) / Rd)
  | [], idx, st, done, evs, evIdx, prevYn, prevYd, tinyC, exC, spC, endIdx, stEnd, evIdxEnd, ynEnd, ydEnd,
      hprevYd, hinv, hdone, hok => by
    simp only [checkG2ChunkAux, Option.some.injEq, Prod.mk.injEq] at hok
    rcases hok with ⟨_, rfl, rfl, rfl, rfl⟩
    refine ⟨[], evs, rfl, rfl, hprevYd, by simpa using hinv, by simpa using hdone, ?_⟩
    intro t ht_lo ht_hi _
    linarith
  | r :: rest, idx, st, done, evs, evIdx, prevYn, prevYd, tinyC, exC, spC, endIdx, stEnd, evIdxEnd, ynEnd, ydEnd,
      hprevYd, hinv, hdone, hok => by
    unfold checkG2ChunkAux at hok
    dsimp only at hok
    set tf := match tinyC with
      | (ti, fn', fd') :: tr => match Nat.beq ti idx with | true => (fn', fd', tr) | false => (1, 1, tinyC)
      | [] => (1, 1, [])
    set fn := tf.1
    set fd := tf.2.1
    set tinyC' := tf.2.2
    cases hcons : consumeEvs r.xn r.xd st evs evIdx with
    | none => rw [hcons] at hok; simp at hok
    | some consRes =>
      rcases consRes with ⟨st', todo', evIdx'⟩
      rw [hcons] at hok; dsimp only at hok
      cases hbas : checkBasicRow r prevYn prevYd fn fd todo' with
      | false => rw [hbas] at hok; simp at hok
      | true =>
        rw [hbas] at hok; dsimp only at hok
        set phU := popHint idx false exC spC
        set exU := phU.1
        set spU := phU.2.1
        set ex1 := phU.2.2.1
        set sp1 := phU.2.2.2
        set phG := match Nat.beq r.k 904 with | true => (false, none, ex1, sp1) | false => popHint idx true ex1 sp1
        set exG := phG.1
        set spG := phG.2.1
        set ex2 := phG.2.2.1
        set sp2 := phG.2.2.2
        cases hcore : checkRowG2Core r st' fn fd exU spU exG spG with
        | false => rw [hcore] at hok; simp at hok
        | true =>
          rw [hcore] at hok; dsimp only at hok
          have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo' hbas
          rcases hbf with ⟨hxpos, hypos, _, _, _, _, hxy_nat, hprev_eq, _, _, _, _, _, htodo_hd, _, _⟩
          have hprev_div : (prevYn : ℝ) / prevYd = (r.xn : ℝ) / r.xd := by
            rw [div_eq_div_iff (by exact_mod_cast hprevYd.ne') (by exact_mod_cast hxpos.ne')]
            exact_mod_cast hprev_eq.symm
          have hxy_div : (r.xn : ℝ) / r.xd < (r.yn : ℝ) / r.yd := by
            rw [div_lt_div_iff₀ (by exact_mod_cast hxpos) (by exact_mod_cast hypos)]
            exact_mod_cast hxy_nat
          have hdone_r : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd ≤ (r.xn : ℝ) / r.xd := by
            intro e he; rw [← hprev_div]; exact hdone e he
          obtain ⟨extra₁, hevs₁, hevIdx₁, hinv₁, hdone₁, _⟩ :=
            consumeEvs_SweepInv hrows r.xn r.xd hxpos evs done st st' todo' evIdx evIdx' hinv hdone_r hcons
          have hdone₁_y : ∀ e ∈ done ++ extra₁, (e.bpn : ℝ) / e.bpd ≤ (r.yn : ℝ) / r.yd :=
            fun e he => le_trans (hdone₁ e he) hxy_div.le
          obtain ⟨extra₂, todoEnd, hevs₂, hevIdx₂, hydEnd, hinvEnd, hdoneEnd, hcover_rest⟩ :=
            checkG2ChunkAux_sound hrows rest (idx + 1) st' (done ++ extra₁) todo' evIdx' r.yn r.yd
              tinyC' ex2 sp2 endIdx stEnd evIdxEnd ynEnd ydEnd hypos hinv₁ hdone₁_y hok
          refine ⟨extra₁ ++ extra₂, todoEnd, ?_, ?_, hydEnd, ?_, ?_, ?_⟩
          · rw [hevs₁, hevs₂, List.append_assoc]
          · rw [hevIdx₂, hevIdx₁, List.length_append, Nat.add_assoc]
          · simpa only [← List.append_assoc] using hinvEnd
          · simpa only [← List.append_assoc] using hdoneEnd
          · intro t ht_lo ht_hi hne
            have hne_r : t ≠ (r.yn : ℝ) / r.yd := hne r (by simp)
            rcases lt_or_gt_of_ne hne_r with ht_lt_r | ht_gt_r
            · have ht_gt_x : (r.xn : ℝ) / r.xd < t := by rw [← hprev_div]; exact ht_lo
              have hd_lt : ∀ e ∈ done ++ extra₁, (e.bpn : ℝ) / e.bpd < t :=
                fun e he => lt_of_le_of_lt (hdone₁ e he) ht_gt_x
              have ht_lt : ∀ e ∈ todo', t < (e.bpn : ℝ) / e.bpd := by
                cases htd : todo' with
                | nil => intro e he; cases he
                | cons a l =>
                  intro e he
                  have ha_mem : a ∈ (todo' : List EvItem).head? := by rw [htd]; rfl
                  have hya := htodo_hd a ha_mem
                  have hpos_all : ∀ e' ∈ a :: l, 0 < e'.bpd := by
                    intro e' he'
                    exact (hinv₁.2.2.2.2.1 e' (List.mem_append_right _ (by rw [htd]; exact he'))).1
                  have ha_div : (r.yn : ℝ) / r.yd ≤ (a.bpn : ℝ) / a.bpd := by
                    rw [div_le_div_iff₀ (by exact_mod_cast hypos) (by exact_mod_cast (hpos_all a (by simp)))]
                    exact_mod_cast hya
                  have hnd_a : bpsNondecr (a :: l) = true := by rw [← htd]; exact hinv₁.2.2.2.1
                  have hle_e := bpsNondecr_ge_head a l hnd_a hpos_all e he
                  exact lt_of_lt_of_le ht_lt_r (le_trans ha_div hle_e)
              exact ⟨mkRP r fn fd, checkRowG2Core_sound hrows hinv₁ r hbas hcore ht_gt_x ht_lt_r hd_lt ht_lt⟩
            · exact hcover_rest t ht_gt_r ht_hi (fun r' hr' => hne r' (by simp [hr']))

/-- Soundness of one verified checkpoint chunk `checkG2Chunk startPt endPt = true`. -/
theorem checkG2Chunk_sound (hrows : checkAllRowsOK = true) (startPt endPt : ChunkPt)
    (st0 : SweepState) (happly0 : applyChunkPt startPt = some st0)
    (hinv0 : SweepInv st0 (evList.take startPt.evIdx) (evList.drop startPt.evIdx))
    (hidx0 : startPt.evIdx ≤ evList.length)
    (hyd0 : 0 < startPt.prevYd)
    (hdone0 : ∀ e ∈ evList.take startPt.evIdx, (e.bpn : ℝ) / e.bpd ≤ (startPt.prevYn : ℝ) / startPt.prevYd)
    (hchk : checkG2Chunk startPt endPt = true) :
    ∃ stEnd : SweepState,
      applyChunkPt endPt = some stEnd ∧
      SweepInv stEnd (evList.take endPt.evIdx) (evList.drop endPt.evIdx) ∧
      endPt.evIdx ≤ evList.length ∧
      0 < endPt.prevYd ∧
      (∀ e ∈ evList.take endPt.evIdx, (e.bpn : ℝ) / e.bpd ≤ (endPt.prevYn : ℝ) / endPt.prevYd) ∧
      (∀ t : ℝ, (startPt.prevYn : ℝ) / startPt.prevYd < t → t < (endPt.prevYn : ℝ) / endPt.prevYd →
        (∀ r ∈ dualsList, t ≠ (r.yn : ℝ) / r.yd) →
        ∃ rp : RowParams, RowValid tbl t rp ∧
          ∀ B : List Item, load B ≤ 1 → weightOf (wt tbl t rp) B ≤ (Rn : ℝ) / Rd) := by
  unfold checkG2Chunk at hchk
  rw [happly0] at hchk; dsimp only at hchk
  set rows := (dualsList.drop startPt.startIdx).take (endPt.startIdx - startPt.startIdx)
  set tinyC := tinyFList.dropWhile (fun t => Nat.blt t.1 startPt.startIdx)
  set exC := exactCalls.dropWhile (fun t => Nat.blt t.1 startPt.startIdx)
  set spC := splitHintsList.dropWhile (fun t => Nat.blt t.1 startPt.startIdx)
  cases haux : checkG2ChunkAux startPt.startIdx rows st0 (evList.drop startPt.evIdx) startPt.evIdx
      startPt.prevYn startPt.prevYd tinyC exC spC with
  | none => rw [haux] at hchk; simp at hchk
  | some res =>
    rcases res with ⟨endIdx, stEnd, evIdxEnd, ynEnd, ydEnd⟩
    rw [haux] at hchk; dsimp only at hchk
    simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨_, hevIdx⟩, hyn⟩, hyd⟩, hclsPQ⟩, hP, hQ⟩
    obtain ⟨extra, todoEnd, hevs_eq, hevIdx_eq, hydEnd, hinvEnd, hdoneEnd, hcover⟩ :=
      checkG2ChunkAux_sound hrows rows startPt.startIdx st0 (evList.take startPt.evIdx)
        (evList.drop startPt.evIdx) startPt.evIdx startPt.prevYn startPt.prevYd tinyC exC spC
        endIdx stEnd evIdxEnd ynEnd ydEnd hyd0 hinv0 hdone0 haux
    obtain ⟨htake, hdrop⟩ := list_take_drop_split evList extra todoEnd startPt.evIdx hevs_eq
    rw [← hevIdx_eq] at htake hdrop
    rw [htake, hdrop] at hinvEnd
    rw [htake] at hdoneEnd
    have hevIdx_le : evIdxEnd ≤ evList.length := by
      have hlen : extra.length + todoEnd.length = (evList.drop startPt.evIdx).length := by
        rw [← List.length_append, ← hevs_eq]
      rw [List.length_drop] at hlen
      omega
    subst hevIdx hyn hyd
    have happlyEnd : applyChunkPt endPt = some stEnd :=
      applyChunkPt_eq_of_extract stEnd endPt hinvEnd.1 hinvEnd.2.1 hclsPQ (Prod.ext hP hQ)
    refine ⟨stEnd, happlyEnd, hinvEnd, hevIdx_le, hydEnd, hdoneEnd, ?_⟩
    intro t ht_lo ht_hi hne
    exact hcover t ht_lo ht_hi (fun r hr => hne r (List.mem_of_mem_drop (List.mem_of_mem_take hr)))

/-- Interval coverage statement across `[startPt, endPt)` for composing sub-chunks. -/
def G2Span (E : Finset ℝ) (startPt endPt : ChunkPt) : Prop :=
  ∀ st0 : SweepState,
    applyChunkPt startPt = some st0 →
    SweepInv st0 (evList.take startPt.evIdx) (evList.drop startPt.evIdx) →
    startPt.evIdx ≤ evList.length →
    0 < startPt.prevYd →
    (∀ e ∈ evList.take startPt.evIdx, (e.bpn : ℝ) / e.bpd ≤ (startPt.prevYn : ℝ) / startPt.prevYd) →
    ∃ stEnd : SweepState,
      applyChunkPt endPt = some stEnd ∧
      SweepInv stEnd (evList.take endPt.evIdx) (evList.drop endPt.evIdx) ∧
      endPt.evIdx ≤ evList.length ∧
      0 < endPt.prevYd ∧
      (∀ e ∈ evList.take endPt.evIdx, (e.bpn : ℝ) / e.bpd ≤ (endPt.prevYn : ℝ) / endPt.prevYd) ∧
      (∀ t : ℝ, (startPt.prevYn : ℝ) / startPt.prevYd < t → t < (endPt.prevYn : ℝ) / endPt.prevYd →
        t ∉ E →
        ∃ rp : RowParams, RowValid tbl t rp ∧
          ∀ B : List Item, load B ≤ 1 → weightOf (wt tbl t rp) B ≤ (Rn : ℝ) / Rd)

theorem G2Span_of_chunkFast (hrows : checkAllRowsOK = true)
    (hevs : evList = evListData) (hinit : initSweepState = initSweepData)
    {E : Finset ℝ} (hduals : ∀ r ∈ dualsList, (r.yn : ℝ) / r.yd ∈ E)
    (startPt endPt : ChunkPt) (hchk : checkG2ChunkFast startPt endPt = true) :
    G2Span E startPt endPt := by
  intro st0 happly0 hinv0 hidx0 hyd0 hdone0
  have hchk' : checkG2Chunk startPt endPt = true := by
    rwa [← checkG2ChunkFast_eq hevs hinit startPt endPt]
  obtain ⟨stEnd, happlyEnd, hinvEnd, hidxEnd, hydEnd, hdoneEnd, hcov⟩ :=
    checkG2Chunk_sound hrows startPt endPt st0 happly0 hinv0 hidx0 hyd0 hdone0 hchk'
  refine ⟨stEnd, happlyEnd, hinvEnd, hidxEnd, hydEnd, hdoneEnd, fun t ht_lo ht_hi htE => ?_⟩
  exact hcov t ht_lo ht_hi (fun r hr heq => htE (heq ▸ hduals r hr))

theorem G2Span_trans {E : Finset ℝ} {a b c : ChunkPt}
    (hb : (b.prevYn : ℝ) / b.prevYd ∈ E)
    (hab : G2Span E a b) (hbc : G2Span E b c) : G2Span E a c := by
  intro st0 happly0 hinv0 hidx0 hyd0 hdone0
  obtain ⟨st1, happly1, hinv1, hidx1, hyd1, hdone1, hcov1⟩ :=
    hab st0 happly0 hinv0 hidx0 hyd0 hdone0
  obtain ⟨st2, happly2, hinv2, hidx2, hyd2, hdone2, hcov2⟩ :=
    hbc st1 happly1 hinv1 hidx1 hyd1 hdone1
  refine ⟨st2, happly2, hinv2, hidx2, hyd2, hdone2, fun t ht_lo ht_hi htE => ?_⟩
  have hne : t ≠ (b.prevYn : ℝ) / b.prevYd := fun h => htE (h ▸ hb)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hcov1 t ht_lo hlt htE
  · exact hcov2 t hgt ht_hi htE

end C94.Cert
