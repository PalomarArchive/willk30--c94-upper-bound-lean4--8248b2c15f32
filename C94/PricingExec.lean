module

public import C94.CertData
public import C94.CertDuals

/-!
# C94 — Zero-Mathlib executable G2 pricing checker (`C94.PricingExec`)

Separates the pure-`Init` executable knapsack/pricing checker and checkpoint helpers
from the Mathlib soundness proofs in `C94.PricingCert`, keeping kernel-checked
certificate modules free of Mathlib.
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

theorem scanBlockPlain_cons_eq_push (wLo wHi swLo swHi Dint : Nat)
    (hwHi : wHi ≤ SV) (hswLo : swLo = SV - wLo) (hswHi : swHi = SV - wHi)
    (c : ClassSt) (rest : List ClassSt) (bU : Nat) (aU : List (Nat × Nat × Nat)) :
    scanBlockPlain wLo wHi swLo swHi Dint (c :: rest) bU aU =
      let wUse := match Nat.ble c.P c.Q with | true => wHi | false => wLo
      let num := c.P * (SV - wUse) + c.Q * wUse
      let res := pushInt1 Dint c.bjn c.bjd num c.M bU aU
      scanBlockPlain wLo wHi swLo swHi Dint rest res.1 res.2 := by
  rcases c with ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩
  dsimp +zetaHave only [scanBlockPlain, pushInt1]
  have hnum : (match Nat.beq P Q with
      | true => P * SV
      | false => match Nat.ble P Q with | true => P * swHi + Q * wHi | false => P * swLo + Q * wLo) =
      P * (SV - match Nat.ble P Q with | true => wHi | false => wLo) +
      Q * (match Nat.ble P Q with | true => wHi | false => wLo) := by
    cases h1 : Nat.beq P Q
    · cases h2 : Nat.ble P Q
      · simp [hswLo]
      · simp [hswHi]
    · have heq : P = Q := Nat.eq_of_beq_eq_true h1
      have hle : Nat.ble P Q = true := Nat.ble_eq.mpr (heq ▸ Nat.le_refl P)
      rw [hle]; dsimp only
      rw [← heq, ← Nat.mul_add, Nat.sub_add_cancel hwHi]
  rw [hnum]
  cases Nat.ble ((P * (SV - match Nat.ble P Q with | true => wHi | false => wLo) +
      Q * (match Nat.ble P Q with | true => wHi | false => wLo)) * bjd) (M * (bU * bjd + Dint * bjn)) <;> rfl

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

def unitExNum (c : ClassSt) (wLo wHi swLo swHi : Nat) : Nat :=
  match Nat.beq c.P c.Q with
  | true => c.P * SV
  | false =>
    match Nat.ble c.P c.Q with
    | true => c.P * swHi + c.Q * wHi
    | false => c.P * swLo + c.Q * wLo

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
          let num := unitExNum c wLo wHi swLo swHi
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

def nextTinyF (idx : Nat) : List (Nat × Nat × Nat) → Nat × Nat × List (Nat × Nat × Nat)
  | (ti, fn', fd') :: tr => if Nat.beq ti idx then (fn', fd', tr) else (1, 1, (ti, fn', fd') :: tr)
  | [] => (1, 1, [])

theorem checkG2ChunkAux_cons (idx : Nat) (r : DualRow) (rest : List DualRow)
    (st : SweepState) (evs : List EvItem) (evIdx prevYn prevYd : Nat)
    (tinyC : List (Nat × Nat × Nat)) (exC : List (Nat × Bool))
    (spC : List (Nat × Bool × List (Nat × Nat × Nat))) :
    checkG2ChunkAux idx (r :: rest) st evs evIdx prevYn prevYd tinyC exC spC =
      (let (fn, fd, tinyC') := nextTinyF idx tinyC
      match consumeEvs r.xn r.xd st evs evIdx with
      | none => none
      | some (st', todo', evIdx') =>
        if checkBasicRow r prevYn prevYd fn fd todo' then
          let (exU, spU, ex1, sp1) := popHint idx false exC spC
          let (exG, spG, ex2, sp2) :=
            if Nat.beq r.k 904 then (false, none, ex1, sp1) else popHint idx true ex1 sp1
          if checkRowG2Core r st' fn fd exU spU exG spG then
            checkG2ChunkAux (idx + 1) rest st' todo' evIdx' r.yn r.yd tinyC' ex2 sp2
          else none
        else none) := by
  dsimp +zetaHave only [checkG2ChunkAux, nextTinyF]
  rcases tinyC with _ | ⟨⟨ti, fn', fd'⟩, tr⟩
  · cases hcons : consumeEvs r.xn r.xd st evs evIdx
    · rfl
    · simp only
      cases checkBasicRow r prevYn prevYd 1 1 _
      · rfl
      · simp only [↓reduceIte]
        cases Nat.beq r.k 904
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases checkRowG2Core r _ 1 1 _ _ _ _ <;> rfl
        · simp only [↓reduceIte]
          cases checkRowG2Core r _ 1 1 _ _ _ _ <;> rfl
  · cases hti : Nat.beq ti idx
    · simp only [hti, Bool.false_eq_true, ↓reduceIte]
      cases hcons : consumeEvs r.xn r.xd st evs evIdx
      · rfl
      · simp only
        cases checkBasicRow r prevYn prevYd 1 1 _
        · rfl
        · simp only [↓reduceIte]
          cases Nat.beq r.k 904
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases checkRowG2Core r _ 1 1 _ _ _ _ <;> rfl
          · simp only [↓reduceIte]
            cases checkRowG2Core r _ 1 1 _ _ _ _ <;> rfl
    · simp only [hti, ↓reduceIte]
      cases hcons : consumeEvs r.xn r.xd st evs evIdx
      · rfl
      · simp only
        cases checkBasicRow r prevYn prevYd fn' fd' _
        · rfl
        · simp only [↓reduceIte]
          cases Nat.beq r.k 904
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases checkRowG2Core r _ fn' fd' _ _ _ _ <;> rfl
          · simp only [↓reduceIte]
            cases checkRowG2Core r _ fn' fd' _ _ _ _ <;> rfl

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

theorem applyChunkPtFast_eq (hinit : initSweepState = initSweepData) (pt : ChunkPt) :
    applyChunkPtFast pt = applyChunkPt pt := by
  unfold applyChunkPtFast applyChunkPt
  rw [← hinit]

/-! ## Sliced chunk execution & pure-`Init` equivalence lemmas -/

def skipRows : List DualRow → SweepState → List EvItem → Nat → Nat → Nat →
    Option (SweepState × List EvItem × Nat × Nat × Nat)
  | [], st, todo, ei, yn, yd => some (st, todo, ei, yn, yd)
  | r :: rs, st, todo, ei, _, _ =>
    match consumeEvs r.xn r.xd st todo ei with
    | none => none
    | some (st1, todo1, ei1) => skipRows rs st1 todo1 ei1 r.yn r.yd

theorem skipRows_append :
    ∀ (r1 r2 : List DualRow) (st : SweepState) (evs : List EvItem) (ei yn yd : Nat),
      skipRows (r1 ++ r2) st evs ei yn yd =
        (skipRows r1 st evs ei yn yd).bind
          (fun s => skipRows r2 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
  | [], _r2, _st, _evs, _ei, _yn, _yd => rfl
  | r :: rs, r2, st, evs, ei, _, _ => by
    simp only [List.cons_append, skipRows]
    cases hcons : consumeEvs r.xn r.xd st evs ei with
    | none => rfl
    | some s1 => exact skipRows_append rs r2 s1.1 s1.2.1 s1.2.2 r.yn r.yd

theorem skipRows_last_mem :
    ∀ (r1 : List DualRow), r1 ≠ [] →
      ∀ (st : SweepState) (evs : List EvItem) (ei yn yd : Nat)
        (stEnd : SweepState) (evsEnd : List EvItem) (eiEnd ynEnd ydEnd : Nat),
        skipRows r1 st evs ei yn yd = some (stEnd, evsEnd, eiEnd, ynEnd, ydEnd) →
        ∃ r ∈ r1, ynEnd = r.yn ∧ ydEnd = r.yd
  | [], hne, _, _, _, _, _, _, _, _, _, _, _ => False.elim (hne rfl)
  | r :: rs, _, st, evs, ei, _, _, stEnd, evsEnd, eiEnd, ynEnd, ydEnd, h => by
    dsimp only [skipRows] at h
    cases hcons : consumeEvs r.xn r.xd st evs ei with
    | none => rw [hcons] at h; contradiction
    | some s1 =>
      rw [hcons] at h
      cases rs with
      | nil =>
        simp only [skipRows, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨r, List.mem_cons_self, h.2.2.2.1.symm, h.2.2.2.2.symm⟩
      | cons r2 rs2 =>
        obtain ⟨rm, hmem, hyn, hyd⟩ :=
          skipRows_last_mem (r2 :: rs2) (List.cons_ne_nil _ _) s1.1 s1.2.1 s1.2.2 r.yn r.yd
            stEnd evsEnd eiEnd ynEnd ydEnd h
        exact ⟨rm, List.mem_cons_of_mem _ hmem, hyn, hyd⟩

theorem consumeEvs_drop (xn xd : Nat) (evs : List EvItem) :
    ∀ (l : List EvItem) (ei : Nat) (st st' : SweepState) (todo' : List EvItem) (ei' : Nat),
      l = evs.drop ei → consumeEvs xn xd st l ei = some (st', todo', ei') → todo' = evs.drop ei'
  | [], _ei, st, st', todo', ei', hl, h => by
    simp only [consumeEvs, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    exact hl
  | ev :: rest, ei, st, st', todo', ei', hl, h => by
    dsimp only [consumeEvs] at h
    cases hle : Nat.ble (ev.bpn * xd) (xn * ev.bpd) with
    | false =>
      rw [hle] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩
      exact hl
    | true =>
      rw [hle] at h
      dsimp only at h
      cases happ : applyEv st ev with
      | none => rw [happ] at h; contradiction
      | some st1 =>
        rw [happ] at h
        have hrest : rest = evs.drop (ei + 1) := by
          have hd := congrArg (List.drop 1) hl
          rw [List.drop_drop] at hd
          exact hd
        exact consumeEvs_drop xn xd evs rest (ei + 1) st1 st' todo' ei' hrest h

theorem skipRows_drop (evs : List EvItem) :
    ∀ (rows : List DualRow) (st : SweepState) (ei yn yd : Nat)
      (st' : SweepState) (todo' : List EvItem) (ei' yn' yd' : Nat),
      skipRows rows st (evs.drop ei) ei yn yd = some (st', todo', ei', yn', yd') →
      todo' = evs.drop ei'
  | [], _st, _ei, _yn, _yd, _st', _todo', _ei', _yn', _yd', h => by
    simp only [skipRows, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl, _⟩
    rfl
  | r :: rs, st, ei, _yn, _yd, st', todo', ei', yn', yd', h => by
    dsimp only [skipRows] at h
    cases hcons : consumeEvs r.xn r.xd st (evs.drop ei) ei with
    | none => rw [hcons] at h; contradiction
    | some s1 =>
      rw [hcons] at h
      dsimp only at h
      have htodo1 := consumeEvs_drop r.xn r.xd evs (evs.drop ei) ei st s1.1 s1.2.1 s1.2.2 rfl hcons
      rw [htodo1] at h
      exact skipRows_drop evs rs s1.1 s1.2.2 r.yn r.yd st' todo' ei' yn' yd' h

theorem checkG2ChunkAux_eq_skipRows :
    ∀ (idx : Nat) (rows : List DualRow) (st : SweepState) (evs : List EvItem) (ei yn yd : Nat)
      (tinyC : List (Nat × Nat × Nat)) (exC : List (Nat × Bool))
      (spC : List (Nat × Bool × List (Nat × Nat × Nat)))
      (endIdx : Nat) (stEnd : SweepState) (eiEnd ynEnd ydEnd : Nat),
      checkG2ChunkAux idx rows st evs ei yn yd tinyC exC spC =
        some (endIdx, stEnd, eiEnd, ynEnd, ydEnd) →
      ∃ todoEnd,
        skipRows rows st evs ei yn yd = some (stEnd, todoEnd, eiEnd, ynEnd, ydEnd) ∧
        endIdx = idx + rows.length
  | idx, [], st, evs, ei, yn, yd, _tinyC, _exC, _spC, endIdx, stEnd, eiEnd, ynEnd, ydEnd, h => by
    simp only [checkG2ChunkAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨evs, rfl, by simp⟩
  | idx, r :: rest, st, evs, ei, yn, yd, tinyC, exC, spC, endIdx, stEnd, eiEnd, ynEnd, ydEnd, h => by
    dsimp only [checkG2ChunkAux, skipRows] at h ⊢
    let fn_fd_tc :=
      match tinyC with
      | (ti, fn', fd') :: tr => match Nat.beq ti idx with | true => (fn', fd', tr) | false => (1, 1, tinyC)
      | [] => (1, 1, [])
    cases hcons : consumeEvs r.xn r.xd st evs ei with
    | none => rw [hcons] at h; contradiction
    | some s1 =>
      rw [hcons] at h
      dsimp only at h
      cases hbas : checkBasicRow r yn yd fn_fd_tc.1 fn_fd_tc.2.1 s1.2.1 with
      | false => rw [hbas] at h; contradiction
      | true =>
        rw [hbas] at h
        dsimp only at h
        let phU := popHint idx false exC spC
        let phG :=
          match Nat.beq r.k 904 with
          | true => (false, none, phU.2.2.1, phU.2.2.2)
          | false => popHint idx true phU.2.2.1 phU.2.2.2
        cases hcore : checkRowG2Core r s1.1 fn_fd_tc.1 fn_fd_tc.2.1 phU.1 phU.2.1 phG.1 phG.2.1 with
        | false => rw [hcore] at h; contradiction
        | true =>
          rw [hcore] at h
          dsimp only at h
          obtain ⟨todoEnd, hskip, hend⟩ :=
            checkG2ChunkAux_eq_skipRows (idx + 1) rest s1.1 s1.2.1 s1.2.2 r.yn r.yd
              fn_fd_tc.2.2 phG.2.2.1 phG.2.2.2 endIdx stEnd eiEnd ynEnd ydEnd h
          exact ⟨todoEnd, hskip, by rw [hend, List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length]⟩

def checkG2Slice (basePt : ChunkPt) (off count : Nat) : Bool :=
  match applyChunkPtFast basePt with
  | none => false
  | some st0 =>
    let pre := (dualsList.drop basePt.startIdx).take off
    match skipRows pre st0 (evListData.drop basePt.evIdx) basePt.evIdx basePt.prevYn basePt.prevYd with
    | none => false
    | some (st1, todo1, ei1, yn1, yd1) =>
      let idx1 := basePt.startIdx + off
      let rows := (dualsList.drop idx1).take count
      let tinyC := tinyFList.dropWhile (fun t => Nat.blt t.1 idx1)
      let exC := exactCalls.dropWhile (fun t => Nat.blt t.1 idx1)
      let spC := splitHintsList.dropWhile (fun t => Nat.blt t.1 idx1)
      (checkG2ChunkAux idx1 rows st1 todo1 ei1 yn1 yd1 tinyC exC spC).isSome

def checkG2EndPt (basePt endPt : ChunkPt) : Bool :=
  match applyChunkPtFast basePt with
  | none => false
  | some st0 =>
    let rows := (dualsList.drop basePt.startIdx).take (endPt.startIdx - basePt.startIdx)
    match skipRows rows st0 (evListData.drop basePt.evIdx) basePt.evIdx basePt.prevYn basePt.prevYd with
    | none => false
    | some (stEnd, _, eiEnd, ynEnd, ydEnd) =>
      Nat.beq (basePt.startIdx + rows.length) endPt.startIdx &&
      Nat.beq eiEnd endPt.evIdx &&
      Nat.beq ynEnd endPt.prevYn &&
      Nat.beq ydEnd endPt.prevYd &&
      (extractClsPQ stEnd.blocks == endPt.clsPQ) &&
      (stEnd.tiny.P == endPt.tinyPQ.1 && stEnd.tiny.Q == endPt.tinyPQ.2)

/-! ## Incremental BnB slicing & single-row split factorization -/

def bnbGoIntTake (rn rd bRem : Nat) : Nat → List (Nat × Nat × Nat) → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | k + 1, (sn, sd, v) :: rest =>
    let rnSd := rn * sd
    let snRd := sn * rd
    match Nat.ble (rnSd * v) (bRem * snRd) with
    | true => true
    | false =>
      match Nat.ble rnSd snRd with
      | true => bnbGoIntTake rn rd bRem k rest
      | false =>
        let rdSd := rd * sd
        let cmax := (rnSd - 1) / snRd
        match Nat.beq cmax 1 with
        | true =>
          Nat.ble v bRem &&
          bnbGoInt rest (rnSd - snRd) rdSd (bRem - v) &&
          bnbGoIntTake rn rd bRem k rest
        | false =>
          bnbLoop (fun c =>
            let cv := c * v
            Nat.ble cv bRem && bnbGoInt rest (rnSd - c * snRd) rdSd (bRem - cv)) cmax &&
          bnbGoIntTake rn rd bRem k rest

theorem bnbGoInt_split (rn rd bRem : Nat) :
    ∀ (k : Nat) (entries : List (Nat × Nat × Nat)),
      bnbGoIntTake rn rd bRem k entries = true →
      bnbGoInt (entries.drop k) rn rd bRem = true →
      bnbGoInt entries rn rd bRem = true
  | 0, _entries, _, hdrop => hdrop
  | _ + 1, [], _, _ => rfl
  | k + 1, (sn, sd, v) :: rest, htake, hdrop => by
    dsimp only [bnbGoIntTake] at htake
    rw [List.drop_succ_cons] at hdrop
    dsimp only [bnbGoInt]
    cases h1 : Nat.ble (rn * sd * v) (bRem * (sn * rd)) with
    | true => dsimp only
    | false =>
      rw [h1] at htake
      dsimp only at htake ⊢
      cases h2 : Nat.ble (rn * sd) (sn * rd) with
      | true =>
        rw [h2] at htake
        dsimp only at htake ⊢
        exact bnbGoInt_split rn rd bRem k rest htake hdrop
      | false =>
        rw [h2] at htake
        dsimp only at htake ⊢
        cases h3 : Nat.beq ((rn * sd - 1) / (sn * rd)) 1 with
        | true =>
          rw [h3] at htake
          dsimp only at htake ⊢
          simp only [Bool.and_eq_true] at htake ⊢
          exact ⟨htake.1, bnbGoInt_split rn rd bRem k rest htake.2 hdrop⟩
        | false =>
          rw [h3] at htake
          dsimp only at htake ⊢
          simp only [Bool.and_eq_true] at htake ⊢
          exact ⟨htake.1, bnbGoInt_split rn rd bRem k rest htake.2 hdrop⟩

theorem bnbGoInt_drop_split (rn rd bRem a k : Nat) (entries : List (Nat × Nat × Nat))
    (htake : bnbGoIntTake rn rd bRem k (entries.drop a) = true)
    (hdrop : bnbGoInt (entries.drop (a + k)) rn rd bRem = true) :
    bnbGoInt (entries.drop a) rn rd bRem = true :=
  bnbGoInt_split rn rd bRem k (entries.drop a) htake (by rw [List.drop_drop]; exact hdrop)

def filtHintTail (tail : List (Nat × Nat × Nat)) (h : Nat × Nat × Nat) : List (Nat × Nat × Nat) :=
  tail.filter (fun (sn, sd, _) => Nat.blt (sn * h.2.1) (h.1 * sd))

def checkSplitHint (tail : List (Nat × Nat × Nat)) (h : Nat × Nat × Nat) : Bool :=
  Nat.blt 0 h.2.1 && bnbGoInt (filtHintTail tail h) h.1 h.2.1 h.2.2

theorem checkSplitHint_of_filt_eq {t1 t2 : List (Nat × Nat × Nat)} {h1 h2 : Nat × Nat × Nat}
    (h1e : h1 = h2) (hf : (filtHintTail t1 h1 == filtHintTail t2 h2) = true)
    (hok : checkSplitHint t1 h1 = true) : checkSplitHint t2 h2 = true := by
  subst h1e
  have heq : filtHintTail t1 h1 = filtHintTail t2 h1 := eq_of_beq hf
  simpa only [checkSplitHint, ← heq] using hok

def solveIntTail (entsRaw : List (Nat × Nat × Nat)) (capN capD : Nat) : List (Nat × Nat × Nat) :=
  (fastSort rateIntLe 9 entsRaw).filter (fun e => !(isHeadEntry capN capD e))

def splitTailCheckBase (entries : List (Nat × Nat × Nat)) (capN capD bud : Nat)
    (hints : List (Nat × Nat × Nat)) : Bool :=
  let head := entries.filter (isHeadEntry capN capD)
  let tail := entries.filter (fun e => !(isHeadEntry capN capD e))
  remComboOK tail hints capN capD bud &&
  splitCombosOK tail hints capN capD bud head

def solveIntListBase (entsRaw : List (Nat × Nat × Nat)) (capN capD budInt : Nat)
    (hints : List (Nat × Nat × Nat)) : Bool :=
  match entsRaw with
  | [] => true
  | _ =>
    match allLpOK capN capD budInt entsRaw with
    | true => true
    | false =>
      let ents := fastSort rateIntLe 9 entsRaw
      checkDescInt ents && splitTailCheckBase ents capN capD budInt hints

theorem solveIntList_of_base (entsRaw : List (Nat × Nat × Nat)) (capN capD budInt : Nat)
    (hints : List (Nat × Nat × Nat))
    (hbase : solveIntListBase entsRaw capN capD budInt hints = true)
    (hhints : hints.all (checkSplitHint (solveIntTail entsRaw capN capD)) = true) :
    solveIntList entsRaw capN capD budInt (some hints) = true := by
  cases entsRaw with
  | nil => rfl
  | cons a rest =>
    dsimp only [solveIntListBase] at hbase
    dsimp only [solveIntList]
    cases hlp : allLpOK capN capD budInt (a :: rest) with
    | true => rfl
    | false =>
      rw [hlp] at hbase
      dsimp only at hbase ⊢
      simp only [splitTailCheckBase, Bool.and_eq_true] at hbase
      simp only [splitTailCheck, Bool.and_eq_true]
      refine ⟨hbase.1, ⟨?_, hbase.2.1⟩, hbase.2.2⟩
      unfold solveIntTail checkSplitHint filtHintTail at hhints
      exact hhints

structure RowSplitState where
  r : DualRow
  st' : SweepState
  evIdx' : Nat
  hintsU : List (Nat × Nat × Nat)
  hintsG : List (Nat × Nat × Nat)
  unitEnts : List (Nat × Nat × Nat)
  gapEnts : List (Nat × Nat × Nat)
  Dint : Nat
  k904OK : Bool
  seenK : Bool
  seenAnc : Bool

def rowSplitStateFrom (r : DualRow) (st' : SweepState) (evIdx' fn fd : Nat)
    (hintsU hintsG : List (Nat × Nat × Nat)) : RowSplitState :=
  let tnRaw := fn * (st'.tiny.P * (r.wd - r.wn) + st'.tiny.Q * r.wn) * Bd
  let tdRaw := fd * st'.tiny.M * r.wd * Bn
  let Dint := (SV * tnRaw + tdRaw - 1) / tdRaw
  let wLo := (SV * r.wn) / r.wd
  let wHi := (SV * r.wn + r.wd - 1) / r.wd
  let swLo := SV - wLo
  let swHi := SV - wHi
  let sc := scanBlocksOpt r wLo wHi swLo swHi Dint st'.blocks 0 [] 0 [] false (Nat.beq r.anc 0)
  { r := r, st' := st', evIdx' := evIdx',
    hintsU := hintsU, hintsG := hintsG,
    unitEnts := sc.2.2.1, gapEnts := sc.2.2.2,
    Dint := Dint, k904OK := true, seenK := sc.1, seenAnc := sc.2.1 }

def singleRowPrepAbs (pt : ChunkPt)
    (appRes : Option SweepState) (rows : List DualRow) (evs : List EvItem)
    (tinyC : List (Nat × Nat × Nat)) (exC : List (Nat × Bool))
    (spC : List (Nat × Bool × List (Nat × Nat × Nat))) : Option RowSplitState :=
  match appRes with
  | none => none
  | some st0 =>
    match rows with
    | [] => none
    | r :: _ =>
      let idx := pt.startIdx
      let fn_fd_tc :=
        match tinyC with
        | (ti, fn', fd') :: tr => match Nat.beq ti idx with | true => (fn', fd', tr) | false => (1, 1, tinyC)
        | [] => (1, 1, [])
      match consumeEvs r.xn r.xd st0 evs pt.evIdx with
      | none => none
      | some s1 =>
        match checkBasicRow r pt.prevYn pt.prevYd fn_fd_tc.1 fn_fd_tc.2.1 s1.2.1 with
        | false => none
        | true =>
          let phU := popHint idx false exC spC
          let phG :=
            match Nat.beq r.k 904 with | true => (false, none, phU.2.2.1, phU.2.2.2) | false => popHint idx true phU.2.2.1 phU.2.2.2
          match !phU.1 && !phG.1 && !(Nat.beq r.k 904) with
          | false => none
          | true =>
            match phU.2.1, phG.2.1 with
            | some hintsU, some hintsG =>
              some (rowSplitStateFrom r s1.1 s1.2.2 fn_fd_tc.1 fn_fd_tc.2.1 hintsU hintsG)
            | _, _ => none

def singleRowPrep (pt : ChunkPt) : Option RowSplitState :=
  singleRowPrepAbs pt
    (applyChunkPtFast pt)
    (dualsList.drop pt.startIdx)
    (evListData.drop pt.evIdx)
    (tinyFList.dropWhile (fun t => Nat.blt t.1 pt.startIdx))
    (exactCalls.dropWhile (fun t => Nat.blt t.1 pt.startIdx))
    (splitHintsList.dropWhile (fun t => Nat.blt t.1 pt.startIdx))

def rowSplitDataAbs (prepRes : Option RowSplitState) :
    Option (List (Nat × Nat × Nat) × List (Nat × Nat × Nat) × List (Nat × Nat × Nat) × List (Nat × Nat × Nat)) :=
  match prepRes with
  | none => none
  | some s => some (solveIntTail s.unitEnts 1 1, s.hintsU, solveIntTail s.gapEnts s.r.yn s.r.yd, s.hintsG)

def rowSplitData (pt : ChunkPt) :
    Option (List (Nat × Nat × Nat) × List (Nat × Nat × Nat) × List (Nat × Nat × Nat) × List (Nat × Nat × Nat)) :=
  rowSplitDataAbs (singleRowPrep pt)

def checkSingleRowSplitBaseAbs (pt endPt : ChunkPt) (prepRes : Option RowSplitState) : Bool :=
  match Nat.beq endPt.startIdx (pt.startIdx + 1) with
  | false => false
  | true =>
    match prepRes with
    | none => false
    | some s =>
      let r := s.r
      let Dint := s.Dint
      let budU := (Rn * SV - Dint * Rd) / Rd
      let budG := (Rn * r.yd * SV - (r.yd * SV + r.yn * Dint) * Rd) / (Rd * r.yd)
      s.k904OK &&
      Nat.ble (Dint * Rd) (Rn * SV) &&
      Nat.ble ((r.yd * SV + r.yn * Dint) * Rd) (Rn * r.yd * SV) &&
      s.seenK && s.seenAnc &&
      solveIntListBase s.unitEnts 1 1 budU s.hintsU &&
      solveIntListBase s.gapEnts r.yn r.yd budG s.hintsG &&
      Nat.beq (pt.startIdx + 1) endPt.startIdx &&
      Nat.beq s.evIdx' endPt.evIdx &&
      Nat.beq r.yn endPt.prevYn &&
      Nat.beq r.yd endPt.prevYd &&
      (extractClsPQ s.st'.blocks == endPt.clsPQ) &&
      (s.st'.tiny.P == endPt.tinyPQ.1 && s.st'.tiny.Q == endPt.tinyPQ.2)

def checkSingleRowSplitBase (pt endPt : ChunkPt) : Bool :=
  checkSingleRowSplitBaseAbs pt endPt (singleRowPrep pt)

private theorem bool_chain6_true (a b c d e f : Bool)
    (ha : a = true) (hb : b = true) (hc : c = true)
    (hd : d = true) (he : e = true) (hf : f = true) :
    (((true && a) && b) && ((c && d) && (e && (false || f)))) = true := by
  subst ha hb hc hd he hf; rfl

private theorem checkRowG2Core_of_splitState (r : DualRow) (st' : SweepState) (evIdx' fn fd : Nat)
    (hintsU hintsG : List (Nat × Nat × Nat)) (hk904 : Nat.beq r.k 904 = false)
    (hd1 : Nat.ble ((rowSplitStateFrom r st' evIdx' fn fd hintsU hintsG).Dint * Rd) (Rn * SV) = true)
    (hd2 : Nat.ble ((r.yd * SV + r.yn * (rowSplitStateFrom r st' evIdx' fn fd hintsU hintsG).Dint) * Rd) (Rn * r.yd * SV) = true)
    (hsk : (rowSplitStateFrom r st' evIdx' fn fd hintsU hintsG).seenK = true)
    (hsa : (rowSplitStateFrom r st' evIdx' fn fd hintsU hintsG).seenAnc = true)
    (hbsU : solveIntListBase (rowSplitStateFrom r st' evIdx' fn fd hintsU hintsG).unitEnts 1 1
      ((Rn * SV - (rowSplitStateFrom r st' evIdx' fn fd hintsU hintsG).Dint * Rd) / Rd) hintsU = true)
    (hbsG : solveIntListBase (rowSplitStateFrom r st' evIdx' fn fd hintsU hintsG).gapEnts r.yn r.yd
      ((Rn * r.yd * SV - (r.yd * SV + r.yn * (rowSplitStateFrom r st' evIdx' fn fd hintsU hintsG).Dint) * Rd) / (Rd * r.yd)) hintsG = true)
    (hu : hintsU.all (checkSplitHint (solveIntTail (rowSplitStateFrom r st' evIdx' fn fd hintsU hintsG).unitEnts 1 1)) = true)
    (hg : hintsG.all (checkSplitHint (solveIntTail (rowSplitStateFrom r st' evIdx' fn fd hintsU hintsG).gapEnts r.yn r.yd)) = true) :
    checkRowG2Core r st' fn fd false (some hintsU) false (some hintsG) = true := by
  have hsu := solveIntList_of_base _ 1 1 _ hintsU hbsU hu
  have hsg := solveIntList_of_base _ r.yn r.yd _ hintsG hbsG hg
  unfold checkRowG2Core
  rw [hk904, Bool.false_or]
  exact bool_chain6_true _ _ _ _ _ _ hd1 hd2 hsk hsa hsu hsg

def checkG2ChunkFastAbs (startPt endPt : ChunkPt)
    (appRes : Option SweepState) (rowsAll : List DualRow) (evs : List EvItem)
    (tinyC : List (Nat × Nat × Nat)) (exC : List (Nat × Bool))
    (spC : List (Nat × Bool × List (Nat × Nat × Nat))) : Bool :=
  match appRes with
  | none => false
  | some st0 =>
    let rows := rowsAll.take (endPt.startIdx - startPt.startIdx)
    match checkG2ChunkAux startPt.startIdx rows st0 evs startPt.evIdx
        startPt.prevYn startPt.prevYd tinyC exC spC with
    | none => false
    | some (endIdx, stEnd, evIdxEnd, ynEnd, ydEnd) =>
      Nat.beq endIdx endPt.startIdx &&
      Nat.beq evIdxEnd endPt.evIdx &&
      Nat.beq ynEnd endPt.prevYn &&
      Nat.beq ydEnd endPt.prevYd &&
      (extractClsPQ stEnd.blocks == endPt.clsPQ) &&
      (stEnd.tiny.P == endPt.tinyPQ.1 && stEnd.tiny.Q == endPt.tinyPQ.2)

private theorem checkG2ChunkFast_of_splitParts_abs (pt endPt : ChunkPt)
    (appRes : Option SweepState) (rowsAll : List DualRow) (evs : List EvItem)
    (tinyC : List (Nat × Nat × Nat)) (exC : List (Nat × Bool))
    (spC : List (Nat × Bool × List (Nat × Nat × Nat)))
    {tailU hintsU tailG hintsG : List (Nat × Nat × Nat)}
    (hbase : checkSingleRowSplitBaseAbs pt endPt (singleRowPrepAbs pt appRes rowsAll evs tinyC exC spC) = true)
    (hsd : rowSplitDataAbs (singleRowPrepAbs pt appRes rowsAll evs tinyC exC spC) = some (tailU, hintsU, tailG, hintsG))
    (hu : hintsU.all (checkSplitHint tailU) = true)
    (hg : hintsG.all (checkSplitHint tailG) = true) :
    checkG2ChunkFastAbs pt endPt appRes rowsAll evs tinyC exC spC = true := by
  unfold checkSingleRowSplitBaseAbs at hbase
  cases hdiff : Nat.beq endPt.startIdx (pt.startIdx + 1) with
  | false => rw [hdiff] at hbase; contradiction
  | true =>
    rw [hdiff] at hbase; dsimp only at hbase
    have hsub1 : endPt.startIdx - pt.startIdx = 1 := by
      have h := Nat.eq_of_beq_eq_true hdiff
      rw [h, Nat.add_sub_cancel_left]
    unfold singleRowPrepAbs at hbase hsd
    cases appRes with
    | none => contradiction
    | some st0 =>
      cases rowsAll with
      | nil => contradiction
      | cons r rest =>
        dsimp only at hbase hsd
        let fn_fd_tc :=
          match tinyC with
          | (ti, fn', fd') :: tr =>
            match Nat.beq ti pt.startIdx with | true => (fn', fd', tr) | false => (1, 1, tinyC)
          | [] => (1, 1, [])
        cases hcons : consumeEvs r.xn r.xd st0 evs pt.evIdx with
        | none => rw [hcons] at hbase; contradiction
        | some s1 =>
          rw [hcons] at hbase hsd; dsimp only at hbase hsd
          cases hbas : checkBasicRow r pt.prevYn pt.prevYd fn_fd_tc.1 fn_fd_tc.2.1 s1.2.1 with
          | false => rw [hbas] at hbase; contradiction
          | true =>
            rw [hbas] at hbase hsd; dsimp only at hbase hsd
            let phU := popHint pt.startIdx false exC spC
            let phG :=
              match Nat.beq r.k 904 with
              | true => (false, none, phU.2.2.1, phU.2.2.2)
              | false => popHint pt.startIdx true phU.2.2.1 phU.2.2.2
            cases hflags : (!phU.1 && !phG.1 && !(Nat.beq r.k 904)) with
            | false => rw [hflags] at hbase; contradiction
            | true =>
              rw [hflags] at hbase hsd; dsimp only at hbase hsd
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hflags
              rcases hflags with ⟨⟨hexU, hexG⟩, hk904⟩
              cases hspU : phU.2.1 with
              | none => rw [hspU] at hbase; contradiction
              | some huL =>
                rw [hspU] at hbase hsd
                cases hspG : phG.2.1 with
                | none => rw [hspG] at hbase; contradiction
                | some hgL =>
                  rw [hspG] at hbase hsd; dsimp only at hbase hsd
                  unfold rowSplitDataAbs at hsd
                  simp only [Option.some.injEq, Prod.mk.injEq] at hsd
                  rcases hsd with ⟨htailU, hhu, htailG, hhg⟩
                  subst htailU hhu htailG hhg
                  simp only [Bool.and_eq_true] at hbase
                  rcases hbase with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hd1⟩, hd2⟩, hsk⟩, hsa⟩, hbsU⟩, hbsG⟩, he1⟩, he2⟩, he3⟩, he4⟩, he5⟩, he6⟩
                  have hcore : checkRowG2Core r s1.1 fn_fd_tc.1 fn_fd_tc.2.1 false (some huL) false (some hgL) = true :=
                    checkRowG2Core_of_splitState r s1.1 s1.2.2 fn_fd_tc.1 fn_fd_tc.2.1 huL hgL hk904
                      hd1 hd2 hsk hsa hbsU hbsG hu hg
                  unfold checkG2ChunkFastAbs
                  rw [hsub1]; dsimp only [List.take]
                  unfold checkG2ChunkAux
                  rw [hcons]; dsimp only
                  rw [hbas]; dsimp only
                  rw [hexU, hexG, hspU, hspG]
                  rw [hcore]; dsimp only
                  unfold checkG2ChunkAux; dsimp only
                  simp only [Bool.and_eq_true]
                  exact ⟨⟨⟨⟨⟨he1, he2⟩, he3⟩, he4⟩, he5⟩, he6⟩

theorem checkG2ChunkFast_of_splitParts (pt endPt : ChunkPt)
    {tailU hintsU tailG hintsG : List (Nat × Nat × Nat)}
    (hbase : checkSingleRowSplitBase pt endPt = true)
    (hsd : rowSplitData pt = some (tailU, hintsU, tailG, hintsG))
    (hu : hintsU.all (checkSplitHint tailU) = true)
    (hg : hintsG.all (checkSplitHint tailG) = true) :
    checkG2ChunkFast pt endPt = true :=
  checkG2ChunkFast_of_splitParts_abs pt endPt
    (applyChunkPtFast pt)
    (dualsList.drop pt.startIdx)
    (evListData.drop pt.evIdx)
    (tinyFList.dropWhile (fun t => Nat.blt t.1 pt.startIdx))
    (exactCalls.dropWhile (fun t => Nat.blt t.1 pt.startIdx))
    (splitHintsList.dropWhile (fun t => Nat.blt t.1 pt.startIdx))
    hbase hsd hu hg

end C94.Cert
