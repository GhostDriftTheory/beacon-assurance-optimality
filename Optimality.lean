/- Copyright © 2026 AI Assurance, Inc. All rights reserved. See NOTICE. -/
import AssuranceEconomics
import Lean

namespace AssuranceAssetOptimality
open AssuranceEconomics AssetLifecycle

/-! Exact finite deterministic planning; the tree can encode the unfolding of a
state/time DAG. A dead branch is infeasible, not zero cost. -/
inductive Tree where
  | done
  | dead
  | step (cost : Nat) (rest : Tree)
  | choice (left right : Tree)

def minimum : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)

def costs : Tree → List Nat
  | .done => [0]
  | .dead => []
  | .step n rest => (costs rest).map (n + ·)
  | .choice l r => costs l ++ costs r

def value : Tree → Option Nat
  | .done => some 0
  | .dead => none
  | .step n rest => (value rest).map (n + ·)
  | .choice l r => minimum (value l) (value r)

def Optimal (t : Tree) : Prop :=
  match value t with
  | none => costs t = []
  | some n => n ∈ costs t ∧ ∀ m ∈ costs t, n ≤ m

theorem optimal (t : Tree) : Optimal t := by
  induction t with
  | done => simp [Optimal, value, costs]
  | dead => simp [Optimal, value, costs]
  | step n rest ih =>
    unfold Optimal at *
    cases h : value rest with
    | none => simp [h] at ih; simp [value, h, costs, ih]
    | some k =>
      simp [h] at ih
      simp only [value, h, Option.map_some, costs, List.mem_map]
      refine ⟨⟨k, ih.1, rfl⟩, ?_⟩
      rintro m ⟨a, ha, rfl⟩
      exact Nat.add_le_add_left (ih.2 a ha) n
  | choice l r hl hr =>
    unfold Optimal at *
    cases hL : value l with
    | none =>
      simp [hL] at hl
      cases hR : value r with
      | none => simp [hR] at hr; simp [value,hL,hR,minimum,costs,hl,hr]
      | some b =>
        simp [hR] at hr
        simpa [value,hL,hR,minimum,costs,hl] using hr
    | some a =>
      simp [hL] at hl
      cases hR : value r with
      | none =>
        simp [hR] at hr
        simpa [value,hL,hR,minimum,costs,hr] using hl
      | some b =>
        simp [hR] at hr
        simp only [value,hL,hR,minimum,costs,List.mem_append]
        refine ⟨?_, ?_⟩
        · by_cases h : a ≤ b
          · exact Or.inl (by simpa [Nat.min_eq_left h] using hl.1)
          · exact Or.inr (by simpa [Nat.min_eq_right (by omega : b ≤ a)] using hr.1)
        · intro m hm
          rcases hm with hm | hm
          · exact Nat.le_trans (Nat.min_le_left _ _) (hl.2 m hm)
          · exact Nat.le_trans (Nat.min_le_right _ _) (hr.2 m hm)

theorem optimal_attained {t : Tree} {n : Nat} (h : value t = some n) :
    n ∈ costs t ∧ ∀ m ∈ costs t, n ≤ m := by
  have p := optimal t
  simpa [Optimal, h] using p

theorem no_false_feasible {t : Tree} : value t = none ↔ costs t = [] := by
  constructor
  · intro h
    have p := optimal t
    simpa [Optimal, h] using p
  · intro h
    cases e : value t with
    | none => rfl
    | some n =>
      have z := (optimal_attained e).1
      simp [h] at z

/-- If another method has all the same feasible costs, branding cannot affect its
optimal value. A restriction to fewer paths can only worsen the optimum. -/
theorem capability_equal {a b : Tree} (h : ∀ n, n ∈ costs a ↔ n ∈ costs b) :
    value a = value b := by
  cases ha : value a <;> cases hb : value b
  · rfl
  · rename_i n
    have z := (h n).mpr (optimal_attained hb).1
    simp [(no_false_feasible.mp ha)] at z
  · rename_i n
    have z := (h n).mp (optimal_attained ha).1
    simp [(no_false_feasible.mp hb)] at z
  · rename_i n m
    have hn := optimal_attained ha
    have hm := optimal_attained hb
    have x := hn.2 m ((h m).mpr hm.1)
    have y := hm.2 n ((h n).mp hn.1)
    congr
    omega

theorem capability_superset {a b : Tree} {n m : Nat}
    (h : ∀ k, k ∈ costs b → k ∈ costs a)
    (ha : value a = some n) (hb : value b = some m) : n ≤ m :=
  (optimal_attained ha).2 m (h m (optimal_attained hb).1)

/-! Qualification key is an abstract exact identity tuple, not a claim about
hash collision resistance, authenticity, or current evidence. -/
structure ReceiptKey where
  recipient : Nat
  verifierVersion : Nat
  criterionVersion : Nat
  modelVersion : Nat
  acceptedScope : Nat
  assetVersion : Nat
  deriving DecidableEq

theorem receipt_isolation {a b : ReceiptKey} (h : a = b) :
    a.recipient = b.recipient ∧ a.verifierVersion = b.verifierVersion ∧
    a.criterionVersion = b.criterionVersion ∧ a.modelVersion = b.modelVersion ∧
    a.acceptedScope = b.acceptedScope ∧ a.assetVersion = b.assetVersion := by
  subst b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem recipient_change_invalid {a b : ReceiptKey} (h : a.recipient ≠ b.recipient) :
    a ≠ b := fun he => h (receipt_isolation he).1

theorem verifier_change_invalid {a b : ReceiptKey}
    (h : a.verifierVersion ≠ b.verifierVersion) : a ≠ b :=
  fun he => h (receipt_isolation he).2.1

theorem scope_change_invalid {a b : ReceiptKey}
    (h : a.acceptedScope ≠ b.acceptedScope) : a ≠ b :=
  fun he => h (receipt_isolation he).2.2.2.2.1

theorem asset_change_invalid {a b : ReceiptKey} (h : a.assetVersion ≠ b.assetVersion) :
    a ≠ b := fun he => h (receipt_isolation he).2.2.2.2.2

-- The registry's sound binding to a specific asset/goal is a premise;
-- the current applicability and judgment do not follow from receipt membership.
theorem qualified_same_as_direct {W : Type} {possible goal : W → Prop}
    (a : Asset W) (key : ReceiptKey) (registered : ReceiptKey → Prop)
    (registrySound : registered key → Intrinsic goal a)
    (receiptPresent : registered key)
    (current : Applicable possible a)
    (direct : Verdict) (directSound : Meaning possible goal direct) :
    a.verdict = direct :=
  meaning_unique (current_asset_sound a (registrySound receiptPresent) current) directSound

theorem qualified_transport_same_as_direct {W V : Type}
    {source goal : W → Prop} {dest destGoal : V → Prop} {f : W → V}
    (a : Asset W) (key : ReceiptKey) (registry : ReceiptKey → Prop)
    (rs : registry key → Intrinsic goal a) (q : registry key)
    (current : Applicable source a) (port : ExactPort source goal dest destGoal f)
    (direct : Verdict) (ds : Meaning dest destGoal direct) : a.verdict = direct :=
  meaning_unique ((transport_meaning port a.verdict).mp
    (current_asset_sound a (rs q) current)) ds

def ExecutionEligible (r : Verdict) (evidence lawfulAuthority : Prop) : Prop :=
  r = .pass ∧ evidence ∧ lawfulAuthority

theorem no_execution_without_authority {r : Verdict} {evidence authority : Prop}
    (h : ¬ authority) : ¬ ExecutionEligible r evidence authority :=
  fun eligible => h eligible.2.2

theorem nonpass_never_eligible {r : Verdict} {evidence authority : Prop}
    (h : r ≠ .pass) : ¬ ExecutionEligible r evidence authority :=
  fun eligible => h eligible.1

/-! Total cost accounting. The use of Nat avoids silently dropping producer
or recipient fee terms. Delta is permitted to be signed via Int. -/
theorem two_sided_break_even (directBuild directVerify commonCost setup assetBuild
    freshQualifications currentExtra failure maintenance : Int) :
    setup + assetBuild + freshQualifications + currentExtra + failure + maintenance + commonCost
      < directBuild + directVerify + commonCost ↔
    setup + assetBuild + freshQualifications + currentExtra + failure + maintenance
      < directBuild + directVerify := by omega

theorem recipient_threshold (n r D V delta P Q S F : Nat) :
    (P + r*Q + S + F + n*delta < n*D + n*V) ↔
    ((P : Int) + (r : Int)*Q + S + F < (n : Int)*((D : Int)+V-delta)) := by
  simp only [Int.mul_sub, Int.mul_add]
  omega

-- Weighted uncertain attempt with p = successes/total. No probability axiom;
-- nonnegative units and a positive total are external conditions.
theorem uncertain_attempt (s f A R D F : Nat) :
    (s+f)*A + s*R + f*(D+F) < (s+f)*D ↔
    (s+f)*A + f*F + s*R < s*D := by
  simp only [Nat.mul_add, Nat.add_mul]
  omega

/-- Strictly feasible price interval for the buyer and the provider; pure
cost-based transfers, no claim of observed willingness to pay. -/
theorem mutually_beneficial_fee (buyerAvoided buyerNew providerCost : Int)
    (_hc : 0 ≤ providerCost) :
    (∃ fee : Int, providerCost ≤ fee ∧ buyerNew + fee < buyerAvoided) ↔
    buyerNew + providerCost < buyerAvoided := by
  constructor
  · rintro ⟨f,hf,hb⟩; omega
  · intro h; exact ⟨providerCost,by omega,h⟩

/-- A new recipient using the asset only once cannot alone pay down fixed
costs when its first independent qualification absorbs its entire marginal
gross benefit. This is not a network-effect theorem. -/
theorem no_first_use_amortization (r margin Q fixed : Int) (hr : 0 ≤ r)
    (hq : margin ≤ Q) (hf : 0 ≤ fixed) :
    r*margin ≤ fixed+r*Q := by
  have h := Int.mul_le_mul_of_nonneg_left hq hr
  omega

/-! Beacon-specific numerical input: an exact property of the public recurrence,
not the generic optimization. Only the specified code and thresholds are covered. -/
theorem beacon_current_two_thresholds
    (mat : Nat → Fin 2) (code : Nat → Fin 3) (n : Nat)
    (factor e y l : Int) (hf : 0 < factor)
    (he : -(factor * (Numeric.trajectory mat code (n+1)).den) ≤ 3*e ∧
      3*e ≤ factor * (Numeric.trajectory mat code (n+1)).den)
    (hy : y = factor * (Numeric.trajectory mat code (n+1)).u + e)
    (hl : 0 ≤ l ∧ l ≤ 2)
    (hb : Numeric.CoarseBand (factor * (Numeric.trajectory mat code (n+1)).den) y l) :
    ∀ q : Int, (q = 0 ∨ q = 1) →
      ((2 * (Numeric.trajectory mat code (n+1)).u ≤
        (2*q+1) * (Numeric.trajectory mat code (n+1)).den ∧
       2 * (Numeric.trajectory mat code (n+1)).v ≤
        (2*q+1) * (Numeric.trajectory mat code (n+1)).den) ↔ l ≤ q) := by
  intro q hq
  exact Numeric.trajectory_report_threshold_iff mat code n factor e y l q
    hf he hy hl hb hq

/-- Sharp *interval-only* boundary for adjacent codes on a common integer grid.
The enclosure is not asserted to equal the set of reachable states. -/
theorem adjacent_band_disjoint_iff (D R E : Int) (hd : 0 < D)
    (_hr : 0 ≤ R) (_he : 0 ≤ E) :
    (¬ ∃ y : Int, -E ≤ y ∧ y ≤ R+E ∧ D-E ≤ y ∧ y ≤ D+R+E) ↔
    R+2*E < D := by
  constructor
  · intro h
    by_cases hh : R+2*E < D
    · exact hh
    · exfalso
      apply h
      exact ⟨D-E,by omega,by omega,by omega,by omega⟩
  · intro h
    rintro ⟨y,a,b,c,d⟩
    omega

theorem beacon_guaranteed_gap : (3: Int)*8406+2*29393 < 3*29393 := by decide

/-! The coupled toy example: terminal proof qualification changes the value
of acquiring an observation. Weighted cost is the sum over four worlds, not
rounded expectation. Local lower-bound certificates cover every mask/query;
the induction permits any finite adaptive tree including repeated probes. -/
namespace Adaptive
abbrev Mask := Fin 16
abbrev Probe := Fin 3
abbrev Stock := Fin 3

def qmask (q : Probe) : Nat := if q.val=0 then 10 else if q.val=1 then 12 else 9
def yes (s : Mask) (q : Probe) : Mask := ⟨s.val &&& qmask q, Nat.lt_of_le_of_lt Nat.and_le_left s.isLt⟩
def no (s : Mask) (q : Probe) : Mask := ⟨s.val &&& (15-qmask q), Nat.lt_of_le_of_lt Nat.and_le_left s.isLt⟩
def count (s : Mask) : Nat :=
  (if s.val.testBit 0 then 1 else 0) + (if s.val.testBit 1 then 1 else 0) +
  (if s.val.testBit 2 then 1 else 0) + (if s.val.testBit 3 then 1 else 0)
def price (q : Probe) : Nat := if q.val=2 then 3 else 2
def leafCorrect (s : Mask) (b : Bool) : Bool :=
  if b then s.val &&& 9 == s.val else s.val &&& 6 == s.val
def terminal (s : Mask) (k : Stock) : Nat :=
  if k.val=0 then 14+4*count s else if k.val=1 then 13 else 4
def potential (k : Stock) (s : Mask) : Nat :=
  (if k.val=0 then [0,18,18,40,18,40,40,64,18,40,40,64,40,64,64,88]
   else if k.val=1 then [0,13,13,30,13,30,26,48,13,26,30,48,30,48,48,64]
   else [0,4,4,12,4,12,8,21,4,8,12,21,12,21,21,28]).getD s.val 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem local_probe : ∀ (k : Stock) (s : Mask) (q : Probe),
    potential k s ≤ count s * price q + potential k (yes s q) + potential k (no s q) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem local_leaf : ∀ (k : Stock) (s : Mask) (b : Bool),
    leafCorrect s b = true → potential k s ≤ count s * terminal s k := by decide

inductive Policy where
  | leaf (result : Bool)
  | probe (q : Probe) (positive negative : Policy)

def correct (s : Mask) : Policy → Bool
  | .leaf b => leafCorrect s b
  | .probe q a b => correct (yes s q) a && correct (no s q) b

def bill (k : Stock) (s : Mask) : Policy → Nat
  | .leaf _ => count s * terminal s k
  | .probe q a b => count s * price q + bill k (yes s q) a + bill k (no s q) b

theorem adaptive_lower (k : Stock) (s : Mask) (p : Policy) (h : correct s p = true) :
    potential k s ≤ bill k s p := by
  induction p generalizing s with
  | leaf b => exact local_leaf k s b h
  | probe q a b ha hb =>
    simp only [correct, Bool.and_eq_true] at h
    have x := local_probe k s q
    have y := ha (yes s q) h.1
    have z := hb (no s q) h.2
    simp only [bill]
    omega

def opt0 : Policy := .probe 0 (.probe 1 (.leaf true) (.leaf false))
                                     (.probe 1 (.leaf false) (.leaf true))
def optStock : Policy := .probe 2 (.leaf true) (.leaf false)

theorem root_optimum_0 (p : Policy) (h : correct 15 p = true) : 88 ≤ bill 0 15 p :=
  adaptive_lower 0 15 p h
theorem root_optimum_1 (p : Policy) (h : correct 15 p = true) : 64 ≤ bill 1 15 p :=
  adaptive_lower 1 15 p h
theorem root_optimum_2 (p : Policy) (h : correct 15 p = true) : 28 ≤ bill 2 15 p :=
  adaptive_lower 2 15 p h

theorem attained_0 : correct 15 opt0 = true ∧ bill 0 15 opt0 = 88 := by decide
theorem attained_1 : correct 15 optStock = true ∧ bill 1 15 optStock = 64 := by decide
theorem attained_2 : correct 15 optStock = true ∧ bill 2 15 optStock = 28 := by decide

-- Check exact partition and mass for all masks and queries.
theorem partition_mass : ∀ (s : Mask) (q : Probe),
    count (yes s q) + count (no s q) = count s := by decide

end Adaptive

example : value (.choice (.step 10 (.step 20 .done)) (.step 15 (.step 1 .done))) = some 16 := by decide
example : value (.choice .dead (.step 1 .dead)) = none := by decide
example : ¬ ExecutionEligible .inconsistent True True := by simp [ExecutionEligible]

#print axioms optimal
#print axioms capability_equal
#print axioms qualified_transport_same_as_direct
#print axioms recipient_threshold
#print axioms uncertain_attempt
#print axioms mutually_beneficial_fee
#print axioms beacon_current_two_thresholds
#print axioms adjacent_band_disjoint_iff
#print axioms Adaptive.adaptive_lower
#print axioms Adaptive.attained_0
#print axioms Adaptive.attained_1
#print axioms Adaptive.attained_2
end AssuranceAssetOptimality

open Lean in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  let mut theorems := 0
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "AssuranceAssetOptimality." then
      if let some info := env.checked.get.find? name then
        unless info.isUnsafe do
          match info with
          | .axiomInfo _ => throwError "Unexpected project axiom: {name}"
          | .thmInfo _ => theorems := theorems + 1
          | _ => pure ()
          for ax in (← collectAxioms name) do
            unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
              throwError "Unexpected dependency: {name} -> {ax}"
          checked := checked + 1
  if theorems == 0 then throwError "Empty audit"
  logInfo m!"OPTIMALITY AUDIT PASSED: {theorems} theorems; {checked} safe declarations."
