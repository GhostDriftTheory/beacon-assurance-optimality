/- Copyright © 2026 AI Assurance, Inc. All rights reserved. -/
import Optimality
import AssuranceSemantics

namespace BeaconAssetEconomics
open AssuranceEconomics AssuranceAssetOptimality
section Semantic
-- Exact current judgment uses the existing four-valued contract and a
-- separately scoped recipient qualification. No PASS/FAIL collapse.
theorem reused_verdict_same_as_direct {W : Type} {possible goal : W → Prop}
    (a : AssetLifecycle.Asset W) (key : ReceiptKey) (registered : ReceiptKey → Prop)
    (registrySound : registered key → AssetLifecycle.Intrinsic goal a)
    (receiptPresent : registered key)
    (current : AssetLifecycle.Applicable possible a)
    (direct : AssetLifecycle.Verdict) (directSound : AssetLifecycle.Meaning possible goal direct) :
    a.verdict = direct :=
  qualified_same_as_direct a key registered registrySound receiptPresent current direct directSound

theorem proof_qualification_not_authority {r : AssetLifecycle.Verdict} {evidence authority : Prop}
    (h : ¬ authority) : ¬ ExecutionEligible r evidence authority :=
  no_execution_without_authority h

end Semantic
namespace Economics

-- Costs of a first specialized review (positive + negative proof work) and
-- recurring qualification are distinct. Direct option always remains legal.
-- All arithmetic is nonnegative; invalid paths remain dead, not free.
def lifecycleTree (d p n rp rn : Nat) (keepP keepN : Bool) :
    Nat → Bool → Bool → Tree
  | 0, _, _ => .done
  | t+1, cp, cn =>
    .choice
      (.step d (lifecycleTree d p n rp rn keepP keepN t cp cn))
      (.step ((if cp then rp else p)+(if cn then rn else n))
        (lifecycleTree d p n rp rn keepP keepN t keepP keepN))

-- Once specialization has established every permitted reusable asset, the
-- state is stationary; direct or specialized are both always available.
theorem cached_value (d p n rp rn : Nat) (kp kn : Bool) (t : Nat) :
    value (lifecycleTree d p n rp rn kp kn t kp kn) =
      some (t * min d ((if kp then rp else p)+(if kn then rn else n))) := by
  induction t with
  | zero => simp [lifecycleTree,value]
  | succ t ih =>
    rw [lifecycleTree]
    simp [value,ih,minimum,Nat.succ_mul]
    omega

theorem stationary_value (d p n rp rn : Nat) (kp kn : Bool) (t : Nat) :
    value (lifecycleTree d p n rp rn kp kn (t+1) false false) =
      some (min ((t+1)*d) ((p+n)+t*min d ((if kp then rp else p)+(if kn then rn else n)))) := by
  induction t with
  | zero => simp [lifecycleTree,value,minimum]
  | succ t ih =>
    rw [lifecycleTree]
    simp [value,ih,cached_value,minimum,Nat.succ_mul]
    have hm : min d ((if kp then rp else p)+(if kn then rn else n)) ≤ d :=
      Nat.min_le_left _ _
    omega

theorem two_run_value_formula (d p n rp rn : Nat) (kp kn : Bool) :
    value (lifecycleTree d p n rp rn kp kn 2 false false) =
      some (min (d+d) ((p+n)+min d ((if kp then rp else p)+(if kn then rn else n)))) := by
  cases kp <;> cases kn <;> simp [lifecycleTree,value,minimum] <;> omega

def twoRun (kp kn : Bool) : Tree := lifecycleTree 10 8 8 1 1 kp kn 2 false false

theorem two_run_exact : value (twoRun false false) = some 20 ∧
    value (twoRun true false) = some 20 ∧ value (twoRun false true) = some 20 ∧
    value (twoRun true true) = some 18 := by decide

theorem two_run_integrated_feasible :
    18 ∈ costs (twoRun true true) ∧
      ∀ c ∈ costs (twoRun true true), 18 ≤ c :=
  optimal_attained (by decide)

theorem two_run_single_features_infeasible (c : Nat) (b : Nat) (hb : b < 20)
    (h : c ∈ costs (twoRun false false) ∨ c ∈ costs (twoRun true false) ∨
         c ∈ costs (twoRun false true)) : ¬ c ≤ b := by
  rcases h with h | h | h
  · have v := (optimal_attained (t:=twoRun false false) (n:=20) (by decide)).2 c h; omega
  · have v := (optimal_attained (t:=twoRun true false) (n:=20) (by decide)).2 c h; omega
  · have v := (optimal_attained (t:=twoRun false true) (n:=20) (by decide)).2 c h; omega

-- Positive complementarity condition for binary discretionary asset choice.
-- Common direct cost D, first specialized cost B, recurring costs one/both.
-- If both one-sided plans cannot break even but both jointly can, strict
-- complementarity follows without counting shared savings twice.
theorem strict_complementarity (d b a c j : Nat)
    (ha : d ≤ b+a) (hc : d ≤ b+c) (hj : b+j < d) :
    min d (b+a) = d ∧ min d (b+c) = d ∧ min d (b+j) < d := by
  rw [Nat.min_eq_left ha,Nat.min_eq_left hc,Nat.min_eq_right (Nat.le_of_lt hj)]
  omega

-- Exact stationary all-reviews specialized break-even, using integers to
-- avoid falsely truncating negative net margin.
theorem joint_break_even (t D B R : Int) :
    B + t*R < (t+1)*D ↔ B-D < t*(D-R) := by
  simp [Int.add_mul,Int.mul_sub]; omega

theorem recurrent_margin_after_overhead (t D rp rn h initial : Int) :
    initial+t*(rp+rn+h) < t*D ↔ initial < t*(D-rp-rn-h) := by
  simp [Int.mul_add,Int.mul_sub]; omega

theorem first_period_peak_not_implied_by_total :
    16+2 < (20:Nat) ∧ ¬ (16:Nat) ≤ 10 := by decide

-- Different mechanism: if the two feature savings overlap by z, there is
-- no superadditive saving. This rules out a universal synergy theorem.
theorem overlap_interaction (D x y z : Int) (_hz : 0 ≤ z) :
    (D-x-z)+(D-y-z)-D-(D-x-y-z) = -z := by omega

theorem union_saving_not_strictly_superadditive (x y z : Int) (hz : 0 ≤ z) :
    x+y+z ≤ (x+z)+(y+z) := by omega

theorem equal_capability_no_exclusive_advantage {a b : Tree}
    (h : ∀ n, n ∈ costs a ↔ n ∈ costs b) : value a = value b :=
  capability_equal h

end Economics
end BeaconAssetEconomics
namespace Lifecycle
open BeaconAssetEconomics
-- Budget semantics of nonanticipative designs: choice before environment
-- requires one fixed choice; environment requires BOTH branches feasible.
inductive Game where
  | done
  | dead
  | pay (cost : Nat) (next : Game)
  | decide (a b : Game)
  | event (a b : Game)

def Can : Game → Nat → Prop
  | .done, _ => True
  | .dead, _ => False
  | .pay c t, b => c ≤ b ∧ Can t (b-c)
  | .decide x y, b => Can x b ∨ Can y b
  | .event x y, b => Can x b ∧ Can y b

def plus (c : Nat) : Option Nat → Option Nat := Option.map (c + ·)
def both : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b)
  | _, _ => none

def robust : Game → Option Nat
  | .done => some 0
  | .dead => none
  | .pay c t => plus c (robust t)
  | .decide a b => AssuranceAssetOptimality.minimum (robust a) (robust b)
  | .event a b => both (robust a) (robust b)

def Within (v : Option Nat) (budget : Nat) : Prop :=
  ∃ n, v = some n ∧ n ≤ budget

theorem within_pay (v : Option Nat) (c b : Nat) :
    Within (plus c v) b ↔ c ≤ b ∧ Within v (b-c) := by
  cases v <;> simp [Within,plus] <;> omega

theorem within_decide (x y : Option Nat) (b : Nat) :
    Within (AssuranceAssetOptimality.minimum x y) b ↔ Within x b ∨ Within y b := by
  cases x <;> cases y <;> simp [Within,AssuranceAssetOptimality.minimum]
  omega

theorem within_both (x y : Option Nat) (b : Nat) :
    Within (both x y) b ↔ Within x b ∧ Within y b := by
  cases x <;> cases y <;> simp [Within,both] <;> omega

theorem robust_exact (t : Game) (b : Nat) : Can t b ↔ Within (robust t) b := by
  induction t generalizing b with
  | done => simp [Can,robust,Within]
  | dead => simp [Can,robust,Within]
  | pay c t ih => simp only [Can,robust,within_pay,ih]
  | decide a d ia id => simp only [Can,robust,within_decide,ia,id]
  | event a d ia id => simp only [Can,robust,within_both,ia,id]

theorem robust_attained {t : Game} {n : Nat} (h : robust t = some n) :
    Can t n ∧ ∀ b, Can t b → n ≤ b := by
  constructor
  · exact (robust_exact t n).mpr ⟨n,h,Nat.le_refl _⟩
  · intro b hb
    obtain ⟨k,hk,hle⟩ := (robust_exact t b).mp hb
    rw [h] at hk
    cases hk
    exact hle

theorem robust_infeasible {t : Game} (h : robust t = none) :
    ∀ b, ¬ Can t b := by
  intro b hb
  obtain ⟨k,hk,_⟩ := (robust_exact t b).mp hb
  simp [h] at hk

theorem can_mono {t : Game} {a b : Nat} (h : Can t a) (ab : a ≤ b) : Can t b := by
  obtain ⟨n,hn,na⟩ := (robust_exact t a).mp h
  exact (robust_exact t b).mpr ⟨n,hn,Nat.le_trans na ab⟩

-- Replay simulation is compositional: it preserves the order of surprises;
-- may lower a cost or add a lawful design/observation alternative, never
-- replace a universal environmental branch with a choice.
inductive Improves : Game → Game → Prop where
  | same (t : Game) : Improves t t
  | lower {c d a b} : d ≤ c → Improves a b → Improves (.pay c a) (.pay d b)
  | decide {a b c d} : Improves a c → Improves b d → Improves (.decide a b) (.decide c d)
  | event {a b c d} : Improves a c → Improves b d → Improves (.event a b) (.event c d)
  | extra {a b c} : Improves a b → Improves a (.decide b c)

theorem simulation_preserves_budget {a b : Game} (h : Improves a b)
    (k : Nat) (ha : Can a k) : Can b k := by
  induction h generalizing k with
  | same => exact ha
  | lower hc _ ih =>
    exact ⟨Nat.le_trans hc ha.1, can_mono (ih _ ha.2) (by omega)⟩
  | decide _ _ ih1 ih2 => exact ha.elim (fun x => Or.inl (ih1 _ x)) (fun x => Or.inr (ih2 _ x))
  | event _ _ ih1 ih2 => exact ⟨ih1 _ ha.1,ih2 _ ha.2⟩
  | extra _ ih => exact Or.inl (ih _ ha)

theorem matured_robust_cost {a b : Game} {x y : Nat}
    (h : Improves a b) (ha : robust a = some x) (hb : robust b = some y) : y ≤ x :=
  (robust_attained hb).2 x (simulation_preserves_budget h x (robust_attained ha).1)

-- Acquisition/maintenance overhead must be counted, not assumed away.
theorem net_maturity_budget {t : Game} {x setup budget : Nat}
    (h : robust t = some x) : Can (.pay setup t) budget ↔ setup + x ≤ budget := by
  rw [robust_exact]
  simp [robust,plus,h,Within]

-- Conditional redesign options: old architecture can always be emulated if
-- acquired knowledge is optional and costless to retire. New options may
-- create a previously infeasible budget region.
theorem strict_design_frontier {old new : Game} {x y budget : Nat}
    (ho : robust old = some x) (hn : robust new = some y)
    (h1 : y ≤ budget) (h2 : budget < x) :
    Can (.decide old new) budget ∧ ¬ Can old budget := by
  exact ⟨Or.inr (can_mono (robust_attained hn).1 h1),
    fun f => (Nat.not_le_of_gt h2) ((robust_attained ho).2 budget f)⟩

-- Fixed initial design before surprise != clairvoyant design after surprise.
def lateDesign := Game.decide
  (.event (.pay 2 .done) (.pay 18 .done))
  (.event (.pay 12 .done) (.pay 3 .done))
def clairvoyant := Game.event
  (.decide (.pay 2 .done) (.pay 12 .done))
  (.decide (.pay 18 .done) (.pay 3 .done))
theorem branch_order_example : robust lateDesign = some 12 ∧
    robust clairvoyant = some 3 ∧
    ¬ Can (.decide (.event (.pay 2 .done) .dead)
                    (.event .dead (.pay 2 .done))) 2 ∧
    Can (.event (.decide (.pay 2 .done) .dead)
                 (.decide .dead (.pay 2 .done))) 2 := by
  simp [lateDesign,clairvoyant,robust,Can,plus,both,AssuranceAssetOptimality.minimum] <;> decide

-- A min-max optimizer alone may be indifferent to needless work on a
-- noncritical branch. A secondary positive-weight sum breaks that tie.
def LexBetter (worst sum worst' sum' : Nat) : Prop :=
  worst < worst' ∨ (worst = worst' ∧ sum < sum')

theorem no_waste_lex (cost cheaper restWorst restSum otherWorst otherSum weight : Nat)
    (hc : cheaper < cost) (hw : 0 < weight) :
    LexBetter (max (cheaper+restWorst) otherWorst) (weight*cheaper+restSum+otherSum)
      (max (cost+restWorst) otherWorst) (weight*cost+restSum+otherSum) := by
  have hm : max (cheaper+restWorst) otherWorst ≤ max (cost+restWorst) otherWorst :=
    Nat.max_le.mpr ⟨Nat.le_trans (by omega) (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  have hs := Nat.mul_lt_mul_of_pos_left hc hw
  unfold LexBetter
  omega

theorem worst_only_can_hide_waste : max (2:Nat) 10 = max 7 10 ∧ 2+10 < 7+10 := by decide

-- The independent strict precision boundary from the prior foundation is
-- used unchanged; the no-report case is a whole-class certified exclusion.
theorem beacon_single_class_no_measurement (n scale err : Int) (_h : 0 ≤ n) :
    NumericCore.ThresholdSeparated n.toNat (fun k => k = 0 ∨ k = 1) 1 scale err :=
  NumericCore.one_class_needs_no_report (Or.inl (by intro k hk; rcases hk with hk | hk <;> omega)) _ _ _


-- A certified game cannot introduce an economic action whose legal scope,
-- current evidence or responsibility transition was not checked. Successful
-- policies resolve design choices BEFORE subsequent environment branches.
inductive CheckedGame {W O G : Type} (m : Nat → Prop) : Gov → Type where
  | done (s : Gov) : CheckedGame m s
  | blocked (s : Gov) : CheckedGame m s
  | step {s : Gov} (e : Event) (r : QualifiedRound W O G)
      (cost : Nat) : ValidEvent m s e → r.owner = e.required →
      r.mandatory = m → RoundOK r →
      CheckedGame m (advance s e) → CheckedGame m s
  | design {s : Gov} : CheckedGame m s → CheckedGame m s → CheckedGame m s
  | surprise {s : Gov} : CheckedGame m s → CheckedGame m s → CheckedGame m s

def erase {W O G : Type} {m : Nat → Prop} {s : Gov} :
    @CheckedGame W O G m s → Game
  | .done _ => .done
  | .blocked _ => .dead
  | .step _ _ k _ _ _ _ t => .pay k (erase t)
  | .design a b => .decide (erase a) (erase b)
  | .surprise a b => .event (erase a) (erase b)

-- A resolved policy stores no future clairvoyance. Design choices have
-- disappeared; an adversarial environment still has both branches.
inductive Policy {W O G : Type} (m : Nat → Prop) : Gov → Type where
  | done (s : Gov) : Policy m s
  | step {s : Gov} (e : Event) (r : QualifiedRound W O G)
      (cost : Nat) : ValidEvent m s e → r.owner = e.required →
      r.mandatory = m → RoundOK r →
      Policy m (advance s e) → Policy m s
  | surprise {s : Gov} : Policy m s → Policy m s → Policy m s

def worst {W O G : Type} {m : Nat → Prop} {s : Gov} :
    @Policy W O G m s → Nat
  | .done _ => 0
  | .step _ _ k _ _ _ _ t => k + worst t
  | .surprise a b => max (worst a) (worst b)

inductive Implements {W O G : Type} {m : Nat → Prop} :
    {s : Gov} → @Policy W O G m s → @CheckedGame W O G m s → Prop where
  | done (s) : Implements (.done s) (.done s)
  | step {s e r k h l v q a b} :
      Implements a b →
      Implements (.step (s:=s) e r k h l v q a) (.step e r k h l v q b)
  | left {s} {p : @Policy W O G m s} {a b} :
      Implements p a → Implements p (.design a b)
  | right {s} {p : @Policy W O G m s} {a b} :
      Implements p b → Implements p (.design a b)
  | surprise {s} {p q : @Policy W O G m s} {a b} :
      Implements p a → Implements q b → Implements (.surprise p q) (.surprise a b)

theorem certified_policy_exists {W O G : Type} {m : Nat → Prop} {s : Gov}
    (g : @CheckedGame W O G m s) (budget : Nat)
    (h : Can (erase g) budget) :
    ∃ p : @Policy W O G m s, Implements p g ∧ worst p ≤ budget := by
  induction g generalizing budget with
  | done s => exact ⟨.done s,.done s, Nat.zero_le _⟩
  | blocked => exact False.elim h
  | step e r k he hl hm hr t ih =>
    obtain ⟨p,hp,hcost⟩ := ih (budget-k) h.2
    have hk : k ≤ budget := h.1
    exact ⟨.step e r k he hl hm hr p,.step hp,by simp [worst]; omega⟩
  | design a b ia ib =>
    rcases h with h | h
    · obtain ⟨p,hp,hc⟩ := ia budget h
      exact ⟨p,.left hp,hc⟩
    · obtain ⟨p,hp,hc⟩ := ib budget h
      exact ⟨p,.right hp,hc⟩
  | surprise a b ia ib =>
    obtain ⟨p,hp,hc⟩ := ia budget h.1
    obtain ⟨q,hq,hd⟩ := ib budget h.2
    exact ⟨.surprise p q,.surprise hp hq,Nat.max_le.mpr ⟨hc,hd⟩⟩

inductive Outcome {W O G : Type} {m : Nat → Prop} :
    {s : Gov} → @Policy W O G m s → List (Event × QualifiedRound W O G) → Gov → Prop where
  | done (s) : Outcome (.done s) [] s
  | step {s e r k h l v q a es t} :
      Outcome a es t →
      Outcome (.step (s:=s) e r k h l v q a) ((e,r)::es) t
  | left {s} {p q : @Policy W O G m s} {es t} :
      Outcome p es t → Outcome (.surprise p q) es t
  | right {s} {p q : @Policy W O G m s} {es t} :
      Outcome q es t → Outcome (.surprise p q) es t

theorem all_policy_outcomes_certified {W O G : Type} {m : Nat → Prop} {s t : Gov}
    {p : @Policy W O G m s} {es : List (Event × QualifiedRound W O G)}
    (h : Outcome p es t) : CertifiedHistory m s es t := by
  induction h with
  | done => exact .nil _
  | step _ ih => exact .cons ‹ValidEvent _ _ _› ‹_ = _› ‹_ = _› ‹RoundOK _› ih
  | left _ ih => exact ih
  | right _ ih => exact ih

theorem optimal_certified_policy {W O G : Type} {m : Nat → Prop} {s : Gov}
    {g : @CheckedGame W O G m s} {b : Nat} (h : robust (erase g) = some b)
    (initial : Includes m s.scope) :
    ∃ p : @Policy W O G m s, Implements p g ∧ worst p ≤ b ∧
      (∀ es t, Outcome p es t → Includes m t.scope ∧
        ∀ q ∈ es, Sufficient q.2.live q.2.obs q.2.goal ∧
          (∃ w, q.2.live w) ∧ (∀ i, q.2.chosen i ↔ q.1.required i)) := by
  obtain ⟨p,hp,hc⟩ := certified_policy_exists g b (robust_attained h).1
  exact ⟨p,hp,hc,fun es t ho => certified_history_invariant (all_policy_outcomes_certified ho) initial⟩


-- Bind the observation's modeled output to the actual approved predicates,
def GameAligned {W O G : Type} {m : Nat → Prop} {s : Gov}
    (sem : Nat → W → Prop) : @CheckedGame W O G m s → Prop
  | .done _ => True
  | .blocked _ => True
  | .step _ r _ _ _ _ _ t => MeaningAligned sem r ∧ GameAligned sem t
  | .design a b => GameAligned sem a ∧ GameAligned sem b
  | .surprise a b => GameAligned sem a ∧ GameAligned sem b

def PolicyAligned {W O G : Type} {m : Nat → Prop} {s : Gov}
    (sem : Nat → W → Prop) : @Policy W O G m s → Prop
  | .done _ => True
  | .step _ r _ _ _ _ _ t => MeaningAligned sem r ∧ PolicyAligned sem t
  | .surprise a b => PolicyAligned sem a ∧ PolicyAligned sem b

theorem implements_alignment {W O G : Type} {m : Nat → Prop} {s : Gov}
    {sem : Nat → W → Prop} {p : @Policy W O G m s}
    {g : @CheckedGame W O G m s}
    (h : Implements p g) (ha : GameAligned sem g) : PolicyAligned sem p := by
  induction h with
  | done => trivial
  | step _ ih => exact ⟨ha.1,ih ha.2⟩
  | left _ ih => exact ih ha.1
  | right _ ih => exact ih ha.2
  | surprise _ _ ia ib => exact ⟨ia ha.1,ib ha.2⟩

theorem outcome_alignment {W O G : Type} {m : Nat → Prop} {s t : Gov}
    {sem : Nat → W → Prop} {p : @Policy W O G m s}
    {es : List (Event × QualifiedRound W O G)}
    (h : Outcome p es t) (ha : PolicyAligned sem p) :
    ∀ x ∈ es, MeaningAligned sem x.2 := by
  induction h with
  | done => simp
  | step _ ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with hx | hx
    · subst x; exact ha.1
    · exact ih ha.2 x hx
  | left _ ih => exact ih ha.1
  | right _ ih => exact ih ha.2

theorem certified_to_history {W O G : Type} {m : Nat → Prop} {s t : Gov}
    {es : List (Event × QualifiedRound W O G)}
    (h : CertifiedHistory m s es t) : History m s (es.map Prod.fst) t := by
  induction h with
  | nil => exact .nil _
  | cons he _ _ _ _ ih => exact .cons he ih

theorem certified_owner {W O G : Type} {m : Nat → Prop} {s t : Gov}
    {es : List (Event × QualifiedRound W O G)}
    (h : CertifiedHistory m s es t) :
    ∀ x ∈ es, x.2.owner = x.1.required := by
  induction h with
  | nil => simp
  | cons _ link _ _ _ ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with hx | hx
    · subst x; exact link
    · exact ih x hx

theorem full_goal_continuity {W O G : Type} {m : Nat → Prop} {s : Gov}
    {sem : Nat → W → Prop} {g : @CheckedGame W O G m s}
    {b : Nat} (h : robust (erase g) = some b) (ha : GameAligned sem g)
    (initial : Includes m s.scope) :
    ∃ p : @Policy W O G m s, Implements p g ∧ worst p ≤ b ∧
      ∀ es t, Outcome p es t →
        Includes m t.scope ∧
        (∀ i, s.pending i → (∀ e ∈ es, ¬ e.1.dischargeValid i) → t.pending i) ∧
        (∀ x ∈ es, (∃ w, x.2.live w) ∧
          (∀ q, x.2.chosen q ↔ x.1.required q) ∧
          ∀ q, x.1.required q → ∀ w v, x.2.live w → x.2.live v →
            x.2.obs w = x.2.obs v → (sem q w ↔ sem q v)) := by
  obtain ⟨p,hp,hc⟩ := certified_policy_exists g b (robust_attained h).1
  refine ⟨p,hp,hc,?_⟩
  intro es t ho
  have cert := all_policy_outcomes_certified ho
  have hi := certified_history_invariant cert initial
  have al := outcome_alignment ho (implements_alignment hp ha)
  refine ⟨hi.1, ?_, ?_⟩
  · intro i old no
    apply pending_until_valid_discharge (certified_to_history cert) i old
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact no x hx
  · intro x hx
    obtain ⟨hs,hn,hl⟩ := hi.2 x hx
    refine ⟨hn,hl,?_⟩
    intro q hq w v hw hv eq
    -- The certified scope equals the requested scope; the separate owner
    -- equality is recovered from the certified trace below.
    exact al x hx q (by rw [certified_owner cert x hx]; exact hq) w v hw hv (hs w v hw hv eq)

theorem design_choice_dominated {a : Game} {c d : Nat} (h : d ≤ c) :
    robust (.decide (.pay c a) (.pay d a)) = robust (.pay d a) := by
  cases hv : robust a with
  | none => simp [robust,plus,hv,AssuranceAssetOptimality.minimum]
  | some v =>
    simp [robust,plus,hv,AssuranceAssetOptimality.minimum,
      Nat.min_eq_right (Nat.add_le_add_right h v)]


theorem implements_budget {W O G : Type} {m : Nat → Prop} {s : Gov}
    {p : @Policy W O G m s} {g : @CheckedGame W O G m s}
    (h : Implements p g) : Can (erase g) (worst p) := by
  induction h with
  | done => trivial
  | step _ ih =>
    simp only [worst,erase,Can]
    exact ⟨by omega, by simpa [Nat.add_sub_cancel_left] using ih⟩
  | left _ ih => exact Or.inl ih
  | right _ ih => exact Or.inr ih
  | surprise _ _ ia ib =>
    exact ⟨can_mono ia (Nat.le_max_left _ _), can_mono ib (Nat.le_max_right _ _)⟩

theorem exact_optimal_policy_cost {W O G : Type} {m : Nat → Prop} {s : Gov}
    {g : @CheckedGame W O G m s} {b : Nat} (h : robust (erase g) = some b) :
    ∃ p : @Policy W O G m s, Implements p g ∧ worst p = b := by
  obtain ⟨p,hp,hcost⟩ := certified_policy_exists g b (robust_attained h).1
  have lower := (robust_attained h).2 (worst p) (implements_budget hp)
  exact ⟨p,hp,by omega⟩

-- Work count is only a tertiary tie-breaker after semantic adequacy and
-- economic objectives. It cannot authorize omission of a different duty.
def Lex3 (w e n w' e' n' : Nat) : Prop :=
  LexBetter w e w' e' ∨ (w = w' ∧ e = e' ∧ n < n')

theorem zero_cost_redundancy_tie (w e n n' : Nat) (h : n < n') :
    Lex3 w e n w e n' := Or.inr ⟨rfl,rfl,h⟩


-- Rolling/repeated use: no finite scenario optimization alone ensures
-- recursive feasibility. An invariant region must survive EVERY admissible
-- event with some lawful budgeted response, AFTER the event is observed.
structure Online (S E A : Type) where
  eventAllowed : S → E → Prop
  legal : S → E → A → Prop
  next : S → E → A → S

def Pre {S E A : Type} (M : Online S E A) (K : S → Prop) (s : S) : Prop :=
  ∀ e, M.eventAllowed s e → ∃ a, M.legal s e a ∧ K (M.next s e a)

def InvariantRegion {S E A : Type} (M : Online S E A) (K : S → Prop) : Prop :=
  ∀ s, K s → Pre M K s

def ViableFor {S E A : Type} (M : Online S E A) : Nat → S → Prop
  | 0, _ => True
  | n+1, s => Pre M (ViableFor M n) s

theorem pre_mono {S E A : Type} {M : Online S E A} {K L : S → Prop}
    (h : ∀ s, K s → L s) {s : S} (p : Pre M K s) : Pre M L s := by
  intro e he
  obtain ⟨a,ha,hn⟩ := p e he
  exact ⟨a,ha,h _ hn⟩

theorem invariant_all_horizons {S E A : Type} {M : Online S E A}
    {K : S → Prop} (h : InvariantRegion M K) (n : Nat) :
    ∀ s, K s → ViableFor M n s := by
  induction n with
  | zero => intro s _; trivial
  | succ n ih => intro s hs; exact pre_mono ih (h s hs)

theorem viability_decreases {S E A : Type} (M : Online S E A) (n : Nat) :
    ∀ s, ViableFor M (n+1) s → ViableFor M n s := by
  induction n with
  | zero => intro s _; trivial
  | succ n ih => intro s hs; exact pre_mono ih hs

-- A fixed point of finite-horizon elimination is a controlled invariant.
theorem stabilized_kernel {S E A : Type} (M : Online S E A) (n : Nat)
    (fixed : ∀ s, ViableFor M n s → ViableFor M (n+1) s) :
    InvariantRegion M (ViableFor M n) :=
  fun s hs => fixed s hs

theorem no_continuation_if_blocked {S E A : Type} {M : Online S E A}
    {s : S} {e : E} (he : M.eventAllowed s e)
    (blocked : ∀ a, ¬ M.legal s e a) : ¬ ViableFor M 1 s := by
  intro h
  obtain ⟨a,ha,_⟩ := h e he
  exact blocked a ha

-- A single causal controller can be chosen from the invariant region.
-- No future observations enter this function. Choice is noncomputable in
-- general; the finite implementation computes witnesses explicitly.
noncomputable def causalChoice {S E A : Type} {M : Online S E A}
    {K : S → Prop} (h : InvariantRegion M K)
    (s : S) (hs : K s) (e : E) (he : M.eventAllowed s e) : A :=
  Classical.choose (h s hs e he)

theorem causal_choice_preserves {S E A : Type} {M : Online S E A}
    {K : S → Prop} (h : InvariantRegion M K)
    (s : S) (hs : K s) (e : E) (he : M.eventAllowed s e) :
    M.legal s e (causalChoice h s hs e he) ∧
    K (M.next s e (causalChoice h s hs e he)) :=
  Classical.choose_spec (h s hs e he)

end Lifecycle
namespace GoalResolution
open BeaconAssetEconomics
-- Strong decision-theoretic reference. After splitting a cell into two
-- subcells, any old common legal action is still legal separately.
-- Local minimizers exist in finite nonempty menus (assumed attained here).
theorem subcell_cost_mono {A : Type} (L R : A → Nat) (a b c : A)
    (hl : ∀ x, L a ≤ L x) (hr : ∀ x, R b ≤ R x) :
    L a + R b ≤ L c + R c := by
  have h := hl c
  have j := hr c
  omega

theorem subcell_gap_iff {A : Type} (L R : A → Nat) (a b c : A)
    (hl : ∀ x, L a ≤ L x) (hr : ∀ x, R b ≤ R x) :
    L a + R b < L c + R c ↔ L a < L c ∨ R b < R c := by
  have h := hl c
  have j := hr c
  omega

theorem no_common_argmin_strict {A : Type} (L R : A → Nat) (a b c : A)
    (hl : ∀ x, L a ≤ L x) (hr : ∀ x, R b ≤ R x)
    (no : ¬ ∃ x, L x = L a ∧ R x = R b) :
    L a + R b < L c + R c := by
  have h := hl c
  have j := hr c
  by_cases eq : L c = L a ∧ R c = R b
  · exact False.elim (no ⟨c,eq⟩)
  · omega

theorem split_feasible {W A : Type} {d e : W → Prop} {law : W → A → Prop}
    (a : A) (h : ∀ w, d w ∨ e w → law w a) :
    (∀ w, d w → law w a) ∧ (∀ w, e w → law w a) :=
  ⟨fun w hw => h w (Or.inl hw),fun w hw => h w (Or.inr hw)⟩

theorem split_opens_choice :
    (¬ ∃ a : Bool, ∀ w : Bool, a = w) ∧ (∀ w : Bool, ∃ a : Bool, a = w) := by
  constructor
  · rintro ⟨a,h⟩
    have z := (h false).symm.trans (h true)
    contradiction
  · intro w; exact ⟨w,rfl⟩

-- Evidence is optional and has costs. Economic gain is measured under the
-- SAME externally approved loss/cost semantics, not a revised score.
theorem net_gain_iff (before after overhead : Nat) :
    after + overhead < before ↔ overhead < before - after := by omega

theorem simultaneous_strict_pareto (qOld qLeft qRight cOld cLeft cRight overhead : Nat)
    (quality : qLeft + qRight < qOld)
    (save : overhead < cOld - (cLeft+cRight)) :
    qLeft + qRight < qOld ∧ cLeft+cRight+overhead < cOld :=
  ⟨quality, (net_gain_iff _ _ _).mpr save⟩

theorem additional_resolution_can_cost_more :
    (2:Nat) + 5 > 6 ∧ (2:Nat) < 6 := by decide

-- If the actual required signature and the feasible policy set coincide,
-- a rebranding or more work cannot improve the optimum.
theorem same_capability_same_optimum {a b : AssuranceAssetOptimality.Tree}
    (h : ∀ n, n ∈ AssuranceAssetOptimality.costs a ↔ n ∈ AssuranceAssetOptimality.costs b) :
    AssuranceAssetOptimality.value a = AssuranceAssetOptimality.value b :=
  AssuranceAssetOptimality.capability_equal h

-- Explicit two-design reversal before execution. The cheaper alternative
-- must be legal under the approved target; it must not be relabeled later.
theorem proxy_design_frontier {a b : Nat} (h : b < a) :
    AssuranceAssetOptimality.value (.choice (.step a .done) .dead) = some a ∧
    AssuranceAssetOptimality.value (.choice (.step a .done) (.step b .done)) = some b := by
  simp [AssuranceAssetOptimality.value,AssuranceAssetOptimality.minimum,Nat.min_eq_right (Nat.le_of_lt h)]

-- Same actual objective, two-dimensional non-inferior replay.
structure QualityCost where
  unresolved : Nat
  resources : Nat

def Dominates (a b : QualityCost) := a.unresolved ≤ b.unresolved ∧ a.resources ≤ b.resources

def Within (v : QualityCost) (maxUnresolved budget : Nat) :=
  v.unresolved ≤ maxUnresolved ∧ v.resources ≤ budget

theorem pareto_bounds_preserved {a b : QualityCost} (h : Dominates a b)
    {q c : Nat} (old : Within b q c) : Within a q c :=
  ⟨Nat.le_trans h.1 old.1,Nat.le_trans h.2 old.2⟩

theorem exact_pareto_replay {A B : Type} (old : A → QualityCost)
    (new : B → QualityCost) (replay : A → B)
    (h : ∀ a, Dominates (new (replay a)) (old a)) {q c : Nat}
    (feasible : ∃ a, Within (old a) q c) : ∃ b, Within (new b) q c := by
  obtain ⟨a,ha⟩ := feasible
  exact ⟨replay a,pareto_bounds_preserved (h a) ha⟩

end GoalResolution

namespace Lifecycle
open BeaconAssetEconomics

/-! ## Externally fixed contract schedule
The declarations above are generic finite-tree lemmas, not an authorization
to run an arbitrary tree. The proof-carrying interface below restricts the
*whole* candidate tree before economic optimization. The register's version
reader, external schedule, initial state and mandatory scope are inputs, not
design variables. No target is inferred or generated by this module.
-/
structure ExternalContract (W G : Type) where
  version : Nat
  required : Nat → Prop
  changeAuthorized : Prop
  signature : W → G

inductive ExternalSchedule (W G : Type) where
  | done
  | round (frame : ExternalContract W G) (rest : ExternalSchedule W G)
  | surprise (a b : ExternalSchedule W G)

-- Audit projection of an existing round. The version reader is supplied by
-- the external receipt registry; no claim about real registration follows
-- from this projection alone.
def reportedContract {W O G : Type}
    (receiptVersion : QualifiedRound W O G → Nat)
    (x : Event × QualifiedRound W O G) : ExternalContract W G :=
  ⟨receiptVersion x.2, x.1.required, x.1.authorized, x.2.goal⟩

def GameFollows {W O G : Type} {m : Nat → Prop}
    (receiptVersion : QualifiedRound W O G → Nat) {s : Gov} :
    @CheckedGame W O G m s → ExternalSchedule W G → Prop
  | .done _, .done => True
  | .done _, _ => False
  | .blocked _, _ => True
  | .step e r _ _ _ _ _ t, .round c rest =>
      reportedContract receiptVersion (e, r) = c ∧ GameFollows receiptVersion t rest
  | .step _ _ _ _ _ _ _ _, _ => False
  | .design a b, schedule =>
      GameFollows receiptVersion a schedule ∧ GameFollows receiptVersion b schedule
  | .surprise a b, .surprise sa sb =>
      GameFollows receiptVersion a sa ∧ GameFollows receiptVersion b sb
  | .surprise _ _, _ => False

def PolicyFollows {W O G : Type} {m : Nat → Prop}
    (receiptVersion : QualifiedRound W O G → Nat) {s : Gov} :
    @Policy W O G m s → ExternalSchedule W G → Prop
  | .done _, .done => True
  | .done _, _ => False
  | .step e r _ _ _ _ _ t, .round c rest =>
      reportedContract receiptVersion (e,r) = c ∧ PolicyFollows receiptVersion t rest
  | .step _ _ _ _ _ _ _ _, _ => False
  | .surprise a b, .surprise sa sb =>
      PolicyFollows receiptVersion a sa ∧ PolicyFollows receiptVersion b sb
  | .surprise _ _, _ => False

theorem implements_follows_external {W O G : Type} {m : Nat → Prop} {s : Gov}
    {receiptVersion : QualifiedRound W O G → Nat}
    {g : @CheckedGame W O G m s} {p : @Policy W O G m s}
    {schedule : ExternalSchedule W G}
    (hi : Implements p g) (hf : GameFollows receiptVersion g schedule) :
    PolicyFollows receiptVersion p schedule := by
  induction hi generalizing schedule with
  | done s => cases schedule <;> simp_all [GameFollows,PolicyFollows]
  | step hi ih =>
      cases schedule <;> simp_all [GameFollows,PolicyFollows]
  | left hi ih =>
      exact ih hf.1
  | right hi ih =>
      exact ih hf.2
  | surprise _ _ ia ib =>
      cases schedule <;> simp_all [GameFollows,PolicyFollows]

-- Boolean paths are only external surprise choices. They never encode the
-- optimizer's design choices. A complete trace cannot stop at a round or
-- skip an announced surprise. This is a finite schedule, not online synthesis.
def scheduleTrace {W G : Type} :
    ExternalSchedule W G → List Bool → Option (List (ExternalContract W G))
  | .done, [] => some []
  | .done, _::_ => none
  | .round c rest, path => (scheduleTrace rest path).map (c :: ·)
  | .surprise a _, false::path => scheduleTrace a path
  | .surprise _ b, true::path => scheduleTrace b path
  | .surprise _ _, [] => none

def policyTrace {W O G : Type} {m : Nat → Prop} {s : Gov} :
    @Policy W O G m s → List Bool → Option (List (Event × QualifiedRound W O G))
  | .done _, [] => some []
  | .done _, _::_ => none
  | .step e r _ _ _ _ _ t, path => (policyTrace t path).map ((e,r) :: ·)
  | .surprise a _, false::path => policyTrace a path
  | .surprise _ b, true::path => policyTrace b path
  | .surprise _ _, [] => none

theorem policy_trace_follows_external {W O G : Type} {m : Nat → Prop} {s : Gov}
    {receiptVersion : QualifiedRound W O G → Nat}
    {p : @Policy W O G m s} {schedule : ExternalSchedule W G}
    (hf : PolicyFollows receiptVersion p schedule) (path : List Bool) :
    (policyTrace p path).map (List.map (reportedContract receiptVersion)) =
      scheduleTrace schedule path := by
  induction p generalizing schedule path with
  | done s =>
      cases schedule <;> cases path <;> simp_all [PolicyFollows,policyTrace,scheduleTrace]
  | step e r k he hl hm hr t ih =>
      cases schedule with
      | done => simp [PolicyFollows] at hf
      | surprise a b => simp [PolicyFollows] at hf
      | round c rest =>
          obtain ⟨hc,ht⟩ := hf
          have hi := ih ht path
          cases h : policyTrace t path with
          | none =>
              simp only [h, Option.map_none] at hi
              simp only [policyTrace, scheduleTrace, h,Option.map_none]
              rw [← hi]
              rfl
          | some trace =>
              simp only [h,Option.map_some] at hi
              simp only [policyTrace,scheduleTrace,h,Option.map_some,List.map_cons,hc]
              rw [← hi]
              simp [hc]
  | surprise a b ia ib =>
      cases schedule with
      | done => simp [PolicyFollows] at hf
      | round c rest => simp [PolicyFollows] at hf
      | surprise sa sb =>
          cases path with
          | nil => rfl
          | cons h path =>
              cases h
              · exact ia hf.1 path
              · exact ib hf.2 path

theorem outcome_has_external_path {W O G : Type} {m : Nat → Prop} {s t : Gov}
    {p : @Policy W O G m s} {es : List (Event × QualifiedRound W O G)}
    (h : Outcome p es t) : ∃ path, policyTrace p path = some es := by
  induction h with
  | done s => exact ⟨[],rfl⟩
  | step _ ih =>
      obtain ⟨path,hp⟩ := ih
      exact ⟨path,by simp [policyTrace,hp]⟩
  | left _ ih =>
      obtain ⟨path,hp⟩ := ih
      exact ⟨false::path,hp⟩
  | right _ ih =>
      obtain ⟨path,hp⟩ := ih
      exact ⟨true::path,hp⟩

theorem external_path_has_outcome {W O G : Type} {m : Nat → Prop} {s : Gov}
    {p : @Policy W O G m s} {es : List (Event × QualifiedRound W O G)}
    (path : List Bool) (h : policyTrace p path = some es) :
    ∃ t, Outcome p es t := by
  induction p generalizing es path with
  | done s =>
      cases path with
      | nil =>
          simp [policyTrace] at h
          subst es
          exact ⟨s,.done s⟩
      | cons _ _ => simp [policyTrace] at h
  | step e r k he hl hm hr t ih =>
      cases hp : policyTrace t path with
      | none => simp [policyTrace,hp] at h
      | some rest =>
          simp [policyTrace,hp] at h
          subst es
          obtain ⟨endState, ho⟩ := ih path hp
          exact ⟨endState,.step ho⟩
  | surprise a b ia ib =>
      cases path with
      | nil => simp [policyTrace] at h
      | cons x path =>
          cases x
          · obtain ⟨endState, ho⟩ := ia path h
            exact ⟨endState,.left ho⟩
          · obtain ⟨endState, ho⟩ := ib path h
            exact ⟨endState,.right ho⟩

-- For the SAME external history, all feasible policies of all checked
-- candidate trees under the one fixed contract schedule see the same full
-- scope/authorization/version/goal sequence. This conclusion is not an
-- assumption about policy outcomes: it follows by structural checking.
theorem same_external_history_same_contracts {W O G : Type} {m : Nat → Prop} {s : Gov}
    {receiptVersion : QualifiedRound W O G → Nat}
    {p q : @Policy W O G m s} {schedule : ExternalSchedule W G}
    (hp : PolicyFollows receiptVersion p schedule)
    (hq : PolicyFollows receiptVersion q schedule)
    (path : List Bool) :
    (policyTrace p path).map (List.map (reportedContract receiptVersion)) =
    (policyTrace q path).map (List.map (reportedContract receiptVersion)) :=
  (policy_trace_follows_external hp path).trans
    (policy_trace_follows_external hq path).symm

-- The economic entry point admits only a checked problem for the external
-- schedule. In particular, a cheaper mismatching design child makes the
-- candidate tree inadmissible instead of making the target cheaper.
structure FixedProblem {W O G : Type}
    (receiptVersion : QualifiedRound W O G → Nat)
    (semantic : Nat → W → Prop)
    (schedule : ExternalSchedule W G) (m : Nat → Prop) (s : Gov) where
  game : @CheckedGame W O G m s
  follows : GameFollows receiptVersion game schedule
  aligned : GameAligned semantic game
  initialMandatory : Includes m s.scope

def fixedValue {W O G : Type}
    {receiptVersion : QualifiedRound W O G → Nat}
    {semantic : Nat → W → Prop}
    {schedule : ExternalSchedule W G} {m : Nat → Prop} {s : Gov}
    (problem : FixedProblem receiptVersion semantic schedule m s) : Option Nat :=
  robust (erase problem.game)

theorem fixed_value_exact {W O G : Type}
    {receiptVersion : QualifiedRound W O G → Nat}
    {semantic : Nat → W → Prop}
    {schedule : ExternalSchedule W G} {m : Nat → Prop} {s : Gov}
    (problem : FixedProblem receiptVersion semantic schedule m s) {b : Nat}
    (h : fixedValue problem = some b) :
    ∃ p : @Policy W O G m s, Implements p problem.game ∧ worst p = b ∧
      PolicyFollows receiptVersion p schedule ∧
      (∀ q : @Policy W O G m s, Implements q problem.game → b ≤ worst q) ∧
      (∀ es t, Outcome p es t →
        Includes m t.scope ∧
        (∀ i, s.pending i → (∀ e ∈ es, ¬ e.1.dischargeValid i) → t.pending i) ∧
        (∀ x ∈ es, Sufficient x.2.live x.2.obs x.2.goal ∧
          (∃ w, x.2.live w) ∧ (∀ q, x.2.chosen q ↔ x.1.required q)) ∧
        ∃ path, scheduleTrace schedule path =
          some (es.map (reportedContract receiptVersion))) := by
  obtain ⟨p,hp,hw⟩ := exact_optimal_policy_cost h
  have hf := implements_follows_external hp problem.follows
  refine ⟨p,hp,hw,hf,?_,?_⟩
  · intro q hq
    exact (robust_attained h).2 (worst q) (implements_budget hq)
  · intro es t ho
    have hc := all_policy_outcomes_certified ho
    have hi := certified_history_invariant hc problem.initialMandatory
    refine ⟨hi.1,?_,hi.2,?_⟩
    · intro i hold no
      apply pending_until_valid_discharge (certified_to_history hc) i hold
      intro e he
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
      exact no x hx
    · obtain ⟨path,hpath⟩ := outcome_has_external_path ho
      have htrace := policy_trace_follows_external hf path
      rw [hpath] at htrace
      exact ⟨path,htrace.symm⟩

theorem fixed_infeasible {W O G : Type}
    {receiptVersion : QualifiedRound W O G → Nat}
    {semantic : Nat → W → Prop}
    {schedule : ExternalSchedule W G} {m : Nat → Prop} {s : Gov}
    (problem : FixedProblem receiptVersion semantic schedule m s)
    (h : fixedValue problem = none) :
    ∀ p : @Policy W O G m s, ¬ Implements p problem.game := by
  intro p hp
  exact robust_infeasible h (worst p) (implements_budget hp)

theorem mismatching_tree_rejected {W O G : Type} {m : Nat → Prop} {s : Gov}
    {receiptVersion : QualifiedRound W O G → Nat}
    {semantic : Nat → W → Prop}
    {schedule : ExternalSchedule W G} {g : @CheckedGame W O G m s}
    (h : ¬ GameFollows receiptVersion g schedule) :
    ¬ ∃ problem : FixedProblem receiptVersion semantic schedule m s, problem.game = g := by
  rintro ⟨p,hp⟩
  exact h (hp ▸ p.follows)

-- A certified history carries the local evidence and mandatory-scope
-- obligations. Recover them rather than treating facts as automatically
-- certified.
theorem certified_round_obligations {W O G : Type} {m : Nat → Prop} {s t : Gov}
    {es : List (Event × QualifiedRound W O G)}
    (h : CertifiedHistory m s es t) :
    ∀ x ∈ es, RoundOK x.2 ∧ x.2.mandatory = m := by
  induction h with
  | nil => simp
  | cons he hl hm hr _ ih =>
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with hx | hx
      · subst x
        exact ⟨hr,hm⟩
      · exact ih x hx

-- End-to-end connection to the original four-verdict semantics on EACH
-- required claim in a nonempty observation cell of a feasible policy. This
-- is not a business-success conclusion or a substitute for execution rights.
theorem fixed_policy_mandatory_verdict {W O G : Type} {m : Nat → Prop} {s t : Gov}
    {receiptVersion : QualifiedRound W O G → Nat}
    {semantic : Nat → W → Prop} {schedule : ExternalSchedule W G}
    (problem : FixedProblem receiptVersion semantic schedule m s)
    {p : @Policy W O G m s}
    (hp : Implements p problem.game)
    {es : List (Event × QualifiedRound W O G)} (ho : Outcome p es t)
    (round : Event × QualifiedRound W O G) (inTrace : round ∈ es)
    (q : Nat) (hq : m q) (x : O)
    (hne : ∃ w, GoalResolution.observedCell round.2.live round.2.obs x w) :
    round.2.chosen q ∧
      (AssuranceEconomics.AssetLifecycle.Meaning
        (GoalResolution.observedCell round.2.live round.2.obs x) (semantic q) .pass ∨
       AssuranceEconomics.AssetLifecycle.Meaning
        (GoalResolution.observedCell round.2.live round.2.obs x) (semantic q) .fail) := by
  have hc := certified_round_obligations (all_policy_outcomes_certified ho) round inTrace
  have ha := outcome_alignment ho (implements_alignment hp problem.aligned) round inTrace
  exact GoalResolution.qualified_mandatory_assertion_decided hc.1 ha q
    (hc.2 ▸ hq) x hne

-- Toy fixtures are fixed by this test, not proposed normatively. Every raw
-- step is authorized and sufficient under its own declared input; the
-- additional fixed-contract check nevertheless rejects a changed objective.
namespace FixedContractFixture
def mandatory : Nat → Prop := fun q => q = 0
def externalScope : Nat → Prop := fun q => q = 0 ∨ q = 1
def fixtureState : Gov := ⟨externalScope, fun _ => False⟩
def fixtureEvent (scope : Nat → Prop) : Event :=
  ⟨scope, True, fun _ => False, fun _ => False, fun _ => False⟩
def fixtureRound (scope : Nat → Prop) (g : Bool → Bool) :
    QualifiedRound Bool Bool Bool :=
  ⟨fun _ => True, fun _ => True, id, g, True, True, scope, scope, mandatory⟩
def fixtureStep (scope : Nat → Prop) (g : Bool → Bool) (cost : Nat)
    (hm : Includes mandatory scope) :
    @CheckedGame Bool Bool Bool mandatory fixtureState :=
  .step (fixtureEvent scope) (fixtureRound scope g) cost
    ⟨hm,Or.inr trivial,fun _ f => f⟩ rfl rfl
    ⟨trivial,trivial,⟨true,trivial⟩,fun _ h => h,
      fun _ _ _ _ he => congrArg g he,hm,fun _ => Iff.rfl⟩
    (.done (advance fixtureState (fixtureEvent scope)))
def receiptVersion (_ : QualifiedRound Bool Bool Bool) : Nat := 7
def schedule : ExternalSchedule Bool Bool :=
  .round ⟨7,externalScope,True,id⟩ .done
def correct : @CheckedGame Bool Bool Bool mandatory fixtureState :=
  fixtureStep externalScope id 5 (fun _ h => Or.inl h)
def wrongScope : @CheckedGame Bool Bool Bool mandatory fixtureState :=
  fixtureStep mandatory id 1 (fun _ h => h)
def wrongMeaning : @CheckedGame Bool Bool Bool mandatory fixtureState :=
  fixtureStep externalScope (fun _ => true) 1 (fun _ h => Or.inl h)

theorem fixture_correct_matches : GameFollows receiptVersion correct schedule := by
  exact ⟨rfl,trivial⟩

theorem fixture_raw_cheaper_scope : robust (erase (.design correct wrongScope)) = some 1 := by
  rfl

theorem fixture_scope_rejected :
    ¬ GameFollows receiptVersion (.design correct wrongScope) schedule := by
  intro h
  have he : mandatory = externalScope := congrArg ExternalContract.required h.2.1
  have h1 : externalScope 1 := Or.inr rfl
  rw [← he] at h1
  simp [mandatory] at h1

theorem fixture_meaning_rejected :
    ¬ GameFollows receiptVersion (.design correct wrongMeaning) schedule := by
  intro h
  have he : (fun _ : Bool => true) = id := congrArg ExternalContract.signature h.2.1
  have hb := congrFun he false
  contradiction

theorem fixture_wrong_version_rejected :
    ¬ GameFollows (fun _ => 8) correct schedule := by
  intro h
  have hv : (8 : Nat) = 7 := congrArg ExternalContract.version h.1
  omega

theorem fixture_early_completion_rejected :
    ¬ GameFollows receiptVersion (.done (W:=Bool) (O:=Bool) (G:=Bool)
      (m:=mandatory) fixtureState) schedule := by
  simp [GameFollows,schedule]

def semantic (_ : Nat) (b : Bool) : Prop := b = true
def fixed : FixedProblem receiptVersion semantic schedule mandatory fixtureState :=
  ⟨correct,fixture_correct_matches,
    ⟨fun _ _ _ _ _ _ h => by cases h; exact Iff.rfl,trivial⟩,
    fun _ h => Or.inl h⟩

theorem fixture_fixed_optimum : fixedValue fixed = some 5 := rfl

theorem fixture_different_scope_not_admissible :
    ¬ ∃ problem : FixedProblem receiptVersion semantic schedule mandatory fixtureState,
      problem.game = .design correct wrongScope :=
  mismatching_tree_rejected fixture_scope_rejected

-- Legitimate alternatives use exactly the same fixed frame. A changed frame
-- can occur only as a branch of the externally declared surprise schedule.
def sameContractAlternative : @CheckedGame Bool Bool Bool mandatory fixtureState :=
  fixtureStep externalScope id 3 (fun _ h => Or.inl h)

theorem fixture_same_contract_choice_allowed :
    GameFollows receiptVersion (.design correct sameContractAlternative) schedule ∧
      robust (erase (.design correct sameContractAlternative)) = some 3 := by
  exact ⟨⟨fixture_correct_matches,⟨rfl,trivial⟩⟩,rfl⟩

def changedSchedule : ExternalSchedule Bool Bool :=
  .round ⟨7,mandatory,True,id⟩ .done

theorem fixture_external_change_allowed :
    GameFollows receiptVersion (.surprise correct wrongScope)
      (.surprise schedule changedSchedule) ∧
      robust (erase (.surprise correct wrongScope)) = some 5 := by
  exact ⟨⟨fixture_correct_matches,⟨rfl,trivial⟩⟩,rfl⟩

theorem fixture_external_change_cannot_be_choice :
    ¬ GameFollows receiptVersion (.design correct wrongScope)
      (.surprise schedule changedSchedule) := by
  intro h
  exact h.1

theorem fixture_wrong_authorization_rejected :
    ¬ GameFollows receiptVersion correct
      (.round ⟨7,externalScope,False,id⟩ .done) := by
  intro h
  have he : True = False := congrArg ExternalContract.changeAuthorized h.1
  exact Eq.mp he trivial

end FixedContractFixture
end Lifecycle

#print axioms BeaconAssetEconomics.Economics.cached_value
#print axioms BeaconAssetEconomics.Economics.equal_capability_no_exclusive_advantage
#print axioms BeaconAssetEconomics.Economics.first_period_peak_not_implied_by_total
#print axioms BeaconAssetEconomics.Economics.joint_break_even
#print axioms BeaconAssetEconomics.Economics.overlap_interaction
#print axioms BeaconAssetEconomics.Economics.recurrent_margin_after_overhead
#print axioms BeaconAssetEconomics.Economics.stationary_value
#print axioms BeaconAssetEconomics.Economics.strict_complementarity
#print axioms BeaconAssetEconomics.Economics.two_run_exact
#print axioms BeaconAssetEconomics.Economics.two_run_integrated_feasible
#print axioms BeaconAssetEconomics.Economics.two_run_single_features_infeasible
#print axioms BeaconAssetEconomics.Economics.two_run_value_formula
#print axioms BeaconAssetEconomics.Economics.union_saving_not_strictly_superadditive
#print axioms BeaconAssetEconomics.proof_qualification_not_authority
#print axioms BeaconAssetEconomics.reused_verdict_same_as_direct
#print axioms GoalResolution.additional_resolution_can_cost_more
#print axioms GoalResolution.exact_pareto_replay
#print axioms GoalResolution.net_gain_iff
#print axioms GoalResolution.no_common_argmin_strict
#print axioms GoalResolution.pareto_bounds_preserved
#print axioms GoalResolution.proxy_design_frontier
#print axioms GoalResolution.same_capability_same_optimum
#print axioms GoalResolution.simultaneous_strict_pareto
#print axioms GoalResolution.split_feasible
#print axioms GoalResolution.split_opens_choice
#print axioms GoalResolution.subcell_cost_mono
#print axioms GoalResolution.subcell_gap_iff
#print axioms Lifecycle.all_policy_outcomes_certified
#print axioms Lifecycle.beacon_single_class_no_measurement
#print axioms Lifecycle.branch_order_example
#print axioms Lifecycle.can_mono
#print axioms Lifecycle.causal_choice_preserves
#print axioms Lifecycle.certified_owner
#print axioms Lifecycle.certified_policy_exists
#print axioms Lifecycle.certified_to_history
#print axioms Lifecycle.design_choice_dominated
#print axioms Lifecycle.exact_optimal_policy_cost
#print axioms Lifecycle.full_goal_continuity
#print axioms Lifecycle.implements_alignment
#print axioms Lifecycle.implements_budget
#print axioms Lifecycle.invariant_all_horizons
#print axioms Lifecycle.matured_robust_cost
#print axioms Lifecycle.net_maturity_budget
#print axioms Lifecycle.no_continuation_if_blocked
#print axioms Lifecycle.no_waste_lex
#print axioms Lifecycle.optimal_certified_policy
#print axioms Lifecycle.outcome_alignment
#print axioms Lifecycle.pre_mono
#print axioms Lifecycle.robust_attained
#print axioms Lifecycle.robust_exact
#print axioms Lifecycle.robust_infeasible
#print axioms Lifecycle.simulation_preserves_budget
#print axioms Lifecycle.stabilized_kernel
#print axioms Lifecycle.strict_design_frontier
#print axioms Lifecycle.viability_decreases
#print axioms Lifecycle.within_both
#print axioms Lifecycle.within_decide
#print axioms Lifecycle.within_pay
#print axioms Lifecycle.worst_only_can_hide_waste
#print axioms Lifecycle.zero_cost_redundancy_tie

-- New fixed-contract declarations.
#print axioms Lifecycle.implements_follows_external
#print axioms Lifecycle.policy_trace_follows_external
#print axioms Lifecycle.outcome_has_external_path
#print axioms Lifecycle.external_path_has_outcome
#print axioms Lifecycle.same_external_history_same_contracts
#print axioms Lifecycle.fixed_value_exact
#print axioms Lifecycle.fixed_infeasible
#print axioms Lifecycle.mismatching_tree_rejected
#print axioms Lifecycle.certified_round_obligations
#print axioms Lifecycle.fixed_policy_mandatory_verdict
#print axioms Lifecycle.FixedContractFixture.fixture_correct_matches
#print axioms Lifecycle.FixedContractFixture.fixture_raw_cheaper_scope
#print axioms Lifecycle.FixedContractFixture.fixture_scope_rejected
#print axioms Lifecycle.FixedContractFixture.fixture_meaning_rejected
#print axioms Lifecycle.FixedContractFixture.fixture_wrong_version_rejected
#print axioms Lifecycle.FixedContractFixture.fixture_early_completion_rejected
#print axioms Lifecycle.FixedContractFixture.fixture_fixed_optimum
#print axioms Lifecycle.FixedContractFixture.fixture_different_scope_not_admissible
#print axioms Lifecycle.FixedContractFixture.fixture_same_contract_choice_allowed
#print axioms Lifecycle.FixedContractFixture.fixture_external_change_allowed
#print axioms Lifecycle.FixedContractFixture.fixture_external_change_cannot_be_choice
#print axioms Lifecycle.FixedContractFixture.fixture_wrong_authorization_rejected

/-! Audit all trusted declarations in the combined extension namespaces and
every local safe kernel declaration (including generated helpers). Imported
base proofs have independent audits. Compiler-only unsafe declarations are
not trusted proof dependencies. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  let mut theorems := 0
  let mut localChecked := 0
  let mut localTheorems := 0
  for (name, _) in env.constants.toList do
    let localDecl := (env.getModuleIdxFor? name).isNone
    if localDecl || ["BeaconAssetEconomics.", "Lifecycle.", "GoalResolution."].any
        (fun pre => name.toString.startsWith pre) then
      match env.checked.get.find? name with
      | none => pure ()
      | some info =>
        unless info.isUnsafe do
          match info with
          | .axiomInfo _ => throwError "Project axiom declaration is forbidden: {name}"
          | .thmInfo _ =>
              theorems := theorems + 1
              if localDecl then localTheorems := localTheorems + 1
          | _ => pure ()
          for ax in (← collectAxioms name) do
            unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
              throwError "Unapproved axiom dependency: {name} -> {ax}"
          checked := checked + 1
          if localDecl then localChecked := localChecked + 1
  if localTheorems == 0 then throwError "Empty extension audit"
  logInfo m!"LIFECYCLE EXTENSION AUDIT PASSED: {localTheorems} local theorems; {localChecked} local safe declarations; {theorems} combined theorems; {checked} combined safe declarations."
