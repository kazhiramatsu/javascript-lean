import Test262TemporalWeekGridValue
import ObjectCountedLoopRun

/-!
Check exactly the inclusive interval, including the final iteration. An invalid lower bound cannot earn an empty loop certificate. Every block targets the same listed getter.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWeekGrid
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalAccessor (Site Source Realm Live Lookup Converted Obtained)
open Projection (Scalar)
open TemporalLex (Reader take word string endTest)
open GeneratorMeta (key V ascii)
variable {S : Type} {w u t z : World S} {i j : ObjectId} {s : Site} {r : Realm}
  {a : Row} {b : Block} {l : Loop} {p : Program} {x : Receiver} {v y : Payload}
  {strict : Bool} {k : Nat}

def checkLoop (s : Site) (l : Loop) :=
  decide (l.initial ≤ l.last ∧ l.last+1 ≤ 2^53 ∧ l.extra+l.last ≤ 2^53 ∧
    l.expect.get l.last ≤ 2^53) &&
    CountedLoop.checks (fun k => correct s (l.atIndex k)) l.initial (l.last+1-l.initial)

def checkBlock (s : Site) : Block → Bool
  | .once row => correct s row
  | .count loop => checkLoop s loop

def check (p : Program) :=
  TemporalGetter.registered p.site.field (TemporalAPI.getters p.site.family.name) &&
    p.blocks.all (checkBlock p.site)

structure CheckedLoop (s : Site) (l : Loop) : Prop where
  start : l.initial ≤ l.last
  limit : l.last+1 ≤ 2^53
  day : l.extra+l.last ≤ 2^53
  result : l.expect.get l.last ≤ 2^53
  all : ∀ k, l.initial ≤ k → k ≤ l.last → Valid s (l.atIndex k)

theorem checkedLoop (ok : checkLoop s l = true) : CheckedLoop s l := by
  rw [checkLoop,Bool.and_eq_true,decide_eq_true_eq] at ok
  have rows := CountedLoop.checks_iff.mp ok.2
  rw [Nat.add_sub_of_le (Nat.le_trans ok.1.1 (Nat.le_succ _))] at rows
  exact ⟨ok.1.1,ok.1.2.1,ok.1.2.2.1,ok.1.2.2.2,fun k lo hi => valid (rows k lo (Nat.lt_succ_of_le hi))⟩

inductive Accepted (s : Site) : Block → Prop where
  | once {a : Row} : Valid s a → Accepted s (.once a)
  | count {l : Loop} : CheckedLoop s l → Accepted s (.count l)

theorem acceptedBlock (ok : checkBlock s b = true) : Accepted s b := by
  cases b with
  | once => exact .once (valid ok)
  | count => exact .count (checkedLoop ok)

structure Checked (p : Program) : Prop where
  listed : p.site.field ∈ TemporalAPI.getters p.site.family.name
  rows : ∀ b, b ∈ p.blocks → Accepted p.site b

theorem acceptedList {bs : List Block} (ok : bs.all (checkBlock s) = true) :
    ∀ b, b ∈ bs → Accepted s b := by
  induction bs with
  | nil => intro _ m; cases m
  | cons b bs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    intro _ m
    cases m with
    | head => exact acceptedBlock ok.1
    | tail _ h => exact ih ok.2 _ h

theorem checked (ok : check p = true) : Checked p := by
  rw [check,Bool.and_eq_true] at ok
  exact ⟨TemporalGetter.member ok.1,acceptedList ok.2⟩

end JsProof.Test262.TemporalWeekGrid
