import ObjectTemporalSubsecondShiftMove
import Test262TemporalDurationTables

/-!
The first group precedes the large local Number declaration. All calls must validate their argument before testing the receiver's range.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubsecondShift
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.SubsecondShift
open TemporalInvalid (Realm Site Live)
open TemporalDurationString (Ambient Expect agree Observed Stored Make allocate make_duration)
open TemporalDurationTables (site)
open TemporalTypes (Bag Part Clean durationKeys)
open TemporalBuiltin (Resolved resolved ValueSlot PrototypeSlot)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k l : ObjectId} {f : Family}
  {sub strict : Bool} {x y : Payload} {d : Duration} {big : Nat} {a : Term}

structure Query where
  term : Term
  expected : Option Expect
  deriving Lean.ToExpr

structure Program where
  start : Input
  next : Input
  sub : Bool
  big : Nat
  first : List Query
  middle : List Query
  last : List Query
  deriving Lean.ToExpr

def Program.family (p : Program) := p.start.family

def allowed : Family → Bool
  | .instant | .zonedDateTime | .dateTime | .time => true
  | _ => false

def delta (a : Term) (big : Nat) (sub : Bool) := (a.signed big sub).normalized

def agrees (n : Int) (x : Payload) : Option Expect → Bool
  | none => exceeds n x
  | some test => (move n x).any (fun y => agree (.object y) test)

def safeOnly (q : Query) := match q.term.amount with
  | .safe _ => true
  | _ => false

def accept (big : Nat) (sub : Bool) (x : Payload) (q : Query) :=
  supports q.term big sub && agrees (delta q.term big sub) x q.expected

def check (p : Program) : Bool :=
  allowed p.family && decide (p.next.family = p.family) &&
  decide (2^53 < p.big ∧ Resolution.field p.big = some (p.big : Int)) &&
  p.first.all safeOnly &&
  (p.start.evaluate.any fun x => p.first.all (accept p.big p.sub x) &&
    p.middle.all (accept p.big p.sub x)) &&
  p.next.evaluate.any (fun y => p.last.all (accept p.big p.sub y))

variable {n : Int} {q : Query} {e : Expect} {p : Program}

theorem success (ok : agrees n x (some e) = true) :
    ∃ y, Arrives n x y ∧ agree (.object y) e = true := by
  rw [agrees] at ok
  cases h : move n x with
  | none => rw [h] at ok; cases ok
  | some y =>
    rw [h] at ok
    exact ⟨y,arrives h,ok⟩

theorem exclusive (fail : agrees n x none = true) (ok : agrees n x (some e) = true) :
    False := by
  obtain ⟨_,hit,_⟩ := success ok
  exact Bool.false_ne_true (hit.within.symm.trans fail)

theorem known (ok : allowed f = true) (sub : Bool) : (site f sub).target.Listed := by
  apply TemporalBuiltin.listed
  cases f <;> try cases ok
  all_goals cases sub <;> decide

structure Checked (p : Program) (x y : Payload) : Prop where
  kind : allowed p.family = true
  first : p.start.Valid x
  last : p.next.Valid y
  same : p.next.family = p.family
  large : 2^53 < p.big
  precise : Resolution.Captured p.big p.big
  initial : p.first.all safeOnly = true
  one : p.first.all (accept p.big p.sub x) = true
  two : p.middle.all (accept p.big p.sub x) = true
  three : p.last.all (accept p.big p.sub y) = true

theorem checked (ok : check p = true) : ∃ x y, Checked p x y := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨kind,same⟩,large,precise⟩,safe⟩,one⟩,two⟩ := ok
  cases orig : p.start.evaluate <;> rw [orig] at one
  · cases one
  cases later : p.next.evaluate <;> rw [later] at two
  · cases two
  rw [Option.any_some,Bool.and_eq_true] at one
  exact ⟨_,_,kind,TemporalConstruct.valid orig,TemporalConstruct.valid later,same,large,
    Resolution.captured precise,safe,one.1,one.2,two⟩

end JsProof.Test262.TemporalSubsecondShift
