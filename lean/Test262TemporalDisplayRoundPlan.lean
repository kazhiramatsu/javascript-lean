import ObjectTemporalDisplayRoundResult
import Test262TemporalDisplayUnits
import Test262TemporalFractionalDigits

/-!
Read each field in the method's specified order, stopping on any
invalid option. Decimal precision can be supplied by either option.
Non-default annotations and explicit time zones are outside this fragment.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayRound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live Ready Caught)
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Entries Bag Pristine Seen)
open TemporalStringPrecision (Query Saved Observed Bound bound site)
open Objects.Temporal.Options (Field Measure Step)
open Objects.Temporal.DisplayRound
open TemporalDisplayPlural (Built build str)
open TemporalDisplayUnits (Context)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open GeneratorMeta (key V ascii)
open Rounding (Mode)
variable {v : Payload} {s x y : Text} {xs : List Text} {f : Family}
variable {S : Type} {r : Realm} {fn i j k m a : ObjectId} {w t z h : World S}
variable {strict : Bool} {b : Bag} {n : Nat} {mode : Mode}

def permitted (b : Bag) : Step → Bool
  | .get .fractionalSecondDigits =>
    decide (TemporalFractionalDigits.decision b (.get .fractionalSecondDigits) = .next)
  | step => TemporalStringPrecision.permitted b step

def defaults (b : Bag) : Bool :=
  [Field.calendarName,.timeZone,.timeZoneName,.offset].all fun k => decide (b.lookup k = .undef)

def rounding (b : Bag) : Option Mode :=
  match b.lookup .roundingMode with
  | .primitive .undef => some .trunc
  | .primitive (.text s) => Rounding.readMode s
  | _ => none

def usePlan (plan : List Step) (b : Bag) :=
  [Field.fractionalSecondDigits,.smallestUnit,.roundingMode].all (fun k => plan.contains (.get k)) &&
    defaults b && b.supplied && plan.all (permitted b)

structure Call where
  bag : Bag
  expected : Option Text
  deriving Lean.ToExpr

def Call.check (v : Payload) (q : Call) :=
  (Options.readOrder .display v.family).any fun plan =>
    usePlan plan q.bag && (rounding q.bag).any fun m =>
      match TemporalFractionalDigits.layout q.bag with
      | some (.fixed n) => decide (n ≤ 9) && confirm m n v q.expected
      | _ => false

inductive ReadList (w : World S) (j : ObjectId) (b : Bag) : List Step → Prop where
  | nil : ReadList w j b []
  | cons {s ss} : TemporalStringPrecision.inspected w j b s → permitted b s = true →
      ReadList w j b ss → ReadList w j b (s::ss)

theorem inspected {plan} (seen : ∀ k, Seen w j b k)
    (ok : List.all plan (permitted b) = true) : ReadList w j b plan := by
  induction plan with
  | nil => exact .nil
  | cons s ss ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    refine .cons ?_ one (ih rest)
    cases s
    · apply seen
    · trivial

variable {q : Call}

structure Resolved (w : World S) (j : ObjectId) (v : Payload) (q : Call) : Prop where
  reads : ∃ plan, Options.readOrder .display v.family = some plan ∧
    usePlan plan q.bag = true ∧ ReadList w j q.bag plan
  calculated : ∃ m n, rounding q.bag = some m ∧
    TemporalFractionalDigits.layout q.bag = some (.fixed n) ∧ n ≤ 9 ∧
    (∃ ns, Rounding.step (unit n) = some ns ∧ 0 < increment n ∧
      increment n * ns = FractionalDigits.step n) ∧ Answer m n v q.expected

theorem resolved (seen : ∀ k, Seen w j q.bag k)
    (ok : q.check v = true) : Resolved w j v q := by
  unfold Call.check at ok
  cases order : Options.readOrder .display v.family with
  | none => rw [order] at ok; cases ok
  | some plan =>
    rw [order] at ok
    obtain ⟨ready,ok⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨⟨plan,order,ready,inspected seen (Bool.and_eq_true_iff.mp ready).2⟩,?_⟩
    cases rule : rounding q.bag with
    | none => rw [rule] at ok; cases ok
    | some m =>
      rw [rule] at ok
      dsimp only [Option.any] at ok
      split at ok
      · next n hit =>
        obtain ⟨le,result⟩ := Bool.and_eq_true_iff.mp ok
        exact ⟨m,n,rfl,hit,of_decide_eq_true le,quantum (of_decide_eq_true le),confirmed result⟩
      · cases ok

end JsProof.Test262.TemporalDisplayRound
