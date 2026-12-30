import Test262TemporalFractionalDigitsSettings

/-!
Every property get in a completed prefix uses ordinary lookup on
the actual options object. The stop constructor has no successor.
Only a fully checked plan can justify a successful text comparison.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFractionalDigits
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Options (Field Step Decision)
open Objects.Temporal.FractionalDigits (Layout Floor numeric Fixed matchesFixed)
open TemporalInvalid (Realm Site Live Caught)
open TemporalPrecision (Entries Bag Pristine Seen)
open TemporalStringPrecision (Saved site)
open TemporalLex (Reader take word string endTest)

def readAt (w : World S) (id : ObjectId) (b : Bag) : Step → Prop
  | .get k => Seen w id b k
  | .validate .. => True

inductive Trace (w : World S) (id : ObjectId) (b : Bag) : List Step → Option Layout → Prop where
  | done {p} : layout b = some p → Trace w id b [] (some p)
  | next {s ss result} : readAt w id b s → decision b s = .next → Trace w id b ss result →
      Trace w id b (s::ss) result
  | stop {s ss} : readAt w id b s → decision b s = .outOfRange → Trace w id b (s::ss) none

variable {S : Type} {w t : World S} {b : Bag} {f : Family} {j : ObjectId} {l : Option Layout}

theorem traversed (seen : ∀ k, Seen w j b k) {order}
    (ok : outcome b order = some l) : Trace w j b order l := by
  induction order with
  | nil =>
    rw [outcome] at ok
    cases eq : layout b <;> rw [eq] at ok <;> cases ok
    exact .done eq
  | cons s ss ih =>
    have read : readAt w j b s := by
      cases s with
      | get k => exact seen k
      | validate _ _ => exact True.intro
    rw [outcome] at ok
    cases eq : decision b s <;> rw [eq] at ok
    · exact .next read eq (ih ok)
    · cases ok; exact .stop read eq
    · cases ok

def Measured (w : World S) (j : ObjectId) (b : Bag) (f : Family) (l : Option Layout) :=
  ∃ plan, Options.readOrder .display f = some plan ∧ Trace w j b plan l

theorem measured_ok (seen : ∀ k, Seen w j b k) (ok : measured f b = some l) : Measured w j b f l := by
  unfold measured at ok
  cases eq : Options.readOrder .display f with
  | none => rw [eq] at ok; cases ok
  | some plan =>
    rw [eq] at ok
    refine ⟨_,eq,traversed seen ?_⟩
    cases gate : eligible plan b
    · simp only [Option.bind_eq_bind,Option.bind_some,gate,Bool.false_eq_true,guard] at ok
      cases ok
    · simp only [Option.bind_eq_bind,Option.bind_some,gate,guard] at ok
      exact ok

inductive Use where
  | direct
  | declare
  | update
  deriving Lean.ToExpr, DecidableEq

structure Query where
  bag : Bag
  expected : Option Text
  use : Use
  deriving Lean.ToExpr

def passed (v : Payload) : Option Text → Option Layout → Bool
  | none,none => true
  | some text,some p => render v text p
  | _,_ => false

def Query.test (q : Query) (v : Payload) : Bool :=
  (measured v.family q.bag).any (passed v q.expected)

def Query.args (q : Query) (j : ObjectId) : List V :=
  match q.bag with
  | .absent => []
  | .missing => [.undef]
  | _ => [.object j]

inductive Judged (v : Payload) : Option Text → Option Layout → Prop where
  | invalid : Judged v none none
  | same {s p} : Displayed v s p → Judged v (some s) (some p)

theorem judged {v s p} (ok : passed v s p = true) : Judged v s p := by
  cases s <;> cases p
  · exact .invalid
  · cases ok
  · cases ok
  · exact .same (displayed ok)

end JsProof.Test262.TemporalFractionalDigits
