import Test262TemporalInlineOptionsDuration

/-!
Recover explicit computation evidence for each admitted method. The
truth of a comparison is checked separately from its operands.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInlineOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live Fixture)
open TemporalTypes (Part Atom Stored Clean Bag)
open TemporalDefault (Expect Slot Amount)
open Constrain (Form)
open GeneratorMeta (ascii)
open TemporalTypes (scan admissible order validDuration duration)
open TemporalDefault (dateKeys patch initial)
open Constrain (finish Returned returned_iff)

variable {s : Subject} {a : Arguments} {o : Outcome} {b : Bag} {f : Family}
variable {p : Program} {z : Row} {x : Input} {v : Payload} {h : Bool}
variable {S : Type} {r : Realm} {w t u : World S} {i j n : ObjectId}

theorem method {op : TemporalInvalid.Op} {src : TemporalDefault.Source}
    (eq : source x op b = some src) :
    src.site = (Subject.member x op).site ∧ TemporalDefault.subject src = some (.instanceOf x) ∧
    src.bound = some (.record b) := by
  cases op <;> cases eq <;> exact ⟨rfl,rfl,rfl⟩

inductive Calculation : Subject → Arguments → Outcome → Prop where
  | fromBag {f : Family} {xs : Bag} {v : Payload} : Constructed f xs v → Calculation (.factory f) (.literal xs) (.fresh v)
  | method {x : Input} {op : TemporalInvalid.Op} {xs : Bag} {src : TemporalDefault.Source} {v : Payload} :
      source x op xs = some src → TemporalDefault.Computed v none src →
      Calculation (.member x op) (.literal xs) (.fresh v)
  | utc {x : Input} {d : Date} {t : Time} {v : Payload} :
      x.evaluate = some (.dateTime d t) → Returned .zonedDateTime ⟨d,t⟩ v →
      Calculation (.member x .toZonedDateTime) .utc (.fresh v)
  | compare {a b : Bag} {n : Int} : Fixed a → Fixed b → Ordered (ticks a) (ticks b) n →
      Calculation .compare (.durations a b) (.number n)

theorem zoned (ok : zone x = some v) :
    Calculation (.member x .toZonedDateTime) .utc (.fresh v) := by
  unfold zone at ok
  obtain ⟨value,eq,ok⟩ := Assign.bind_some_iff.mp ok
  cases value <;> try cases ok
  exact .utc eq (returned_iff.mp ok)

theorem calculated (ok : calculate s a = some o) : Calculation s a o := by
  cases s with
  | factory f =>
    cases a <;> try cases ok
    rename_i xs
    rw [calculate] at ok
    cases h : factory f xs <;> rw [h] at ok <;> cases ok
    exact .fromBag (constructed h)
  | member x op =>
    cases a with
    | literal xs =>
      rw [calculate] at ok
      obtain ⟨src,call,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨v,done,ok⟩ := Assign.bind_some_iff.mp ok
      cases ok
      exact .method call (TemporalDefault.computed done)
    | durations => cases op <;> cases ok
    | utc =>
      cases op <;> try cases ok
      rw [calculate] at ok
      cases h : zone x <;> rw [h] at ok <;> cases ok
      exact zoned h
  | compare =>
    cases a <;> try cases ok
    rw [calculate] at ok
    split at ok
    · rename_i good
      cases ok
      rw [Bool.and_eq_true] at good
      exact .compare (fixed good.1) (fixed good.2) (ordered _ _)
    · cases ok

end JsProof.Test262.TemporalInlineOptions
