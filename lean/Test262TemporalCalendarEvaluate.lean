import Test262TemporalCalendarValue

/-!
Evaluate the sample before the diagnostic text, then allocate a
fresh two-element array when a destructuring binding consumes it.
The value remains a witness for the same failure after later allocations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalCalendar
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

variable {S : Type} {r : Realm} {w u t : World S} {x : V}
  {field : Bool} {f : Fault} {i : ObjectId} {a : Sample} {env : CalendarId.Host}

theorem deniedScalar (env : CalendarId.Host) (w : World S) {d : Datum}
    (ok : accepts field f (.scalar d) = true) :
    Failure env w field (.primitive d) f := by
  cases d with
  | undef => simp only [accepts,kind,Bool.and_false] at ok; cases ok
  | text s =>
    rw [accepts,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
    rw [ok.1]
    exact .name (CalendarId.denied ok.2 env)
  | null | flag | number | big =>
    change ((field && decide (f = Fault.type)) && true) = true at ok
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ok.1.1,ok.1.2]
    exact .wrong (.primitive rfl)

theorem Make.failure (m : Make r w a x t) (ok : accepts field f a = true)
    (env : CalendarId.Host) : Failure env t field x f := by
  cases m with
  | scalar => exact deniedScalar env _ ok
  | symbol =>
    change (field && decide (f = Fault.type)) = true at ok
    rw [Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ok.1,ok.2]; exact .wrong .symbol
  | empty =>
    change (field && decide (f = Fault.type)) = true at ok
    rw [Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ok.1,ok.2]
    obtain ⟨_,node,slot,_⟩ := World.push_state w {prototype := some r.objectProto} none
    exact .wrong (.missing node slot)
  | duration made =>
    change (field && decide (f = Fault.type)) = true at ok
    rw [Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ok.1,ok.2]
    obtain ⟨v,_,valid,_,_,_,node,slot,_⟩ := made
    exact .wrong (.duration node slot valid.2.2.1)

structure Row where
  sample : Sample
  label : Option Text
  deriving Lean.ToExpr

open IntrinsicOwn (Reads)
open Assign (lengthKey indexKey)

def text (s : Text) : V := .primitive (.text s)
def pair (r : Realm) (v : V) (s : Text) :=
  Arrays.build (some r.arrayProto) 2 [some v,some (text s)]

inductive Wrap (r : Realm) (w : World S) (v : V) : Option Text → V → World S → Prop where
  | direct : Wrap r w v none v w
  | paired {s} : Arrays.literal (some r.arrayProto) [some v,some (text s)] = some (pair r v s) →
      Wrap r w v (some s) (.object w.heap.nodes.length) (w.push (pair r v s) none)

inductive Open (w : World S) (v : V) : Option Text → V → Prop where
  | direct : Open w v none v
  | paired {s i} : Reads w.heap i lengthKey (.primitive (.number (.ofNat 2))) →
      Reads w.heap i (indexKey 0) v → Reads w.heap i (indexKey 1) (text s) →
      Open w v (some s) (.object i)

theorem wrap (r : Realm) (w : World S) (v : V) (label : Option Text) :
    ∃ y t, Wrap r w v label y t ∧ (∀ z, t.extendsHeap z → Open z v label y) ∧ w.extendsHeap t := by
  cases label with
  | none => exact ⟨_,_,.direct,fun _ _ => .direct,World.unchanged _⟩
  | some s =>
    obtain ⟨_,node,_,ext⟩ := World.push_state w (pair r v s) none
    refine ⟨_,_,.paired rfl,?_,ext⟩
    intro z e
    have read := (e.2 _ _ node).1
    exact .paired (IntrinsicOwn.reads (w := true) (e := false) (c := false) read rfl)
      (IntrinsicOwn.reads (w := true) (e := true) (c := true) read rfl)
      (IntrinsicOwn.reads (w := true) (e := true) (c := true) read rfl)

end JsProof.Test262.TemporalCalendar
