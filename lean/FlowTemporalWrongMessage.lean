import FlowTemporalWrongTag

/-!
The message expression is evaluated before invoking the tested method.
On the modeled display path no function accepts a nonempty exotic hint
list. Successful conversion therefore observes an absent exotic hook,
then either toString or valueOf, then the tag on the same receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrongComposition
open Objects Objects.Temporal TemporalWrong
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Part Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open Like (Target Route)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v opt : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j fn getter ctor : ObjectId} {a : Attempt}
  {strict dynamic enabled : Bool} {p : TemporalWrong.Program} {g : Group}
  {route : Route} {target : Target} {k : Part} {fields : List Part} {fault : Fault}
  {xs ys : List Attempt} {vs : List V} {rows : List Row} {label : Text}


open TemporalWorld (ReadsAt refuse)
open Conversion (Attempts toStringKey valueOfKey)

def Method (w : World S) (i fn : ObjectId) :=
  ReadsAt 2 w i toStringKey (.object fn) ∨
  (∃ method, ReadsAt 2 w i toStringKey method ∧ method ≠ .object fn) ∧
    ReadsAt 2 w i valueOfKey (.object fn)

structure Message (w : World S) (i fn : ObjectId) : Prop where
  exotic : ∃ v, ReadsAt 2 w i (.symbol 1) v ∧ Conversion.Exotic.absent v = true
  method : Method w i fn
  tag : Tag w i (str "[object Object]")

theorem ordinary_message (ok : Conversion.Ordinary (display fn refuse) w.heap i .string
    (.normal (str "[object Object]"),w.heap)) :
    Method w i fn ∧ Tag w i (str "[object Object]") := by
  rcases ok.accepted with first | ⟨mid,miss,next⟩
  · obtain ⟨_,hit,tag⟩ := accepted (w:=w) first
    exact ⟨.inl hit,tag⟩
  · obtain ⟨rfl,missed⟩ := skipped (w:=w) miss
    obtain ⟨_,hit,tag⟩ := accepted (w:=w) next
    exact ⟨.inr ⟨missed,hit⟩,tag⟩

theorem message_of (ok : Conversion.Exotic.FromObject (display fn refuse) 1 w.heap i (some .string)
    (.normal (str "[object Object]"),w.heap)) : Message w i fn := by
  generalize eq : (Completion.normal (str "[object Object]"),w.heap) = result at ok
  cases ok with
  | fallback read absent converted =>
    cases eq
    obtain ⟨rfl,seen⟩ := normal_read (w:=w) read
    obtain ⟨method,tag⟩ := ordinary_message (w:=w) converted
    exact ⟨⟨_,seen,absent⟩,method,tag⟩
  | called _ _ _ call =>
    dsimp only [display] at call
    rw [ite_eq_right (fun h => by cases h.2)] at call
    cases call
  | _ => cases eq

theorem accepted_call {name : Key} (seen : ReadsAt 2 w i name (.object fn))
    (tag : Tag w i (str "[object Object]")) (call : Calls S) :
    Attempts (display fn call) w.heap i name (.normal (some (str "[object Object]")),w.heap) :=
  .called (get_iff.mp (seen call)) (by exact decide_eq_true rfl) (tag_call tag call fn)

theorem message_call (ok : Message w i fn) (call : Calls S) :
    Conversion.Exotic.FromObject (display fn call) 1 w.heap i (some .string)
      (.normal (str "[object Object]"),w.heap) := by
  obtain ⟨⟨_,first,absent⟩,method,tag⟩ := ok
  refine .fallback (get_iff.mp (first call)) absent ?_
  rcases method with immediate | ⟨⟨v,skip,ne⟩,next⟩
  · exact .immediate (accepted_call immediate tag call)
  · have notCallable : (display fn call).callable w.heap v = false := decide_eq_false ne
    exact Conversion.Ordinary.fallback (hint:=.string) (i:=i)
      (second:=(.normal (some (str "[object Object]")),w.heap))
      (.skipped (get_iff.mp (skip call)) notCallable) (accepted_call next tag call)

theorem displayed_iff :
    Displayed w fn (.object i) ↔ w.internal i = none ∧ Message w i fn := by
  constructor
  · intro ok
    cases ok with
    | object empty all => exact ⟨empty,message_of (all refuse)⟩
  · exact fun ⟨slot,ok⟩ => .object slot (message_call ok)

end JsProof.Test262.TemporalWrongComposition
