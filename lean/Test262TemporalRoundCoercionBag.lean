import Test262TemporalRoundCoercionResult

/-!
Split the actual reads of the options bag at ToNumber. Duration reads largestUnit and relativeTo first. Only successful increments reach the mode and unit.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRoundCoercion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Enters MemberLookup)
open TemporalPrecision (Seen Bag)
open TemporalStepRound (Expected Matches matchesResult matched)
open TemporalRound (Point Held Created)
open TemporalCoercion (Context Provided Numeric InputCase casesInOrder Stopped)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalRoundUnits (Added)
open GeneratorMeta (V ascii key)

variable {S : Type} {r : Realm} {e : TypeErrorInfo} {w t u v z : World S}
  {i j k fn : ObjectId} {p : Point} {y : Payload} {c : InputCase}
  {strict : Bool} {x : V}
variable {a : Answers} {out : Except Fault Payload}

def options (a : Answers) (x : V) : Bag :=
  .literal [(.roundingIncrement,x),(.smallestUnit,.primitive (.text a.unit))]

def earlier (f : Family) : List Options.Step :=
  if f = .duration then [.get .largestUnit,.get .relativeTo] else []

def order (f : Family) :=
  ∃ g, Options.readOrder .round f = some (earlier f ++ Options.roundTime g)

theorem order_of_some {f : Family} (h : (Options.readOrder .round f).isSome = true) :
    order f := by
  cases f <;> first | exact ⟨_,rfl⟩ | cases h

structure Before (f : Family) (w : World S) (j : ObjectId) (a : Answers) (x : V) : Prop where
  duration : f = .duration →
    Seen w j (options a x) .largestUnit ∧ (options a x).lookup .largestUnit = .undef ∧
    Seen w j (options a x) .relativeTo ∧ (options a x).lookup .relativeTo = .undef
  amount : Seen w j (options a x) .roundingIncrement
  value : (options a x).lookup .roundingIncrement = x

structure After (w : World S) (j : ObjectId) (a : Answers) (x : V) : Prop where
  mode : Seen w j (options a x) .roundingMode
  defaultMode : (options a x).lookup .roundingMode = .undef
  unit : Seen w j (options a x) .smallestUnit
  selected : (options a x).lookup .smallestUnit = .primitive (.text a.unit)

inductive Finish (r : Realm) (e : TypeErrorInfo) (p : Point) (w : World S)
    (j : ObjectId) (a : Answers) (x : V) : Except Fault Payload → World S → Prop where
  | stop {z : World S} : TemporalTypes.Caught r e w z f → Finish r e p w j a x (.error f) z
  | ok {z : World S} {y : Payload} {k : ObjectId} : After w j a x →
      Created r w ⟨y,p.offset⟩ k z → Held r z ⟨y,p.offset⟩ k →
      Finish r e p w j a x (.ok y) z

theorem finish (h : Context r e p.site fn w)
    (node : w.heap.node j = some ((options a x).object r fn))
    (response : Respond p a c out) :
    ∃ z, Finish r e p w j a x out z ∧ w.extendsHeap z := by
  cases out with
  | error f =>
    obtain ⟨z,raised,wz⟩ := TemporalTypes.caught h.global f
    exact ⟨z,.stop raised,wz⟩
  | ok y =>
    have get := TemporalPrecision.visible h.clean node
    obtain ⟨_,_,made,held,wz⟩ := TemporalRound.create r w (p := ⟨y,p.offset⟩) (valid response)
    exact ⟨_,.ok ⟨get _,rfl,get _,rfl⟩ made held,wz⟩

end JsProof.Test262.TemporalRoundCoercion
