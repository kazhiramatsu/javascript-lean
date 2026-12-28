import ObjectApplyArguments
import ObjectStringConversion

/-!
Ordinary arguments-list objects. Get searches the current prototype
chain with the original object as receiver. Length conversion uses
ToPrimitive with number hint, ToNumber, ToIntegerOrInfinity and ToLength.
The codec supplies StringNumericLiteral conversion. The boxing and HasProperty
hooks of the array operations record are unused.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.FunctionDispatch.Effects
open ArraySearch (Ops Offset toLength truncate)
open Assign (lengthKey indexKey)

variable {S : Type} {ops : Ops S} {i : ObjectId} {h s t : Heap S}
  {k n budget : Nat} {xs : List Value} {error : Option Value}
variable {call : Calls S} {codec : Strings.Ops S} {key : Key} {out : Outcome S Value}

/-- Access through the full ordinary prototype chain. -/
def ordinary (call : Calls S) (codec : Strings.Ops S) : Ops S :=
  ArraySearch.ordinary call (fun _ _ => none) fun h x =>
    (Strings.toNumber codec h x).map (Outcome.map truncate)

theorem ordinary_get :
    (ordinary call codec).get h i key = some out ↔
      Get call h i key (.object i) h.nodes.length out := get_iff.symm

theorem own_read (step : Get call h i key (.object i) 1 out) :
    (ordinary call codec).get h i key = some out := by
  apply ordinary_get.mpr
  apply step.mono
  obtain ⟨hit,seen,_⟩ := step
  cases seen with
  | own node _ | missing node _ _ | parent node _ _ _ =>
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Heap.node_lt node)

theorem numeric (x : Values.Number) :
    (ordinary call codec).convert h (.primitive (.number x)) = some (.normal (truncate x),h) := rfl

theorem measured_number {x : Values.Number}
    (hit : Get call h i lengthKey (.object i) 1 (.normal (.primitive (.number x)),s)) :
    Measured (ordinary call codec) h i (toLength (truncate x)) s :=
  ⟨_,_,_,own_read hit,numeric _,rfl⟩

theorem converted {x : Value} {y : Values.Number}
    (coerced : Strings.Coerced codec h x .number codec.codec.asNumber (.normal y,t)) :
    (ordinary call codec).convert h x = some (.normal (truncate y),t) := by
  change (Strings.coerce _ _ _ _ _).map _ = _
  rw [Strings.coerce_iff.mpr coerced]
  rfl

theorem listed_prefix (seen : Arguments.Apply.Items call h i k n xs) :
    PrefixReads (ordinary call codec) i h k n xs h := by
  induction seen with
  | done => exact .done
  | next step _ ih => exact .next (own_read step) ih

theorem listed (seen : Arguments.Apply.Listed call h i xs) (room : xs.length ≤ budget) :
    Collected (ordinary call codec) h i budget xs h := by
  obtain ⟨number,hit,indices⟩ := seen
  have items := listed_prefix (codec := codec) indices
  rw [items.length] at room
  exact ⟨_,h,measured_number hit,room,items⟩

private theorem listed_size (seen : Arguments.Apply.Items call h i k n xs) : xs.length = n := by
  induction seen with
  | done => rfl
  | next _ _ ih => exact congrArg Nat.succ ih

theorem dense_budget (ok : Dense.provide budget h i = some (.normal xs,t)) :
    xs.length ≤ budget := by
  obtain ⟨v,_,more⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | primitive d =>
    cases d with
    | number x =>
      obtain ⟨_,allowed,tail⟩ := Assign.bind_some_iff.mp more
      obtain ⟨ys,read,eq⟩ := Assign.bind_some_iff.mp tail
      cases eq
      have visited := Dense.ascending read (fun _ _ _ u => (.typeError,u))
      rw [listed_size visited]
      by_cases yes : toLength (truncate x) ≤ budget
      · exact yes
      · simp [guard,yes] at allowed
    | _ => cases more
  | _ => cases more

theorem dense_agrees (ok : Dense.provide budget h i = some (.normal xs,t)) :
    provide (ordinary call codec) budget h i = some (.normal xs,t) := by
  have room := dense_budget ok
  obtain ⟨rfl,values⟩ := Dense.ordered ok call
  exact collected_iff.mpr (listed values room)

end JsProof.Objects.FunctionDispatch.Effects
