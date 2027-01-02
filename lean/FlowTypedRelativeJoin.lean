import FlowClassJoinRun
import FlowTypedArrayMember
import FlowTypedReplacementHooks
import Test262TypedRelative

/-! Calling toString on an array index consults the receiver's join
method. The actual join reads length and consumes its zero budget on
a nonempty input, so a changed receiver cannot bypass the check. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRelativeComposition
open TypedRelative
open GeneratorMeta (V str)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Flow.Linear (Code machine effect sequence continue_eq effect_of_implements fetch require)
open DataViewFlow (Trace)
variable {a : Snapshot} {e : Element} {f : Factory} {hook : Option TypedRelative.Hook}
  {h t : TypedRelative.Memory} {b : TypedRelative.Batch} {p : TypedRelative.Program}
  {floating : Bool} {q : TypedRelative.Query} {qs rest : List TypedRelative.Query}
open TypedIntrinsic (dispatch dispatches)
open Flow.Effect (Implements)
open Objects

def conversion : V → Code TypedRelative.Memory (Objects.Completion ArraySearch.Offset)
  | .primitive (.number x) => .done (.normal (ArraySearch.truncate x))
  | _ => .blocked "expected numeric array length"

def joinActions : Flow.JoinSchedule.Methods TypedRelative.State Empty Empty where
  base := {
    box := fun _ => .blocked "unexpected primitive"
    has := fun _ _ => .blocked "unexpected existence check"
    get := fun i key => .read fun heap =>
      Flow.OrdinaryAccess.get (dispatch unused) i key (.object i) heap.nodes.length
    convert := conversion }
  text _ := .blocked "unexpected item conversion"

theorem joinModels : Flow.JoinSchedule.Models machine joinActions TypedRelative.join := by
  refine ⟨⟨fun _ => Implements.blocked _,?_,fun _ _ => Implements.blocked _,?_⟩,
    fun _ => Implements.blocked _⟩
  · intro i key s out u
    exact Flow.Runs.read_iff.trans (Flow.OrdinaryAccess.get_iff (dispatches unused) i key
      (.object i) s.nodes.length)
  · intro v s out u
    rw [Flow.Linear.runs_iff]
    cases v with
    | primitive d => cases d <;> rfl
    | _ => rfl

def joinArray (self : V) : Code TypedRelative.Memory (Objects.Completion V) :=
  (joinActions.base.get 4 ArrayJoin.joinKey).bind fun
    | .normal (.object 8) => (Flow.JoinSchedule.invoke joinActions self .undef 0).bind fun
      | .normal units => .done (.normal (.primitive (.text units)))
      | _ => .blocked "abrupt join"
    | _ => .blocked "unexpected join property"

theorem join_effect (s : TypedRelative.Memory) :
    effect (joinArray (.object 4)) s = (do
      let (.normal (.object 8),t) ←
        Objects.get unused s 4 ArrayJoin.joinKey (.object 4) s.nodes.length | none
      let (.normal units,u) ← ArrayJoin.invoke TypedRelative.join t (.object 4) .undef 0 | none
      return (.normal (.primitive (.text units)),u)) := by
  rw [joinArray,sequence,effect_of_implements (joinModels.base.get _ _)]
  apply continue_eq
  rintro ⟨entry,t⟩
  cases entry with
  | normal fn =>
    cases fn with
    | object i =>
      split
      · split
        · rename_i eq
          cases eq
          rw [sequence,effect_of_implements (Flow.JoinSchedule.invoke_iff joinModels _ _ _)]
          apply continue_eq
          rintro ⟨answer,_⟩
          cases answer <;> rfl
        · rename_i same _ no
          exact False.elim (no t (Prod.ext same rfl))
      · split
        · rename_i no _ _ eq
          exact False.elim (no (congrArg Prod.fst eq))
        · rfl
    | _ => rfl
  | _ => rfl

end JsProof.Test262.TypedRelativeComposition
