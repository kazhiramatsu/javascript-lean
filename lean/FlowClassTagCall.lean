import FlowClassTagExpression
import FlowClassTagDisplay

/-! Check method identity before applying the builtin. A direct
    invocation performs an ordinary lookup with its receiver, while a
    borrowed invocation selects the builtin or alias first. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag.TagFlow
open Values (Text)
open Objects
open GeneratorMeta (V key str flag num)
open ObjectBox (Brand)
open ObjectLineage (globalId objectParent functionParent)
open Tagging (Slots tagKey)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

def methodAt (i : ObjectId) : Code V :=
  .read fun t =>
  insist (direct t i) <|
  (plain i (key "toString") (.object i)).bind fun
    | .normal (.object fn) => insist (fn == stringMethod) (.done (.object i))
    | _ => .blocked "did not find a method"

theorem method_effect (i t) :
    effect (methodAt i) t = (do
      guard (direct t i)
      let (.normal (.object fn),u) ← Objects.get call t i (key "toString") (.object i)
        t.nodes.length | none
      guard (fn == stringMethod)
      return (.object i,u)) := by
  rw [methodAt,effect]
  cases direct t i with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,sequence,plain_effect]
    cases Objects.get call t i (key "toString") (.object i) t.nodes.length with
    | none => rfl
    | some p =>
      rcases p with ⟨res,u⟩
      cases res with
      | normal v =>
        cases v with
        | object fn =>
          dsimp only [guard,ite_true,Option.pure_def,Option.bind_eq_bind,Option.bind_some]
          cases fn == stringMethod <;> rfl
        | _ => rfl
      | _ => rfl

def inputs (a : Call) : Code V :=
  match a.method with
  | .direct => withId (expression a.receiver) methodAt
  | .builtin => builtin.bind fun _ => expression a.receiver
  | .alias x =>
    (variableAt x).bind fun
      | .object fn => insist (fn == stringMethod) (expression a.receiver)
      | _ => .blocked "missing method alias"

theorem inputs_effect (a h) : effect (inputs a) h = a.inputs h := by
  rw [inputs,Call.inputs]
  cases a.method with
  | direct =>
    dsimp only
    apply with_id (evaluated a.receiver h)
    exact method_effect
  | builtin =>
    have seen := builtin_effect h
    unfold Reads at seen
    dsimp only
    rw [sequence,seen]
    cases intrinsic h with
    | none => rfl
    | some => exact evaluated _ _
  | alias x =>
    have seen := variable_effect x h
    unfold Reads at seen
    dsimp only
    rw [sequence,seen]
    cases lookup h x with
    | none => rfl
    | some v =>
      cases v with
      | object fn =>
        dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
        cases fn == stringMethod with
        | false => rfl
        | true => exact evaluated _ _
      | _ => rfl

def invokeTag (a : Call) : Code Answer :=
  (inputs a).bind fun recv =>
  (Flow.OrdinaryTag.showTag ops (reader.dispatch link) recv).bind fun result =>
  (note (.tag recv result)).bind fun _ => .done result

theorem invoke_effect (a h) :
    effect (invokeTag a) h = a.run h := by
  rw [invokeTag,sequence,inputs_effect,Call.run]
  cases a.inputs h with
  | none => rfl
  | some p =>
    rcases p with ⟨recv,t⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,Flow.OrdinaryTag.show_effect reads]
    cases Tagging.run ops t recv with
    | none => rfl
    | some p => cases p; rfl

theorem invoked {a h r t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (invokeTag a) h)
      (Flow.VM.start (.done r) t) ↔ a.Invoked h r t := by
  rw [Flow.Linear.trace_iff,invoke_effect,call_iff]

end JsProof.Test262.ObjectTag.TagFlow
