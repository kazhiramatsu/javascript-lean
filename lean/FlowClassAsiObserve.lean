import FlowClassAsiExpression
import FlowClassDefaultObserve

/-! Every assertion resolves its target anew. An own-property probe
    does not trigger an inherited accessor, while a value probe may. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassAsi.AsiFlow
open Values (Text)
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open ClassProcess.ProcessFlow (Parts Matches)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Flow.Linear.Commands (receipt)
open Flow.Linear (isolate isolate_eq)

def targetObject : Target → Code ObjectId
  | .proto => ClassDefault.DefaultFlow.proto "C"
  | .ctor => .read fun h => fetch (ClassDefault.objectId h "C") .done
  | .local => .read fun h => fetch (ClassDefault.objectId h "c") .done
  | .object => .read fun h => fetch (ClassDefault.objectId h "obj") .done

theorem target_effect (q h) :
    effect (targetObject q) h = (q.resolve h).map fun id => (id,h) := by
  cases q with
  | proto => exact ClassDefault.DefaultFlow.proto_effect _ _
  | ctor => rw [targetObject,effect,Target.resolve]; cases ClassDefault.objectId h "C" <;> rfl
  | «local» => rw [targetObject,effect,Target.resolve]; cases ClassDefault.objectId h "c" <;> rfl
  | object => rw [targetObject,effect,Target.resolve]; cases ClassDefault.objectId h "obj" <;> rfl

def query : Query → Code Unit
  | .own target k b =>
    (targetObject target).bind fun id =>
    .read fun h =>
      fetch (h.node id) fun o =>
        insist (decide ((o.own (.string k)).isSome = b)) (.done ())
  | .same target k v =>
    (targetObject target).bind fun id =>
    .read fun h =>
    (Flow.OrdinaryAccess.get noCalls id (.string k) (.object id) h.nodes.length).bind fun
      | .normal x => insist (decide (x = v)) (.done ())
      | _ => .blocked "abrupt property assertion"

theorem query_effect (q h) :
    effect (query q) h = (observe h q).map receipt := by
  cases q with
  | own target k b =>
    rw [query,sequence,target_effect,observe]
    cases target.resolve h with
    | none => rfl
    | some id =>
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,effect]
      cases h.node id with
      | none => rfl
      | some o =>
        dsimp only [Option.bind_some,fetch]
        cases decide ((o.own (.string k)).isSome = b) <;> rfl
  | same target k v =>
    rw [query,sequence,target_effect,observe]
    cases target.resolve h with
    | none => rfl
    | some id =>
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,effect]
      rw [sequence,effect_of_implements (Flow.OrdinaryAccess.get_iff no_calls ..)]
      cases get plain.calls h id (.string k) (.object id) h.nodes.length with
      | none => rfl
      | some pair =>
        rcases pair with ⟨_|_|_,u⟩
        case normal a =>
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          cases decide (a = v) <;> rfl
        all_goals rfl

theorem observations (qs h) :
    effect (Flow.Series.compile query qs) h = (replay h qs).map receipt :=
  Flow.Linear.Commands.series query_effect (fun _ => rfl) (fun _ _ _ => rfl) h qs

end JsProof.Test262.ClassAsi.AsiFlow
