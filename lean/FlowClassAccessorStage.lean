import Test262ClassAccessorKeys
import FlowClassStaticDefine
import FlowLinearIsolate
import FlowClassFramed

/-! A class Stage carries its heap alongside the private registry of
    closures. Enter and leave the latter explicitly at every definition. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassAccessorKeys.AccessorFlow
open Values (Text)
open Objects
open GeneratorMeta (V key num)
open ObjectBox (World State)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test isolate isolate_eq)
open SuperMethod.MethodFlow (Code Answer Dispatcher)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Framed (save then_map then_cmd then_heap then_value)
open ClassStatic (StateAfter Kind)
open ClassStatic.StaticFlow (blank blank_effect)

def beginClass (name : String) : Code Stage :=
  (blank name).bind fun cls => .read fun h => .done ⟨cls,⟨h,[]⟩⟩

theorem begin_effect (name h) :
    effect (beginClass name) h = (start name h).map (save Stage.heap) := by
  rw [beginClass,sequence,blank_effect,start]
  unfold ClassStatic.blank
  cases ClassBuild.build h name ClassStatic.ordinaryParent <;> rfl

def add (s : Stage) (shared : Bool) (kind : ClassStatic.Kind) (value : V) : Code Stage :=
  (Flow.ObjectEffect.lift (fun h => CompoundAccess.plain.toKey h value)).bind fun
    | .normal (.string k) =>
      .read fun t =>
      (isolate (s.change t).after
        (ClassStatic.StaticFlow.define (s.holder shared) (make kind k))).bind fun
        | (.normal _,u) => .write u.heap (.done ⟨s.cls,u⟩)
        | _ => .blocked "definition did not return normally"
    | _ => .blocked "expected a string key"

theorem add_effect (s shared kind v) :
    effect (add s shared kind v) s.heap =
      (install s shared kind v).map (save Stage.heap) := by
  rw [add,sequence,Flow.ObjectEffect.lift,Flow.Linear.action,install]
  cases CompoundAccess.plain.toKey s.heap v with
  | none => rfl
  | some pair =>
    rcases pair with ⟨x,t⟩
    cases x with
    | normal k =>
      cases k with
      | string k =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [effect,sequence,isolate_eq,ClassStatic.StaticFlow.define_effect]
        cases ClassStatic.define (s.change t).after (s.holder shared) (make kind k) with
        | none => rfl
        | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl
      | symbol => rfl
    | _ => rfl

def publish (s : Stage) : Code Stage :=
  .write s.publish.heap (.done s.publish)

theorem added {s shared kind v u} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (add s shared kind v) s.heap)
      (Flow.VM.start (.done u) u.heap) ↔ Installed s shared kind v u := by
  rw [Flow.Linear.trace_iff,add_effect,← install_iff]
  cases install s shared kind v with
  | none => exact ⟨(fun e => nomatch e),fun e => nomatch e⟩
  | some t => exact ⟨(fun e => by cases e; rfl),fun e => by cases e; rfl⟩

end JsProof.Test262.ClassAccessorKeys.AccessorFlow
