import FlowClassKeyAllocate
import FlowClassPrototypeSet

/-! The key conversion modifies the home object's prototype. A
    property setter receives the same home object as receiver and
    records the identity of its declaring base through its value. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperKey.KeyFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open CompoundAccess (constant)
open SuperMethod.MethodFlow (Code Answer Dispatcher make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Flow.Linear.Commands (receipt)
open ObjectBox.BoxFlow (load load_effect)

def invoke (s : Site) (fn self : V) (args : List V) : Code Answer :=
  insist (decide (args = []) && decide (fn = .object s.convert) &&
    decide (self = .object s.index)) <|
  (Flow.PrototypeGraph.objectSet Proxies.inert Flow.PrototypeGraph.silent
    (.object s.home) (.object s.second.id)).bind fun
    | .normal _ => .done (.normal (str "p"))
    | _ => .blocked "failed prototype change"

theorem invoke_effect (s fn self args h) :
    effect (invoke s fn self args) h = s.invoke h fn self args := by
  rw [invoke,test,Site.invoke]
  cases decide (args = []) && decide (fn = .object s.convert) && decide (self = .object s.index) with
  | false => rfl
  | true =>
    dsimp only [guard,Option.pure_def,Option.bind_eq_bind]
    rw [ite_eq_left (Eq.refl true)]
    dsimp only [Option.bind_some]
    rw [sequence,effect_of_implements (Flow.PrototypeGraph.object_iff
      Flow.PrototypeGraph.silent_iff ..)]
    cases Prototypes.objectSet Proxies.inert h (.object s.home) (.object s.second.id) with
    | none => rfl
    | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

def methods (s : Site) : ObjectBox.BoxFlow.MethodsPlan :=
  ⟨ObjectBox.BoxFlow.method,s.operations.callable,invoke s⟩

theorem models (s) : Flow.Coercion.Models machine (methods s) s.operations := by
  refine ⟨ObjectBox.BoxFlow.method_iff,fun _ _ => rfl,?_⟩
  intro fn self args h a t
  rw [Flow.Linear.runs_iff]
  exact Iff.of_eq (congrArg (· = some (a,t)) (invoke_effect s fn self args h))

def setter (s : Site) : Dispatcher := fun fn self args =>
  let stored (v : V) : Code Answer :=
    .read fun h => .write (put h "result" v) (.done (.normal .undef))
  if decide (self = .object s.home) && decide (args.length = 1) then
    if decide (s.first.setter = some fn) then stored s.first.value
    else if decide (s.second.setter = some fn) then stored s.second.value
    else .done (.throwValue .undef)
  else .done (.throwValue .undef)

theorem calls (s) :
    Flow.OrdinaryAccess.Dispatches machine (setter s) s.ops.calls := by
  intro fn self args h out t
  rw [Flow.Linear.runs_iff]
  dsimp only [Site.ops,setter,Site.setter]
  cases decide (self = .object s.home) && decide (args.length = 1) <;>
    cases decide (s.first.setter = some fn) <;>
    cases decide (s.second.setter = some fn) <;> rfl

end JsProof.Test262.SuperKey.KeyFlow
