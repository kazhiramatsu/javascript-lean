import FlowClassSymbolMethodCall

/-! String on a wrapper first obtains a primitive symbol and rejects it.
    The outcome is independent of the slot identity, hint and registry. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.SymbolMethod.MethodFlow
open SymbolPrototype
open SymbolRegistryScript (State V Output Fault)
open SymbolRegistryScript.RegistryFlow (Code expr expr_effect)
open Symbols (Pool Token)
open Flow.Linear (effect sequence fetch insist machine isolate effect_of_implements)
open Flow.Linear.Commands (receipt)

def hooks (pool : Pool) : Flow.Coercion.Methods Slots Empty Empty where
  get i k := Flow.OrdinaryAccess.get (getter pool) i k (.object i) 2
  callable := (conversion pool).callable
  call fn x _ :=
    if fn = .object Member.toPrimitive.id then call pool .toPrimitive x
    else .blocked "unknown Symbol conversion method"

theorem models (pool) : Flow.Coercion.Models machine (hooks pool) (conversion pool) := by
  refine ⟨fun _ _ => Flow.OrdinaryAccess.get_iff (dispatches pool) ..,fun _ _ => rfl,?_⟩
  intro fn x args h out t
  rw [Flow.Linear.runs_iff]
  dsimp only [hooks,conversion]
  by_cases yes : fn = .object Member.toPrimitive.id
  · rw [ite_eq_left yes,ite_eq_left yes,call_effect _ _ _ args]
  · rw [ite_eq_right yes,ite_eq_right yes]; rfl

def primitive (pool : Pool) (hint : Option Objects.Conversion.Hint) :=
  Flow.Coercion.run (hooks pool) Symbols.Constant.toPrimitive.id hint (.object wrapperId)

theorem primitive_effect (pool hint i) :
    effect (primitive pool hint) (withBox i) = some (.normal (.symbol i),withBox i) :=
  Flow.Linear.runs_iff.mp
    ((Flow.Coercion.converts (models pool)).mpr (primitive_of_wrapper pool i hint))

def stringifyWrapper (pool : Pool) (i : Objects.SymbolId) : Code Reply :=
  (isolate initial (Flow.ObjectWrapper.compile realm .call (.symbol i))).bind fun wrapped =>
  (isolate wrapped.2 (primitive pool (some .string))).bind fun value =>
  match value.1 with
  | .normal (.symbol _) => .done (.error .typeError)
  | _ => .blocked "expected string conversion to receive a symbol"

theorem stringify_effect (pool i s) :
    effect (stringifyWrapper pool i) s = some (.error .typeError,s) := by
  have boxed := Flow.Linear.trace_iff.mp
    (Flow.ObjectWrapper.execution_iff.mpr (symbol_box i))
  rw [stringifyWrapper,sequence,Flow.Linear.isolate_eq,boxed]
  dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
  rw [sequence,Flow.Linear.isolate_eq,primitive_effect]
  rfl

def prototype (i : Objects.SymbolId) : Code Bool :=
  (isolate initial (Flow.PrototypeGraph.objectGet realm (.symbol i))).bind fun
  | (.normal parent,_) => .done (Properties.same parent (.object protoId))
  | _ => .blocked "symbol prototype access must succeed"

theorem prototype_effect (i s) :
    effect (prototype i) s = some (prototypeTest i,s) := by
  rw [prototype,sequence,Flow.Linear.isolate_eq,Flow.PrototypeGraph.object_effect,lineage,
    prototype_test]
  rfl

end JsProof.Test262.SymbolMethod.MethodFlow
