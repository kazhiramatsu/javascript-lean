import JModelIteratorAdapterClass
import JModelIteratorClassFieldPrepare
import Test262IteratorInnerThrow

/-!
Select the Error prototype by the actual heritage reader. Allocate the subclass constructor and prototype in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorThrown
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist)
open IteratorTrace (Memory Cell root Response)
open GeneratorMeta (V key guarded)
open IteratorClosure (closedKey on userReturn)
open IteratorInnerThrow (Layout Site hooks context helper)
open Keyed.Constructor (nextKey doneKey valueKey)
variable {i j c fn : ObjectId} {h u t z : Memory}
  {p : IteratorInnerThrow.Program} {l : Layout} {fixed : Bool}
  {v : V} {field : IteratorClosure.Field} {call : Calls Cell} {flag : Bool}
open IteratorInnerThrow (errorHeritage Subclass)
open IteratorProxyValue (errorId)
open FromClient (readPrototype makeClass class_eq)

theorem reads : Flow.ClassHeritage.Reads Flow.Linear.machine errorHeritage readPrototype :=
  Flow.ClassHeritage.ordinary (key := key "prototype")
    (TypedIntrinsic.dispatches (IteratorStream.call IteratorShape.ordinary)) (fun _ _ => rfl)

def subclass : Code Memory ObjectId :=
  (Flow.ClassHeritage.choose errorHeritage readPrototype (.object errorId)).bind fun
    | .normal parent => makeClass parent
    | _ => .blocked "invalid parent for error subclass"

theorem subclass_eq (h : Memory) : effect subclass h = IteratorInnerThrow.subclass h := by
  rw [subclass,sequence,Flow.Linear.effect_of_implements (Flow.ClassHeritage.choose_iff reads _),
    IteratorInnerThrow.subclass]
  apply continue_eq
  rintro ⟨result,t⟩
  cases result <;> rfl

theorem selected :
    Ends subclass h i t ↔ IteratorInnerThrow.subclass h = some (i,t) := by
  rw [relation,Flow.Linear.runs_iff,subclass_eq]

theorem declared : Ends subclass h i t ↔ Subclass h i t := by
  rw [selected]
  refine ⟨IteratorInnerThrow.subclassed,?_⟩
  rintro ⟨parent,u,chosen,made⟩
  rw [IteratorInnerThrow.subclass,ClassDefinition.select_iff.mpr chosen]
  exact congrArg some made

end JsProof.JSCert.Registered.IteratorThrown
