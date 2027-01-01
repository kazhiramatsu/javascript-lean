import FlowTypedIndexRealmSequence

/-! Obtain the lookup key from the caller's constructor, then use its
actual string code units in the foreign global. The returned identity
is qualified by its realm before constructor selection. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayIndexRealmComposition
open TypedArrayIndexRealm
open Objects (Descriptor Key Object Heap)
open TypedArrayIndex (Snapshot)
open TypedArrayOrdinary (Store)
open Values (Text)
open Flow.Linear (Code machine effect expansion fetch require)
open TypedArrayFamily (Factory Features visits_iff Visits)
open Objects.TypedArrays (Element)
open Flow.Linear.Query (eval)
variable {live a : Snapshot} {key : Key} {d : Descriptor} {S : Type}
open Objects (Calls)

def resolve (call : Calls Unit) (k : Element) : Flow.Linear.Query.Op Identity :=
  let source := TypedArrayFamily.projection k .constructor (.named "name")
  let key := TypedArrayProperties.propertyKey (.named "name")
  let id := (ctor .caller k).id
  fetch (Objects.get call source id key (.object id) 1) fun nameRead =>
    match nameRead.1 with
    | .normal (.primitive (.text units)) =>
      fetch (Objects.get call (global k.name) 0 (.string units) (.object 0) 1) fun selected =>
        match selected.1 with
        | .normal (.object address) => .done ⟨.other,address⟩
        | _ => .blocked "missing foreign constructor"
    | _ => .blocked "missing constructor name"

theorem resolve_eq (call : Calls Unit) (k : Element) :
    eval (resolve call k) = some (ctor .other k) := by
  have named := Objects.get_iff.mp (read_name k call)
  have foreign := Objects.get_iff.mp (lookup_exact k call)
  rw [resolve]
  dsimp only
  rw [named]
  dsimp only [fetch,TypedArrayBrands.string]
  rw [foreign]
  rfl

def invoke (call : Calls Unit) (e : Env S) (k : Element) (xs : List Operation) : Code Snapshot Unit :=
  Flow.Linear.ask (resolve call k) fun id =>
    require (id = ctor .other k ∧ id ≠ ctor .caller k ∧
      (TypedArrayBrands.Node.concrete k).constructible = true) (execute e xs)

theorem invoke_iff {e : Env S} {k : Element} {call : Calls Unit} {xs : List Operation} :
    Flow.VM.Trace expansion (Flow.VM.start (invoke call e k xs) live) (Flow.VM.start (.done ()) a) ↔
    a = detach live ∧ Observations live (detach live) xs := by
  rw [← execute_iff (e := e),Flow.VM.execution_iff,Flow.VM.execution_iff,invoke,Flow.Linear.ask_iff]
  constructor
  · rintro ⟨_,_,ran⟩
    exact (Flow.Linear.require_iff.mp ran).2
  · intro ran
    exact ⟨_,Flow.Linear.Query.trace.mpr (resolve_eq call k),
      Flow.Linear.require_iff.mpr ⟨⟨rfl,Ne.symm (bound k).distinct,(bound k).usable⟩,ran⟩⟩

end JsProof.Test262.TypedArrayIndexRealmComposition
