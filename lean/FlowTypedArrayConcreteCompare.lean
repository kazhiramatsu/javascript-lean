import FlowTypedArrayConcreteCreate
import FlowTypedArrayConcreteProbe
import FlowLinearPrefix

/-! Retrieve the prototype property, construct the second operand,
compare its parent, then run the helper on the original descriptor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayConcreteComposition
open Objects (Calls Heap ObjectId Descriptor)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Field address projection holderNode holder_node)
open TypedArrayBrands (Node Store)
open TypedArrayInstances (Getter initial created)
open TypedArrayChecks (Target)
open TypedArrayConcrete (Throwing proto)
open Flow (Runs)
variable {site : Target} {expected : BuiltinProbe.Expectation} {field : Field}
  {kind other : Element} {fb : Calls Unit}
open Flow.Linear (Code machine expansion effect require require_iff isolate)
open TypedArrayBrands (Observation V)
variable {getter : Getter} {out : Objects.Completion V} {th : Throwing}
open TypedArrayInstances (Created PrototypeRead Reflects)
open TypedArrayBrandComposition (typed typed_eq)
variable {W : Type} {s t : W} {state : Store} {count : Nat}

def compare (fb : Calls Unit) (kind other : Element) : Code Store Unit :=
  (prototype fb kind).bind fun _ =>
    (create fb other 0).bind fun _ =>
      require ((created other).prototype = some (address .prototype kind)) (.done ())

theorem compare_iff :
    Runs machine (compare fb kind other) initial () (initial.withArray other 0) ↔
    PrototypeRead kind (address .prototype kind) ∧ Created other 0 initial ∧
    (created other).prototype = some (address .prototype kind) := by
  rw [compare,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,read,last⟩
    obtain ⟨access,rfl⟩ := prototype_iff.mp read
    obtain ⟨⟨⟩,_,new,checked⟩ := Runs.bind_iff.mp last
    exact ⟨access,(create_iff.mp new).1,(require_iff.mp checked).1⟩
  · rintro ⟨access,new,eq⟩
    exact ⟨(),_,prototype_iff.mpr ⟨access,rfl⟩,Runs.bind
      (create_iff.mpr ⟨new,rfl⟩) (require_iff.mpr ⟨eq,.done⟩)⟩

def Compared (kind other : Element) (e : BuiltinProbe.Expectation) (field : Field) :=
  ∀ call, ∃ after,
    let code := Flow.LinearPrefix.compile (compare call kind other) fun _ =>
      exam call (proto kind) e field
    Flow.VM.Trace (Flow.LinearPrefix.expansion expand)
      (Flow.VM.start code (initial,(proto kind).heap))
      (Flow.VM.start (.done ((),())) (initial.withArray other 0,after))

theorem compared_iff :
    Compared kind other expected field ↔ PrototypeRead kind (address .prototype kind) ∧
    Created other 0 initial ∧ (created other).prototype = some (address .prototype kind) ∧
    TypedArrayChecks.Passed (proto kind) expected field := by
  constructor
  · intro runs
    obtain ⟨_,ran⟩ := runs inactive
    obtain ⟨access,new,same⟩ := compare_iff.mp
      (Flow.VM.execution_iff.mp (Flow.LinearPrefix.trace_iff.mp ran).1)
    refine ⟨access,new,same,examined_iff.mp ?_⟩
    intro call
    obtain ⟨_,done⟩ := runs call
    exact ⟨_,(Flow.LinearPrefix.trace_iff.mp done).2⟩
  · rintro ⟨access,new,same,passed⟩ call
    obtain ⟨_,done⟩ := examined_iff.mpr passed call
    exact ⟨_,Flow.LinearPrefix.trace_iff.mpr
      ⟨Flow.VM.execution_iff.mpr (compare_iff.mpr ⟨access,new,same⟩),done⟩⟩

end JsProof.Test262.TypedArrayConcreteComposition
