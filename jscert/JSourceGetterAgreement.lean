import JSourceGetterObservation

/-! Compare with the executable Get from the pinned Test262 model.
    A Test262 typeError omits the native allocation, so its image
    contains both the new reference and the new object. The projection
    covers these three outcomes only. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m addr x y t : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}
  {q : GetRequest} {r : Getter} {p : Expression} {out : E .t_out}
  {d : Option Descriptor}

variable {parent : Option Nat} {desc : Descriptor} {i : Nat}
variable {g setter : Option Nat} {receiver : E .t_value} {fn : E .t_object_loc}


def Accessor.Example.start (valid : Text.Valid word) : Accessor.Example → E .t_state
  | .identity => Accessor.reflected valid
  | .restricted => Accessor.poisoned valid
  | .noGetter => Accessor.heap valid Accessor.onlySet_live

def Accessor.project (st : E .t_state) : Objects.Completion Objects.Value → Option T
  | .normal (.object 2) => some (normalOut st.val (Heap.address 2))
  | .normal (.primitive .undef) => some (normalOut st.val Concrete.undef)
  | .typeError => some (done (TypeErrorBox.outHeap st 3) (Concrete.result "throw" (Heap.address 3)))
  | _ => none

theorem Accessor.Example.produced (sample : Accessor.Example) (valid : Text.Valid word)
    (cfg : Input) (cx : E .t_execution_ctx) :
    ∃ output, DataGet.Both cfg (.expr (sample.start valid) cx
      (F.spec_object_get_2 (addressOf 65538) (HeapReplay.key valid)) output) := by
  cases sample with
  | identity =>
    obtain ⟨output,both,_⟩ := (Accessor.child_get valid cfg cx).1
    exact ⟨output,both⟩
  | restricted =>
    obtain ⟨output,both,_⟩ := (Accessor.denied valid cfg cx).1
    exact ⟨output,both⟩
  | noGetter => exact (Accessor.setter_only valid cfg cx).1

theorem Accessor.Example.agreement (sample : Accessor.Example) (valid : Text.Valid word)
    (cfg : Input) (cx : E .t_execution_ctx) (out : E .t_out) :
    let s := sample.start valid
    let req := F.spec_object_get_2 (addressOf 65538) (HeapReplay.key valid)
    Execution.Derives cfg (.expr s cx req out) ↔
      ∃ result, Objects.get sample.run (sample.graph word) 2 (.string word) (.object 2) 2 =
        some result ∧ Accessor.project s result.1 = some out.val := by
  intro s req
  rw [sample.measured]
  suffices proof : Execution.Derives cfg (.expr s cx req out) ↔
      Accessor.project s (sample.observation word).1 = some out.val by
    constructor
    · exact fun d => ⟨_,rfl,proof.mp d⟩
    · rintro ⟨result,hit,same⟩
      cases Option.some.inj hit
      exact proof.mpr same
  cases sample with
  | identity =>
    exact ((Accessor.child_get valid cfg cx).2.1 out).trans
      ⟨fun h => congrArg some h.symm,fun h => (Option.some.inj h).symm⟩
  | restricted =>
    exact ((Accessor.denied valid cfg cx).2.1 out).trans
      ⟨fun h => congrArg some h.symm,fun h => (Option.some.inj h).symm⟩
  | noGetter =>
    exact ((Accessor.setter_only valid cfg cx).2 out).trans
      ⟨fun h => congrArg some h.symm,fun h => (Option.some.inj h).symm⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Accessor.Example.produced
#print axioms JsProof.JSCert.Source.Accessor.Example.agreement
