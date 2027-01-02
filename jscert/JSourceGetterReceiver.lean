import JSourceGetterThis
import JSourceGetterDenied

/-! A receiver/holder swap is observable. The two objects read the
    same inherited descriptor in one heap. Calling the receiver-
    sensitive getter on each yields distinct addresses. -/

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


theorem Accessor.distinct (s : T) :
    normalOut s (Heap.address 2) ≠ normalOut s (Heap.address 1) := by
  intro h
  cases h

theorem Accessor.child_get (valid : Text.Valid word) (cfg : Input) (cx : E .t_execution_ctx) :
    let s := Accessor.reflected valid
    let req := F.spec_object_get_2 (addressOf 65538) (HeapReplay.key valid)
    (∃ output, DataGet.Both cfg (.expr s cx req output) ∧
      output.val = normalOut s.val (Heap.address 2)) ∧
    (∀ output, Execution.Derives cfg (.expr s cx req output) ↔
      output.val = normalOut s.val (Heap.address 2)) ∧
    (∀ output, Execution.Derives cfg (.expr s cx req output) →
      output.val ≠ normalOut s.val (Heap.address 1)) := by
  intro s req
  obtain ⟨both,iff⟩ := Accessor.returns_this (cfg := cfg) (cx := cx) (n := 2)
    (Accessor.path valid Accessor.reflector_live) valid (key := HeapReplay.key valid)
    rfl (Accessor.child_method valid Accessor.reflector_live) (Accessor.reflector_call valid)
  have raw := Accessor.reflector_raw valid
  refine ⟨⟨_,both,raw⟩,?_,?_⟩
  · intro output
    exact (iff output).trans ⟨fun eq => eq ▸ raw,fun eq => Subtype.ext (eq.trans raw.symm)⟩
  · intro output ran
    have eq := (iff output).mp ran
    subst output
    exact fun wrong => Accessor.distinct s.val (raw.symm.trans wrong)

theorem Accessor.holder_get (valid : Text.Valid word) (cfg : Input) (cx : E .t_execution_ctx) :
    let s := Accessor.reflected valid
    let req := F.spec_object_get_2 (addressOf 65537) (HeapReplay.key valid)
    let expected := F.out_ter_2 s (WithStmt.pointer 1)
    DataGet.Both cfg (.expr s cx req expected) ∧
      (∀ output, Execution.Derives cfg (.expr s cx req output) ↔ output = expected) ∧
      expected.val = normalOut s.val (Heap.address 1) := by
  intro s req expected
  have ready := Accessor.holder_ready valid Accessor.reflector_live
  have head := Inherited.Layer.ordinary (word := word) ready rfl rfl
  rw [Accessor.table,Object.own_put] at head
  have get : slot (getObj s.val (Heap.address 1)) "object_get_" = atom "builtin_get_default" := by
    rw [show getObj s.val (Heap.address 1) = _ from ready.found]
    rfl
  obtain ⟨both,iff⟩ := Accessor.returns_this (cfg := cfg) (cx := cx) (n := 1)
    (.hit head) valid (key := HeapReplay.key valid) rfl get (Accessor.reflector_call valid)
  refine ⟨both,iff,?_⟩
  have saved : IsObj (getObj s.val (Heap.address 1)) := by
    rw [show getObj s.val (Heap.address 1) = _ from ready.found]
    exact (Accessor.fresh Accessor.reflector_live word).live
  change op {} "out_ter" [s.val,op {} "res_normal"
    [op {} "resvalue_value" [op {} "value_object" [Heap.address 1]]]] = _
  rw [ptr_node (WithStmt.pointer_clean _)]
  exact emit_value (Accessor.final valid Accessor.reflector_live).state (.object saved)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Accessor.distinct
#print axioms JsProof.JSCert.Source.Accessor.child_get
#print axioms JsProof.JSCert.Source.Accessor.holder_get
