import JSourceGetterWitness

/-! Two inherited accessor outcomes, for every UTF-16 key. Read the
    strict thrower descriptor or leave only its setter in place.
    Both are legal starting heaps, with different observable results. -/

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


def Accessor.restricted := Descriptor.accessor (some 73) (some 73) false false

theorem Accessor.restricted_value :
    let v := F.value_object_1 F.prealloc_throw_type_error_0
    let attr : E .t_attributes := F.attributes_accessor_intro_4 v v F.false_0 F.false_0
    attr.val = .attr Accessor.restricted := by
  intro v attr
  exact (strict_accessor_bound v attr rfl rfl).2

theorem Accessor.restricted_live : LiveDescriptor initial Accessor.restricted :=
  ⟨thrower_live,thrower_live⟩

def Accessor.poisoned (valid : Text.Valid word) := Accessor.heap valid Accessor.restricted_live

theorem Accessor.poison_call (valid : Text.Valid word) :
    slot (getObj (Accessor.poisoned valid).val (loc 73)) "object_call_" =
      present (.node "call_prealloc" [loc 73]) := by
  rw [Accessor.poisoned,Accessor.builtin _ _ (by decide)]
  exact initial_thrower_call

theorem Accessor.denied (valid : Text.Valid word) (cfg : Input) (cx : E .t_execution_ctx) :
    let s := Accessor.poisoned valid
    let req := F.spec_object_get_2 (addressOf 65538) (HeapReplay.key valid)
    let after := insertObject s.val 3 TypeErrorBox.raw
    let expected := done after (Concrete.result "throw" (Heap.address 3))
    (∃ output, DataGet.Both cfg (.expr s cx req output) ∧ output.val = expected) ∧
    (∀ output, Execution.Derives cfg (.expr s cx req output) ↔ output.val = expected) ∧
    StateOK after ∧ getObj after (Heap.address 3) = TypeErrorBox.raw ∧
    (∀ k, k ≠ Heap.address 3 → getObj after k = getObj s.val k) ∧
    after.atN 1 = s.val.atN 1 := by
  intro s req after expected
  have live := Accessor.restricted_live
  have ready := Accessor.final valid live
  have path := Accessor.path valid live
  have method := Accessor.child_method valid live
  have field := Accessor.poison_call valid
  refine ⟨⟨_,?_,TypeErrorBox.abrupt ready.state ready.alloc⟩,?_,
    TypeErrorBox.written ready.state ready.alloc⟩
  · exact Accessor.throw_both ready.state ready.alloc path valid rfl method field
  · intro output
    exact Accessor.throws ready.state ready.alloc path valid rfl method field

def Accessor.onlySet := Descriptor.accessor none (some 73) false false

theorem Accessor.onlySet_live : LiveDescriptor initial Accessor.onlySet := ⟨trivial,thrower_live⟩

theorem Accessor.setter_only (valid : Text.Valid word) (cfg : Input) (cx : E .t_execution_ctx) :
    let s := Accessor.heap valid Accessor.onlySet_live
    let req := F.spec_object_get_2 (addressOf 65538) (HeapReplay.key valid)
    (∃ output, DataGet.Both cfg (.expr s cx req output)) ∧
    (∀ output, Execution.Derives cfg (.expr s cx req output) ↔
      output.val = normalOut s.val Concrete.undef) := by
  intro s req
  have path := Accessor.path valid Accessor.onlySet_live
  have method := Accessor.child_method valid Accessor.onlySet_live
  refine ⟨⟨Accessor.noneOut s,?_⟩,?_⟩
  · exact Accessor.both path valid rfl method rfl
  · intro output
    exact Accessor.unset path valid rfl method

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Accessor.restricted_value
#print axioms JsProof.JSCert.Source.Accessor.restricted_live
#print axioms JsProof.JSCert.Source.Accessor.poison_call
#print axioms JsProof.JSCert.Source.Accessor.denied
#print axioms JsProof.JSCert.Source.Accessor.onlySet_live
#print axioms JsProof.JSCert.Source.Accessor.setter_only
