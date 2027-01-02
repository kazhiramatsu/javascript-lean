import JSourceGetterChild

/-! The receiver has no own property. Its prototype supplies exactly
    the descriptor written to the first object. Both ordinary lookups
    are proved in the same post-allocation heap. -/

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


theorem Accessor.builtin (valid : Text.Valid word) (live : LiveDescriptor initial desc)
    (small : i < capacity) :
    getObj (Accessor.heap valid live).val (loc i) = getObj initial (loc i) := by
  rw [Accessor.old valid live (address_not_initial small 2),Accessor.installed]
  exact (allocation_start.object_alloc _).2.2.2.1 _ (address_not_initial small 1)

theorem Accessor.child_ready (valid : Text.Valid word) (live : LiveDescriptor initial desc) :
    HeapReplay.Ready (Accessor.heap valid live) (addressOf 65538)
      Accessor.child Accessor.label nilV := by
  refine ⟨(Accessor.final valid live).state.clean,?_,by simp [addressOf,loc,T.ok],
    ((Accessor.prepared valid live).alloc.object_alloc _).2.2.1,
    (Accessor.child_fresh valid live).live.clean⟩
  change 0 < 3
  decide

theorem Accessor.holder_ready (valid : Text.Valid word) (live : LiveDescriptor initial desc) :
    HeapReplay.Ready (Accessor.heap valid live) (addressOf 65537)
      (Accessor.table word desc) Accessor.label nilV := by
  have r := Accessor.child_ready valid live
  have p := Accessor.allocated.afterPut valid desc
  refine ⟨r.state,r.atHeap,p.pointer,?_,p.valid⟩
  rw [Accessor.old valid live]
  · exact p.found
  · exact fun eq => absurd ((address_inj (i := 1) (j := 2)).mp eq) (by decide)

theorem Accessor.path (valid : Text.Valid word) (live : LiveDescriptor initial desc) :
    Inherited.Path (Accessor.heap valid live) word (addressOf 65538) (some desc) := by
  apply Inherited.Path.next (i := 65537)
  · exact Inherited.Layer.ordinary (Accessor.child_ready valid live) rfl rfl
  · have head := Inherited.Layer.ordinary (word := word) (Accessor.holder_ready valid live) rfl rfl
    rw [Accessor.table,Object.own_put] at head
    exact .hit head

theorem Accessor.child_method (valid : Text.Valid word) (live : LiveDescriptor initial desc) :
    slot (getObj (Accessor.heap valid live).val (addressOf 65538).val) "object_get_" =
      atom "builtin_get_default" := by
  rw [(Accessor.child_ready valid live).found]
  rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Accessor.builtin
#print axioms JsProof.JSCert.Source.Accessor.child_ready
#print axioms JsProof.JSCert.Source.Accessor.holder_ready
#print axioms JsProof.JSCert.Source.Accessor.path
#print axioms JsProof.JSCert.Source.Accessor.child_method
