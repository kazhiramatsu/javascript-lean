import JSourcePushEffectAgreement
import JSourceGetterThis
import JSourceAddRun
import JSourceInheritedRealm

/-! An inherited getter can add an own field while being read. Look up the missing field through the complete initial chain. -/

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

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}

open Typed.Invariant.Script.PushSteps
variable {n j : Nat} {addr : E .t_object_loc} {expr : E .t_ext_expr}
  {integer : E .t_int} {number : E .t_number} {ans : E (.reply .t_int)}
  {req : E (.request .t_int)} {o : Object} {c m : T}

variable {p : E .t_prim} {d : Values.Datum} {en co : Bool} {final : E .t_state}

/-- The call comes from the parent, but length is looked up on the child. -/
def Push.getter := Descriptor.accessor (some 5) none true true

theorem Push.getter_live : LiveDescriptor initial Push.getter :=
  ⟨⟨initial_state.builtin (by decide),_,Push.method⟩,trivial⟩

theorem Accessor.base_ready (valid : Text.Valid word) (live : LiveDescriptor initial desc) :
    HeapReplay.Ready (Accessor.heap valid live) (addressOf 61) (Inherited.table 61)
      ((Inherited.base 61).atN 1) ((Inherited.base 61).atN 2) := by
  have base := Accessor.child_ready valid live
  exact ⟨base.state,base.atHeap,by simp [addressOf,loc,T.ok],
    Accessor.builtin valid live (i := 61) (by decide),object_45.clean⟩

theorem Accessor.apart {field : Text} (apart : field ≠ word) (desc : Descriptor) :
    (Accessor.table word desc).own (.string field) = none := by
  have ne : Objects.Key.string field ≠ .string word := fun h => apart (by cases h; rfl)
  rw [Accessor.table,Object.own_put_other _ ne]
  rfl

theorem Accessor.object_end {field : Text} (valid : Text.Valid word)
    (live : LiveDescriptor initial desc) (unlisted : Inherited.own 61 field = none) :
    Inherited.Path (Accessor.heap valid live) field (addressOf 61) none := by
  have ready := Accessor.base_ready valid live
  have last : Inherited.Layer (Accessor.heap valid live) (addressOf 61) field
      (Inherited.own 61 field) none := .ordinary ready rfl rfl
  rw [unlisted] at last
  exact .root last

theorem Accessor.parent_miss {field : Text} (valid : Text.Valid word)
    (live : LiveDescriptor initial desc) (apart : field ≠ word)
    (unlisted : Inherited.own 61 field = none) :
    Inherited.Path (Accessor.heap valid live) field (addressOf 65537) none := by
  apply Inherited.Path.next (i := 61) _ (Accessor.object_end valid live unlisted)
  have head := Inherited.Layer.ordinary (word := field) (Accessor.holder_ready valid live) rfl rfl
  rw [Accessor.apart apart] at head
  exact head

theorem Accessor.both_miss {field : Text} (valid : Text.Valid word)
    (live : LiveDescriptor initial desc) (apart : field ≠ word)
    (unlisted : Inherited.own 61 field = none) :
    Inherited.Path (Accessor.heap valid live) field (addressOf 65538) none :=
  .next (.ordinary (Accessor.child_ready valid live) rfl rfl)
    (Accessor.parent_miss valid live apart unlisted)

theorem Push.no_length : Inherited.own 61 StringBox.name = none := by rfl

def Push.beforeGet (valid : Text.Valid word) := Accessor.heap valid Push.getter_live

theorem Push.read_absent (valid : Text.Valid word) (apart : StringBox.name ≠ word) :
    Execution.Derives cfg (.expr (Push.beforeGet valid) cx
      (F.spec_object_get_2 (WithStmt.pointer 2) F.lit27) out) ↔
      out = F.out_ter_2 (Push.beforeGet valid) (F.value_prim_1 (Push.argument false)) := by
  have path := Accessor.both_miss valid Push.getter_live apart Push.no_length
  have value : (F.value_prim_1 (Push.argument false)).val = Concrete.undef := by
    change op {} "value_prim" [Concrete.undef] = _
    exact compute_eq r1016 (single_ok (by simp [Concrete.undef,T.ok])) rfl
  have state := (Accessor.final valid Push.getter_live).state
  have result := PropertyRef.out_eq (s := Push.beforeGet valid) state.clean value
  rw [StringBox.literal]
  refine Iff.trans (path.iff (key := HeapReplay.key StringBox.name_valid)
    StringBox.name_valid rfl (Accessor.child_method valid Push.getter_live) UniqueGet.Yields.none) ?_
  exact ⟨fun eq => Subtype.ext (eq.trans result.symm),
    fun eq => (congrArg Subtype.val eq).trans result⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.getter_live
#print axioms JsProof.JSCert.Source.Accessor.base_ready
#print axioms JsProof.JSCert.Source.Accessor.apart
#print axioms JsProof.JSCert.Source.Accessor.object_end
#print axioms JsProof.JSCert.Source.Accessor.parent_miss
#print axioms JsProof.JSCert.Source.Accessor.both_miss
#print axioms JsProof.JSCert.Source.Push.no_length
#print axioms JsProof.JSCert.Source.Push.read_absent
