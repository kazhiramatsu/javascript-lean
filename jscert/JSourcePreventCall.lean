import JSourcePreventOperation

/-! Recover the actual argument and the preallocated method. The
    this value is independent of the object being changed or tested. -/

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

open Typed.Invariant.Script.PreventSteps
variable {o : Object} {c m : T} {n j : Nat} {addr : E .t_object_loc}
  {expr : E .t_ext_expr} {a : E .t_object} {this arg : E .t_value}
  {b : E .t_bool} {argv : E (.seq .t_value)}

theorem Prevent.block_args (clean : this.val.ok = true) (value : x.val.ok = true) :
    Execution.Derives cfg (.expr st cx (F.spec_call_prealloc_3
      F.prealloc_object_prevent_extensions_0 this (F.sym47 x F.nil_0)) out) ↔
      Execution.Derives cfg (.expr st cx (F.spec_call_object_prevent_extensions_1_1 x) out) := by
  refine ⟨?_,fun body => .red_spec_call_object_prevent_extensions st cx x out this _
    ((Prevent.first value).mpr rfl) body⟩
  intro run
  have code := Accessor.raw_builtin_args (Setter.argument value) Prevent.block_id clean
  generalize F.spec_call_prealloc_3 F.prealloc_object_prevent_extensions_0 this
    (F.sym47 x F.nil_0) = call at run code
  have selected : Preallocated.Call cfg .prealloc_object_prevent_extensions (.expr st cx call out) :=
    Preallocated.select run code
  cases selected with
  | red_spec_call_object_prevent_extensions _ _ arg _ _ args choose body =>
    have listEq : args = F.sym47 x F.nil_0 := Subtype.ext (triple (unwrap r655 code).2).2.2
    subst args
    have argEq := (Prevent.first value).mp choose
    subst arg
    exact body

theorem Prevent.block_iff (r : HeapReplay.Ready st l o c m)
    (clean : this.val.ok = true) (ptr : addr.val.ok = true)
    (field : slot (getObj st.val addr.val) "object_call_" =
      present (.node "call_prealloc" [loc 60])) :
    Execution.Derives cfg (.expr st cx (F.spec_call_3 addr this
      (F.sym47 (F.value_object_1 l) F.nil_0)) out) ↔
      out = F.out_ter_2 (Prevent.after r) l := by
  rw [← Prevent.block_id] at field
  have good : F.prealloc_object_prevent_extensions_0.val.ok = true := by
    rw [Prevent.block_id];simp [loc,T.ok]
  have value := Accessor.receiver_ok r.pointer
  exact (Accessor.builtin_call_args (Setter.argument value) r.state ptr clean good field).trans
    ((Prevent.block_args clean value).trans (Prevent.block r))

theorem Prevent.test_args (clean : this.val.ok = true) (value : x.val.ok = true) :
    Execution.Derives cfg (.expr st cx (F.spec_call_prealloc_3
      F.prealloc_object_is_extensible_0 this (F.sym47 x F.nil_0)) out) ↔
      Execution.Derives cfg (.expr st cx (F.spec_call_object_is_extensible_1_1 x) out) := by
  refine ⟨?_,fun body => .red_spec_call_object_is_extensible st cx x out this _
    ((Prevent.first value).mpr rfl) body⟩
  intro run
  have code := Accessor.raw_builtin_args (Setter.argument value) Prevent.test_id clean
  generalize F.spec_call_prealloc_3 F.prealloc_object_is_extensible_0 this
    (F.sym47 x F.nil_0) = call at run code
  have selected : Preallocated.Call cfg .prealloc_object_is_extensible (.expr st cx call out) :=
    Preallocated.select run code
  cases selected with
  | red_spec_call_object_is_extensible _ _ arg _ _ args choose body =>
    have listEq : args = F.sym47 x F.nil_0 := Subtype.ext (triple (unwrap r655 code).2).2.2
    subst args
    have argEq := (Prevent.first value).mp choose
    subst arg
    exact body

theorem Prevent.test_iff (r : HeapReplay.Ready st l o c m)
    (clean : this.val.ok = true) (ptr : addr.val.ok = true)
    (field : slot (getObj st.val addr.val) "object_call_" =
      present (.node "call_prealloc" [loc 57])) :
    Execution.Derives cfg (.expr st cx (F.spec_call_3 addr this
      (F.sym47 (F.value_object_1 l) F.nil_0)) out) ↔
      out = F.out_ter_2 st (StringDefine.throwing o.extensible) := by
  rw [← Prevent.test_id] at field
  have good : F.prealloc_object_is_extensible_0.val.ok = true := by
    rw [Prevent.test_id];simp [loc,T.ok]
  have value := Accessor.receiver_ok r.pointer
  exact (Accessor.builtin_call_args (Setter.argument value) r.state ptr clean good field).trans
    ((Prevent.test_args clean value).trans (Prevent.probe r))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Prevent.block_args
#print axioms JsProof.JSCert.Source.Prevent.block_iff
#print axioms JsProof.JSCert.Source.Prevent.test_args
#print axioms JsProof.JSCert.Source.Prevent.test_iff
