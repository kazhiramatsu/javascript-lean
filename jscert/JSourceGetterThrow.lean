import JSourceGetterPrealloc
import JSourceRejectUnique
import JSitePreallocSelect

/-! ES5's strict arguments thrower. Recover the preallocated function
    body from the actual call even in the presence of all other built-ins.
    The error is allocated at the next address of the incoming state. -/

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


theorem Accessor.raw_builtin_args
    {argv : E (.seq .t_value)} (args_ok : argv.val.ok = true) {builtin : E .t_prealloc} (address : builtin.val = loc i)
    (clean : receiver.val.ok = true) :
    (F.spec_call_prealloc_3 builtin receiver argv).val =
      .node "spec_call_prealloc" [loc i,receiver.val,argv.val] := by
  change op {} "spec_call_prealloc" [builtin.val,receiver.val,argv.val] = _
  rw [address]
  exact node_eq r655 (by simp [loc,T.ok,clean,args_ok])

theorem Accessor.raw_builtin {builtin : E .t_prealloc} (address : builtin.val = loc i)
    (clean : receiver.val.ok = true) :
    (F.spec_call_prealloc_3 builtin receiver F.nil_0).val =
      .node "spec_call_prealloc" [loc i,receiver.val,nilV] := by
  rw [Accessor.raw_builtin_args Accessor.empty_clean address clean,Accessor.empty_args]

theorem Accessor.thrower_args
    {argv : E (.seq .t_value)} (args_ok : argv.val.ok = true) (clean : receiver.val.ok = true) :
    Execution.Derives cfg (.expr st cx
      (F.spec_call_prealloc_3 F.prealloc_throw_type_error_0 receiver argv) out) ↔
    Execution.Derives cfg (.expr st cx (F.spec_error_1 F.native_error_type_0) out) := by
  refine ⟨?_,fun body => .red_spec_call_throw_type_error st cx out receiver argv body⟩
  intro ran
  have code := Accessor.raw_builtin_args args_ok thrower_identity clean
  generalize F.spec_call_prealloc_3 F.prealloc_throw_type_error_0 receiver argv = expr at ran code
  have selected : Preallocated.Call cfg .prealloc_throw_type_error (.expr st cx expr out) :=
    Preallocated.select ran code
  cases selected with
  | red_spec_call_throw_type_error _ _ _ _ _ body => exact body

theorem Accessor.thrower (clean : receiver.val.ok = true) :
    Execution.Derives cfg (.expr st cx
      (F.spec_call_prealloc_3 F.prealloc_throw_type_error_0 receiver F.nil_0) out) ↔
    Execution.Derives cfg (.expr st cx (F.spec_error_1 F.native_error_type_0) out) :=
  Accessor.thrower_args (argv:=F.nil_0) Accessor.empty_clean clean

theorem Accessor.builtin_iff {n : Nat} (ok : StateOK st.val) (whereAt : Allocation st.val n)
    (addr : fn.val.ok = true) (clean : receiver.val.ok = true)
    (field : slot (getObj st.val fn.val) "object_call_" =
      present (.node "call_prealloc" [loc 73])) :
    Execution.Derives cfg (.expr st cx (F.spec_call_3 fn receiver F.nil_0) out) ↔
      out = TypeErrorBox.thrown ok whereAt := by
  rw [← thrower_identity] at field
  have good : F.prealloc_throw_type_error_0.val.ok = true := by
    rw [thrower_identity];simp [loc,T.ok]
  rw [Accessor.builtin_call ok.clean addr clean good field,Accessor.thrower clean]
  exact TypeErrorBox.iff ok whereAt

theorem Accessor.receiver_ok (clean : l.val.ok = true) : (F.value_object_1 l).val.ok = true := by
  obtain ⟨j,raw⟩ := Stored.typed l.property clean
  rw [show (F.value_object_1 l).val = loc j from Binder.location_image raw]
  simp [loc,T.ok]

theorem Accessor.throws {n : Nat} (ok : StateOK st.val) (whereAt : Allocation st.val n)
    (path : Inherited.Path st word l (some (.accessor (some i) setter e f)))
    (valid : Text.Valid word) (name : key.val = units word)
    (get : slot (getObj st.val l.val) "object_get_" = atom "builtin_get_default")
    (field : slot (getObj st.val (loc i)) "object_call_" =
      present (.node "call_prealloc" [loc 73])) :
    Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) out) ↔
      out.val = done (TypeErrorBox.outHeap st n) (Concrete.result "throw" (Heap.address n)) := by
  rw [Accessor.call path valid name get,
    Accessor.builtin_iff ok whereAt (by simp [Binder.address,loc,T.ok])
      (Accessor.receiver_ok path.valid.2) field]
  have shape := TypeErrorBox.abrupt ok whereAt
  exact ⟨fun eq => eq ▸ shape,fun eq => Subtype.ext (eq.trans shape.symm)⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Accessor.raw_builtin_args
#print axioms JsProof.JSCert.Source.Accessor.raw_builtin
#print axioms JsProof.JSCert.Source.Accessor.thrower_args
#print axioms JsProof.JSCert.Source.Accessor.thrower
#print axioms JsProof.JSCert.Source.Accessor.builtin_iff
#print axioms JsProof.JSCert.Source.Accessor.receiver_ok
#print axioms JsProof.JSCert.Source.Accessor.throws
