import JSourcePreventCall

/-! Compose ordinary Put with a native setter. It affects the object
    denoted by the right-hand side, even when the receiver is distinct. -/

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
variable {g : Option Nat} {en co : Bool} {lhs rhs : E .t_expr}
  {entry middle : E .t_state} {k : Nat}

theorem Prevent.put (r : HeapReplay.Ready st l o c m) (ok : StateOK st.val)
    (path : Inherited.Path st word addr (some (.accessor g (some i) en co)))
    (slots : Property.Methods st addr)
    (valid : Text.Valid word) (name : key.val = units word) (bit : b.val.ok = true)
    (field : slot (getObj st.val (loc i)) "object_call_" =
      present (.node "call_prealloc" [loc 60])) :
    Execution.Derives cfg (.expr st cx
      (F.spec_object_put_4 addr key (F.value_object_1 l) b) out) ↔
      out = F.out_void_1 (Prevent.after r) := by
  obtain ⟨j,locEq⟩ := Stored.typed l.property r.pointer
  have actual := (Property.receiver r.pointer).trans locEq
  have final := (Prevent.state r ok).1
  have live := (final.domain l.val).mpr (bound_record (Prevent.ready r).found)
  rw [locEq] at live
  exact Setter.success (returned:=.object j) (item:=F.value_object_1 l) path ok slots
    valid name (Accessor.receiver_ok r.pointer) bit
    (fun _ => Prevent.block_iff (addr:=addressOf i) r (Accessor.receiver_ok path.valid.2)
      (by simp [addressOf,loc,T.ok]) field) final actual (.object live)

theorem Prevent.assignment
    (left : Local.Target cfg entry cx lhs.val middle (PropertyRef.raw k word strict))
    (right : Local.Evaluation cfg middle cx rhs.val st (F.value_object_1 l).val)
    (r : HeapReplay.Ready st l o c m)
    (path : Inherited.Path st word addr (some (.accessor g (some i) en co)))
    (slots : Property.Methods st addr) (ptr : addr.val = loc k)
    (valid : Text.Valid word) (name : key.val = units word)
    (field : slot (getObj st.val (loc i)) "object_call_" =
      present (.node "call_prealloc" [loc 60])) :
    Local.Evaluation cfg entry cx (F.expr_assign_3 lhs F.None_0 rhs).val
      (Prevent.after r) (F.value_object_1 l).val :=
  Setter.evaluation left right ptr name (fun _ => Prevent.put r right.final path slots valid
    name (StringDefine.clean strict) field) (Prevent.state r right.final).1
    (Prevent.state r right.final).2

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Prevent.put
#print axioms JsProof.JSCert.Source.Prevent.assignment
