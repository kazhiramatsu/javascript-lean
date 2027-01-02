import JSourcePushStrict

/-! An unchanged length is still written. No premise assumes an answer to the read or the write. -/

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

theorem Push.denied {p : E .t_prim} {d : Values.Datum} {en co : Bool}
    (h : Property.Present st (WithStmt.pointer n) F.lit27 (.data (.primitive d) false en co))
    (read : Property.Readable st (WithStmt.pointer n))
    (write : Property.Methods st (WithStmt.pointer n))
    (alloc : Allocation st.val j) (raw : p.val = .val (.primitive d))
    (ptr : addr.val.ok = true)
    (field : slot (getObj st.val addr.val) "object_call_" =
      present (.node "call_prealloc" [loc 5])) :
    Execution.Derives cfg (.expr st cx (F.spec_call_3 addr (WithStmt.boxed n) F.nil_0) out) ↔
      out = TypeErrorBox.thrown h.state alloc := by
  have value : (Push.length p).val.ok = true := by rw [Push.length_value raw]; simp [num,T.ok]
  rw [Push.reduce h.state h.state ptr field raw (fun _ => Push.read_own h read raw)]
  exact Push.write_abrupt (Receiver.type_error h.state alloc) h.pointer value
    (fun _ => Push.read_only h write alloc value)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.denied
