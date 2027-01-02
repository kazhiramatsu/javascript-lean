import JSourcePushUint

/-! A primitive length read determines a single strict write. The conversion, argument count and receiver are fixed by the call. -/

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

variable {p : E .t_prim} {d : Values.Datum}

def Push.length (p : E .t_prim) : E .t_value :=
  F.value_prim_1 (F.prim_number_1 (F.JsNumber_of_int_1 (Push.uint p)))

theorem Push.length_value (raw : p.val = .val (.primitive d)) :
    (Push.length p).val = num (.ofInt (truncated (toNum d) % 4294967296)) := by
  let z := truncated (toNum d) % 4294967296
  change op {} "value_prim" [op {} "prim_number" [op {} "JsNumber.of_int"
    [(Push.uint p).val]]] = _
  rw [Push.uint_value raw,compute_eq (v := num (.ofInt z)) r62 (single_ok (by simp [T.ok])) rfl,
    compute_eq (v := num (.ofInt z)) r439 (single_ok (by simp [num,T.ok])) rfl]
  exact compute_eq r1016 (single_ok (by simp [num,T.ok])) rfl

theorem Push.after_read (ok : StateOK post.val) (ptr : l.val.ok = true)
    (raw : p.val = .val (.primitive d)) :
    Execution.Derives cfg (.expr st cx
      (F.spec_call_array_proto_push_2_3 l F.nil_0 (F.out_ter_2 post (F.value_prim_1 p))) out) ↔
    Execution.Derives cfg (.expr post cx
      (F.spec_call_array_proto_push_5_2 l (Push.length p)) out) := by
  have val : (F.value_prim_1 p).val = .val (.primitive d) := by
    change op {} "value_prim" [p.val] = _
    rw [raw]
    exact compute_eq r1016 (single_ok (by simp [T.ok])) rfl
  have good : (Push.uint p).val.ok = true := by rw [Push.uint_value raw]; simp [T.ok]
  rw [Push.cast ok ptr val]
  simp only [Push.uint32 ok raw,exists_eq_left,Push.start_loop ok ptr good,Push.empty ptr good]
  rfl

theorem Push.reduce (ok : StateOK st.val) (final : StateOK post.val)
    (ptr : addr.val.ok = true)
    (field : slot (getObj st.val addr.val) "object_call_" =
      present (.node "call_prealloc" [loc 5]))
    (raw : p.val = .val (.primitive d))
    (read : ∀ ret, Execution.Derives cfg (.expr st cx
      (F.spec_object_get_2 (WithStmt.pointer n) F.lit27) ret) ↔
        ret = F.out_ter_2 post (F.value_prim_1 p)) :
    Execution.Derives cfg (.expr st cx (F.spec_call_3 addr (WithStmt.boxed n) F.nil_0) out) ↔
    Execution.Derives cfg (.expr post cx
      (F.spec_call_array_proto_push_5_2 (WithStmt.pointer n) (Push.length p)) out) := by
  rw [Push.invoke ok ptr field,Push.read ok]
  simp only [read,exists_eq_left,
    Push.after_read (l := WithStmt.pointer n) final (WithStmt.pointer_clean n) raw]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.length_value
#print axioms JsProof.JSCert.Source.Push.after_read
#print axioms JsProof.JSCert.Source.Push.reduce
