import JSourcePushBridge

/-! A successful length write returns the computed length in the post-write store. -/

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

def Push.newSize (d : Values.Datum) : Values.Number :=
  .ofInt (truncated (toNum d) % 4294967296)

theorem Push.write_success (state : StateOK final.val) (ptr : l.val.ok = true)
    (value : x.val.ok = true)
    (put : ∀ ret, Execution.Derives cfg (.expr st cx
      (F.spec_object_put_4 l F.lit27 x F.throw_true_0) ret) ↔
        ret.val = normalOut final.val emptyRV) :
    Execution.Derives cfg (.expr st cx (F.spec_call_array_proto_push_5_2 l x) out) ↔
      out = F.out_ter_2 final x := by
  rw [Push.write ptr value]
  constructor
  · rintro ⟨ret,run,next⟩
    exact (Push.finish state value ((put _).mp run)).mp next
  intro eq
  have empty := void_result state
  exact ⟨_,(put _).mpr empty,(Push.finish state value empty).mpr eq⟩

theorem Push.update (state : StateOK st.val) (changed : StateOK post.val)
    (last : StateOK final.val) (ptr : addr.val.ok = true)
    (field : slot (getObj st.val addr.val) "object_call_" =
      Concrete.present (.node "call_prealloc" [loc 5]))
    (raw : p.val = .val (.primitive d))
    (read : ∀ ret, Execution.Derives cfg (.expr st cx
      (F.spec_object_get_2 (WithStmt.pointer n) F.lit27) ret) ↔
        ret = F.out_ter_2 post (F.value_prim_1 p))
    (put : ∀ ret, Execution.Derives cfg (.expr post cx
      (F.spec_object_put_4 (WithStmt.pointer n) F.lit27 (Push.length p) F.throw_true_0) ret) ↔
        ret.val = normalOut final.val emptyRV) :
    Execution.Derives cfg (.expr st cx (F.spec_call_3 addr (WithStmt.boxed n) F.nil_0) out) ↔
      out.val = normalOut final.val (num (Push.newSize d)) := by
  have clean : (Push.length p).val.ok = true := by rw [Push.length_value raw]; simp [num,T.ok]
  have emitted : (F.out_ter_2 final (Push.length p)).val =
      normalOut final.val (num (Push.newSize d)) := PropertyRef.out_eq last.clean (Push.length_value raw)
  rw [Push.reduce state changed ptr field raw read,
    Push.write_success (l := WithStmt.pointer n) last (WithStmt.pointer_clean n) clean put,
    ← emitted]
  exact ⟨congrArg Subtype.val,Subtype.ext⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.write_success
#print axioms JsProof.JSCert.Source.Push.update
