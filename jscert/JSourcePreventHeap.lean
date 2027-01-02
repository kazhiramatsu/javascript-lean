import JSourcePreventNative

/-! Change exactly the extensible flag of the argument record. The
    previous locations remain live and the updated heap can be queried. -/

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

def Prevent.closed (o : Object) := {o with extensible := false}

def Prevent.current (r : HeapReplay.Ready st l o c m) : E .t_object :=
  ⟨record o c m,r.typed⟩

def Prevent.after (r : HeapReplay.Ready st l o c m) :=
  F.object_write_3 st l (F.object_with_extension_2 (Prevent.current r) F.false_0)

theorem Prevent.read (r : HeapReplay.Ready st l o c m) :
    holds (F.object_binds_3 st l a) ↔ a = Prevent.current r := by
  have check : compute {} "object_binds" [st.val,l.val,a.val] =
      some (flag (getObj st.val l.val == a.val)) := rfl
  change op {} "object_binds" [st.val,l.val,a.val] = yes ↔ _
  rw [HeapReplay.holds_iff r324 check,r.found,T.beq_iff]
  constructor
  · exact fun h => Subtype.ext h.2.symm
  · rintro rfl
    exact ⟨three_ok r.state r.pointer r.valid,rfl⟩

theorem Prevent.replaced (r : HeapReplay.Ready st l o c m) :
    (F.object_with_extension_2 (Prevent.current r) F.false_0).val =
      record (Prevent.closed o) c m := by
  change op {} "object_with_extension" [record o c m,F.false_0.val] = _
  rw [false_bit]
  exact compute_eq r368 (both_ok r.valid (Branch.boolean_clean false)) rfl

theorem Prevent.written (r : HeapReplay.Ready st l o c m) :
    (Prevent.after r).val = store st.val l.val (record (Prevent.closed o) c m) := by
  change op {} "object_write" [st.val,l.val,
    (F.object_with_extension_2 (Prevent.current r) F.false_0).val] = _
  rw [Prevent.replaced]
  exact compute_eq r373 (three_ok r.state r.pointer (r.ok _)) rfl

theorem Prevent.ready (r : HeapReplay.Ready st l o c m) :
    HeapReplay.Ready (Prevent.after r) l (Prevent.closed o) c m :=
  r.next (Prevent.written r)

theorem Prevent.state (r : HeapReplay.Ready st l o c m) (ok : StateOK st.val) :
    StateOK (Prevent.after r).val ∧ Later st.val (Prevent.after r).val := by
  rw [Prevent.written]
  exact ok.edit_record r.found rfl (fun old => ⟨old.unique,old.prototype,old.own⟩)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Prevent.read
#print axioms JsProof.JSCert.Source.Prevent.replaced
#print axioms JsProof.JSCert.Source.Prevent.written
#print axioms JsProof.JSCert.Source.Prevent.ready
#print axioms JsProof.JSCert.Source.Prevent.state
