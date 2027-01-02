import JSourcePushGetterChain
import JSourceReceiverAgreement

/-! An inherited zero-argument push getter creates a writable length on its receiver and returns positive zero. -/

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

variable {field : Text}

theorem Push.getter_frame (valid : Text.Valid word) (apart : StringBox.name ≠ word)
    (cfg : Input) (cx : E .t_execution_ctx) :
    let s := Push.beforeGet valid
    let t := Push.afterGet valid
    Property.Frame s t (WithStmt.pointer 2) StringBox.name ∧
    Property.readOwn t.val (Heap.address 2) Objects.Assign.lengthKey = some (.fresh Push.zeroValue) ∧
    getObj t.val (loc 65537) = getObj s.val (loc 65537) ∧ t ≠ s := by
  obtain ⟨frame,added,diff,_⟩ := Push.add_length valid apart cfg cx
  exact ⟨frame,added,frame.elsewhere _ (fun eq => absurd ((address_inj (i:=1) (j:=2)).mp eq) (by decide)),diff⟩

theorem Push.getter_body (valid : Text.Valid word) (apart : StringBox.name ≠ word) :
    Execution.Derives cfg (.expr (Push.beforeGet valid) cx
      (F.spec_call_3 (Binder.address 5) (F.value_object_1 (addressOf 65538)) F.nil_0) out) ↔
      out.val = normalOut (Push.afterGet valid).val (num .posZero) := by
  have state := (Accessor.final valid Push.getter_live).state
  have field : slot (getObj (Push.beforeGet valid).val (loc 5)) "object_call_" =
      Concrete.present (.node "call_prealloc" [loc 5]) := by
    rw [Push.beforeGet,Accessor.builtin _ _ (by decide)]
    exact Push.method
  obtain ⟨frame,_,_,put⟩ := Push.add_length valid apart cfg cx
  exact Push.update (addr := Binder.address 5) (n := 2) state state frame.state
    (by change (loc 5).ok = true; simp [loc,T.ok]) field (Push.input_value false)
    (fun _ => Push.read_absent valid apart) put

theorem Push.getter_read (valid : Text.Valid word) (apart : StringBox.name ≠ word) :
    Execution.Derives cfg (.expr (Push.beforeGet valid) cx
      (F.spec_object_get_2 (addressOf 65538) (HeapReplay.key valid)) out) ↔
      out.val = normalOut (Push.afterGet valid).val (num .posZero) := by
  have path := Accessor.path valid Push.getter_live
  exact (Accessor.call (i := 5) path valid rfl (Accessor.child_method valid Push.getter_live)).trans
    (Push.getter_body valid apart)

theorem Push.getter_statement (valid : Text.Representable word) (apart : StringBox.name ≠ word)
    (cfg : Input) (strict dot : Bool) (out : E .t_out) :
    let cx := Receiver.context 65538 strict
    let e := Receiver.access (HeapReplay.key valid.1) dot
    Execution.Derives cfg (.stat (Push.beforeGet valid.1) cx (F.stat_expr_1 e) out) ↔
      out.val = normalOut (Push.afterGet valid.1).val (num .posZero) := by
  intro cx e
  have state := (Accessor.final valid.1 Push.getter_live).state
  have self := Receiver.child valid.1 Push.getter_live
  have target := Receiver.target state self (key := HeapReplay.key valid.1) rfl valid cfg strict dot
  have frame := (Push.getter_frame valid.1 apart cfg cx).1
  refine (Receiver.getter (n := 5) (e := e) (l := addressOf 65538)
    (key := HeapReplay.key valid.1) target state rfl rfl valid.1
    (Accessor.path valid.1 Push.getter_live) (Accessor.child_method valid.1 Push.getter_live)
    ?_).trans (Push.getter_body valid.1 apart)
  intro o body
  exact Receiver.normal frame.state.clean (StringPut.value Push.zeroValue)
    ((Push.getter_body valid.1 apart).mp body)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.getter_frame
#print axioms JsProof.JSCert.Source.Push.getter_body
#print axioms JsProof.JSCert.Source.Push.getter_read
#print axioms JsProof.JSCert.Source.Push.getter_statement
