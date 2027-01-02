import JSourcePushEffectPut

/-! A writable data descriptor either keeps the old state or changes just the length field. The result and the complete frame are exact. -/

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

def Push.stored (d : Values.Datum) : Objects.Value := .primitive (.number (Push.newSize d))

theorem Push.writable (normal : Property.Ordinary o c m)
    (heap : HeapReplay.Ready st (WithStmt.pointer n) o c m)
    (state : StateOK st.val) (read : Property.Readable st (WithStmt.pointer n))
    (found : o.own Objects.Assign.lengthKey = some (.data (.primitive d) true en co))
    (raw : p.val = .val (.primitive d)) (ptr : addr.val.ok = true)
    (field : slot (getObj st.val addr.val) "object_call_" =
      Concrete.present (.node "call_prealloc" [loc 5]))
    (cfg : Input) (cx : E .t_execution_ctx) :
    let next := Property.edited heap StringBox.name_valid (.primitive d) (Push.stored d) en co
    Property.Frame st next (WithStmt.pointer n) StringBox.name ∧
    Property.readOwn next.val (Heap.address n) Objects.Assign.lengthKey =
      some (.data (Push.stored d) true en co) ∧
    (next = st ↔ Objects.Value.primitive d = Push.stored d) ∧
    ∀ out, Execution.Derives cfg (.expr st cx
      (F.spec_call_3 addr (WithStmt.boxed n) F.nil_0) out) ↔
      out.val = normalOut next.val (num (Push.newSize d)) := by
  have value : (Push.length p).val = .val (Push.stored d) := Push.length_value raw
  have live : Typed.Invariant.Value st.val (.val (Push.stored d)) :=
    .primitive (.number _)
  have enabled : F.throw_true_0.val.ok = true := by rw [Property.throwing]; simp [yes,flag,T.ok]
  have update := normal.data_iff heap StringBox.name_valid state found enabled value live cfg cx
  have old : Property.Present st (WithStmt.pointer n) F.lit27
      (.data (.primitive d) true en co) := by
    rw [StringBox.literal]
    exact normal.present heap StringBox.name_valid state found
  refine ⟨update.1,update.2.1,update.2.2.1,?_⟩
  intro out
  apply Push.update state state update.1.state ptr field raw (fun _ => Push.read_own old read raw)
  rw [StringBox.literal]
  exact update.2.2.2

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.writable
