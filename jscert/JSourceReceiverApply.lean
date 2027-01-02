import JSourceReceiverLift

/-! Supply an arbitrary getter body. Only require the shape of the
    outcomes of the actual zero-argument call. This keeps effects
    of the body and all choices made by its semantics. -/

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


variable {raised : E .t_out} {req : E (.request .t_value)}
  {ans : E (.reply .t_value)} {ref : E .t_ref} {entry : E .t_state}

theorem Receiver.getter {n : Nat} {setter : Option Nat} {enumerable configurable : Bool}
    (target : Local.Target cfg entry cx e.val st (PropertyRef.raw i word strict))
    (state : StateOK st.val) (addr : l.val = loc i) (name : key.val = units word)
    (valid : Text.Valid word)
    (path : Inherited.Path st word l (some (.accessor (some n) setter enumerable configurable)))
    (method : slot (getObj st.val l.val) "object_get_" = atom "builtin_get_default")
    (body : ∀ o, Execution.Derives cfg (.expr st cx
      (F.spec_call_3 (Binder.address n) (F.value_object_1 l) F.nil_0) o) →
      Receiver.Admissible o) :
    Execution.Derives cfg (.stat entry cx (F.stat_expr_1 e) out) ↔
      Execution.Derives cfg (.expr st cx
        (F.spec_call_3 (Binder.address n) (F.value_object_1 l) F.nil_0) out) := by
  have step := fun o => Accessor.call (cfg := cfg) (cx := cx) (out := o) path valid name method
  exact (Receiver.lift target state addr name
    (fun o read => body o ((step o).mp read))).trans (step out)

theorem Receiver.type_error {n : Nat} (ok : StateOK st.val) (whereAt : Allocation st.val n) :
    Receiver.Jump (TypeErrorBox.thrown ok whereAt) :=
  .inr ⟨_,_,TypeErrorBox.abrupt ok whereAt,(TypeErrorBox.written ok whereAt).1,
    .raised (TypeErrorBox.live ok whereAt),by
      change ("restype_throw" : String) ≠ "restype_normal"
      decide⟩

theorem Receiver.denied (valid : Text.Representable word) (cfg : Input) (strict dot : Bool)
    (out : E .t_out) :
    let s := Accessor.poisoned valid.1
    let e := Receiver.access (HeapReplay.key valid.1) dot
    let after := insertObject s.val 3 TypeErrorBox.raw
    Execution.Derives cfg (.stat s (Receiver.context 65538 strict) (F.stat_expr_1 e) out) ↔
      out.val = done after (Concrete.result "throw" (Heap.address 3)) := by
  intro s e after
  have ready := Accessor.final valid.1 Accessor.restricted_live
  have self := Receiver.child valid.1 Accessor.restricted_live
  have target := Receiver.target ready.state self (key := HeapReplay.key valid.1)
    rfl valid cfg strict dot
  have jump := Receiver.type_error ready.state ready.alloc
  have image := TypeErrorBox.abrupt ready.state ready.alloc
  have observed := (Accessor.denied valid.1 cfg (Receiver.context 65538 strict)).2.1
  refine (jump.statement (e := e) (l := addressOf 65538) (key := HeapReplay.key valid.1)
    target ready.state rfl rfl ?_).trans ?_
  · intro o
    exact (observed o).trans ⟨fun h => Subtype.ext (h.trans image.symm),fun h => h ▸ image⟩
  · exact ⟨fun h => h ▸ image,fun h => Subtype.ext (h.trans image.symm)⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Receiver.getter
#print axioms JsProof.JSCert.Source.Receiver.type_error
#print axioms JsProof.JSCert.Source.Receiver.denied
