import JSourceAbruptSetter
import JSourceReceiverAgreement

/-! The same inherited property has a throwing getter and a throwing
    setter. An assignment whose operand reads it must stop at the getter. -/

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
  {ans : E (.reply .t_value)} {entry : E .t_state} {a : E .t_resvalue}
  {lhs rhs : E .t_expr} {expr : E .t_ext_expr}

def Accessor.read_error (valid : Text.Valid word) :=
  let ok := Accessor.final valid Accessor.restricted_live
  TypeErrorBox.thrown ok.state ok.alloc

theorem Accessor.stops (valid : Text.Representable word) (cfg : Input) (strict dot : Bool) :
    Stops cfg (Accessor.poisoned valid.1) (Receiver.context 65538 strict)
      (Receiver.access (HeapReplay.key valid.1) dot) (Accessor.read_error valid.1) := by
  have h := Accessor.final valid.1 Accessor.restricted_live
  have target := Receiver.target h.state (Receiver.child valid.1 Accessor.restricted_live)
    (key:=HeapReplay.key valid.1) rfl valid cfg strict dot
  have image := TypeErrorBox.abrupt h.state h.alloc
  have get := (Accessor.denied valid.1 cfg (Receiver.context 65538 strict)).2.1
  refine Stops.of_getter (l:=addressOf 65538) (key:=HeapReplay.key valid.1)
    target h.state rfl rfl (Receiver.type_error h.state h.alloc) ?_
  intro o
  exact (get o).trans ⟨fun h => Subtype.ext (h.trans image.symm),fun h => h ▸ image⟩

theorem Accessor.stopped_chain (valid : Text.Representable word) (cfg : Input)
    (strict dot : Bool) (outer : List Bool) :
    Stops cfg (Accessor.poisoned valid.1) (Receiver.context 65538 strict)
      (Setter.chain valid outer (Receiver.access (HeapReplay.key valid.1) dot))
      (Accessor.read_error valid.1) :=
  Stops.chain (Accessor.final valid.1 Accessor.restricted_live).state
    (Receiver.child valid.1 Accessor.restricted_live) valid outer
    (Accessor.stops valid cfg strict dot)

theorem Accessor.thrown (valid : Text.Representable word) (cfg : Input)
    (strict dot : Bool) (outer : List Bool) :
    let s := Accessor.poisoned valid.1
    let e := Setter.chain valid outer (Receiver.access (HeapReplay.key valid.1) dot)
    Execution.Derives cfg (.stat s (Receiver.context 65538 strict) (F.stat_expr_1 e) out) ↔
      out.val = done (TypeErrorBox.outHeap s 3) (Concrete.result "throw" (Heap.address 3)) := by
  have h := Accessor.final valid.1 Accessor.restricted_live
  have eq := TypeErrorBox.abrupt h.state h.alloc
  exact (Accessor.stopped_chain valid cfg strict dot outer).statement.trans
    ⟨fun he => he ▸ eq,fun he => Subtype.ext (he.trans eq.symm)⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Accessor.stops
#print axioms JsProof.JSCert.Source.Accessor.stopped_chain
#print axioms JsProof.JSCert.Source.Accessor.thrown
