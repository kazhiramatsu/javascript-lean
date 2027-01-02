import JSourceForInputPrograms
import JPreservationForBinding
import JPreservationLocalStatement

/-! A writable first parameter with no assumption on the surrounding lexical chain. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Concrete.Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {v : Flow.Val} {n : Nat}

variable {post : E .t_state} {b jump : Bool}

def Param.key : E .t_string := ⟨_,GuardInput.name.typed⟩

structure Param.Slot (st : E .t_state) (cx : E .t_execution_ctx) (v : Flow.Val) : Prop where
  context : Typed.Invariant.Context st.val cx.val
  strict : cx.val.atN 3 = Concrete.flag true
  first : ∃ l xs d, (cx.val.atN 0).args = l :: xs ∧
    Local.Cell st.val l d GuardInput.key false (.val v)

theorem Param.Slot.read (h : Param.Slot st cx v) (cfg : Input) :
    GuardInput.Bound cfg st cx v := by
  obtain ⟨_,_,_,front,cell⟩ := h.first
  exact (cell.shadows h.context h.strict front).read cell

theorem Param.Slot.write (h : Param.Slot st cx v) (cfg : Input) (b : Bool) :
    ∃ t, ForLoop.SetBit cfg st cx Param.key b t ∧ Param.Slot t cx (Flow.flag b) := by
  obtain ⟨l,xs,_,front,cell⟩ := h.first
  obtain ⟨t,put,_,after⟩ := ForLoop.set_cell (key:=Param.key) (execution_projects cfg)
    cell h.context h.strict front b
  exact ⟨t,put,h.context.later put.assignment.frame,h.strict,l,xs,_,front,after⟩

theorem Param.allocate (frame : Local.FreshEval st cx n)
    (strict : cx.val.atN 3 = Concrete.flag true) (live : Typed.Invariant.Value st.val (.val v)) :
    let value := live.later frame.layout.growth
    let installed := frame.record.installed GuardInput.name false value
    Param.Slot installed (Local.inEval cx n) v := by
  intro value installed
  have cell : Local.Cell installed.val (Typed.Total.Heap.index n)
      (Local.table nilV GuardInput.key false (.val v)) GuardInput.key false (.val v) :=
    frame.record.install GuardInput.name false value
  exact ⟨frame.layout.context.later (frame.record.edited GuardInput.key (Local.mode false) (.val v)).later,
    frame.inherits.2.trans strict,_,_,_,frame.lexical,cell⟩

theorem Param.available (state : StateOK st.val)
    (context : Typed.Invariant.Context st.val cx.val) (strict : cx.val.atN 3 = Concrete.flag true)
    (live : Typed.Invariant.Value st.val (.val v)) :
    ∃ s c, Param.Slot s c v := by
  obtain ⟨_,frame⟩ := Local.FreshEval.available state context
  exact ⟨_,_,Param.allocate frame strict live⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Param.Slot.read
#print axioms JsProof.JSCert.Source.Param.Slot.write
#print axioms JsProof.JSCert.Source.Param.allocate
#print axioms JsProof.JSCert.Source.Param.available
