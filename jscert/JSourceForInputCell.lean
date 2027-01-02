import JSourceForFlowPrograms
import JSourcePushRepeatAgreement
import JPreservationLocalEvalFresh
import JPreservationLocalLaws

/-! Install x in a fresh declarative record and recover its value through identifier resolution. -/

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

def GuardInput.key := units Push.xKey

theorem GuardInput.name : Name GuardInput.key := ⟨_,rfl,Push.x_valid⟩

def GuardInput.Bound (cfg : Concrete.Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (v : Flow.Val) :=
  Local.Evaluation cfg st cx (Local.identifier GuardInput.key) st (.val v)

theorem GuardInput.bind (cfg : Concrete.Input) (frame : Local.FreshEval st cx n)
    (strict : cx.val.atN 3 = Concrete.flag true) (live : Typed.Invariant.Value st.val (.val v)) :
    let value := live.later frame.layout.growth
    let installed := frame.record.installed GuardInput.name false value
    GuardInput.Bound cfg installed (Local.inEval cx n) v := by
  intro value installed
  have cell : Local.Cell installed.val (Typed.Total.Heap.index n)
      (Local.table nilV GuardInput.key false (.val v)) GuardInput.key false (.val v) :=
    frame.record.install GuardInput.name false value
  have initialized : Typed.Invariant.Context installed.val (Local.inEval cx n).val :=
    frame.layout.context.later (frame.record.edited GuardInput.key (Local.mode false) (.val v)).later
  exact (cell.shadows (cfg:=cfg) initialized (frame.inherits.2.trans strict) frame.lexical).read cell

theorem GuardInput.available (cfg : Concrete.Input) (state : StateOK st.val)
    (context : Typed.Invariant.Context st.val cx.val) (strict : cx.val.atN 3 = Concrete.flag true)
    (live : Typed.Invariant.Value st.val (.val v)) :
    ∃ s c, GuardInput.Bound cfg s c v := by
  obtain ⟨_,frame⟩ := Local.FreshEval.available state context
  exact ⟨_,_,GuardInput.bind cfg frame strict live⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.GuardInput.name
#print axioms JsProof.JSCert.Source.GuardInput.bind
#print axioms JsProof.JSCert.Source.GuardInput.available
