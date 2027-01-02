import JSourceFormalParameters

/-! Construct the exact cell used by the body through the formal-parameter rules. -/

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

open Typed.Total.Heap Local
open Script.Global (Expression quiet quiet_normal)
variable {post : E .t_state} {e : Expression} {out : E .t_out}
  {l d k x y a : T} {strict : Bool} {args : E (.seq .t_value)}
  {env : E .t_env_loc} {key : E .t_string}

open Script.Global (six seven nil_eq bit_out false_bit)
variable {mid : E .t_state} {xs rest : T}

variable {bit : Bool} {name : T}

variable {vs : List Flow.Val} {s t : T}

theorem Formal.entry (cfg : Input) (record : Record st.val l nilV)
    (context : Typed.Invariant.Context st.val cx.val) (strict : cx.val.atN 3 = Concrete.flag true)
    {outer : List T} (first : (cx.val.atN 0).args = l :: outer)
    (input : Formal.Values st.val vs) :
    ∃ next, Formal.Binds cfg st cx vs l GuardInput.key true next ∧
      Param.Slot next cx (GuardInput.actual vs) := by
  let next := record.installed GuardInput.name false input.input
  have cell : Cell next.val l (table nilV GuardInput.key false (.val (GuardInput.actual vs)))
      GuardInput.key false (.val (GuardInput.actual vs)) :=
    record.install GuardInput.name false input.input
  have growth := (record.edited GuardInput.key (mode false) (.val (GuardInput.actual vs))).later
  exact ⟨next,Formal.fresh cfg cx record GuardInput.name rfl true input,
    context.later growth,strict,_,_,_,first,cell⟩

theorem Formal.frame (cfg : Input) (frame : Local.FreshEval st cx n)
    (strict : cx.val.atN 3 = Concrete.flag true) (input : Formal.Values st.val vs) :
    ∃ next, Formal.Binds cfg frame.store (Local.inEval cx n) vs (Typed.Total.Heap.index n)
      GuardInput.key true next ∧ Param.Slot next (Local.inEval cx n) (GuardInput.actual vs) :=
  Formal.entry cfg frame.record frame.layout.context (frame.inherits.2.trans strict) frame.lexical
    (input.later frame.layout.growth)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Formal.entry
#print axioms JsProof.JSCert.Source.Formal.frame
