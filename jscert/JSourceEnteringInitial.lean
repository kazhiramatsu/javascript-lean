import JSourceEntering
import JSourceBindingInitial
import JPreservationEquivalence

/-! A strict function allocated at the O3 stage in the initial heap.
Read this as a diagnostic continuation of function entry. This does not
substitute for the actual continuation of spec_call_default, which can
instead use Entry.iff and the same Binding.Session. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Entering

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal six false_bit)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st fresh mid post ready : St} {cx caller : Ctx}
  {scope lex : Local.Path} {fn : E .t_object_loc} {recvArg : E .t_value} {source : E .t_string}
  {vs : List Flow.Val} {cmds : List Param.Command} {n i : Nat}
  {e k : Expression} {args : E (.seq .t_value)} {out : E .t_out}

variable {src : String} {after : St}

theorem placed (h : Binding.Placed F.state_initial_0 Binding.root cmds (Binding.origin src) n st)
    (recv : Typed.Invariant.Value F.state_initial_0.val recvArg.val)
    (input : Formal.Values F.state_initial_0.val vs) (small : vs.length ≤ 10^10) :
    Ready st (WithStmt.pointer n) Binding.root recvArg cmds (Binding.origin src) vs :=
  ⟨h.state_ok,h.slots,Binding.origin_ok src,recv.later h.growth,
    h.growth.accessor _ Binding.caller_thrower,input.later h.growth,ArgObject.decimal small⟩

def readThis : Expression := F.expr_this_0

theorem read_code : readThis.val = atom "expr_this" := node_eq (xs := []) r277 rfl

theorem Entry.read (h : Entry cfg st fn scope recvArg cmds source vs n lex fresh cx mid post ready)
    (values : args.val = Formal.argv vs) :
    Execution.Derives cfg (.expr st caller (F.spec_entering_func_code_4 fn recvArg args readThis)
      (F.out_ter_2 ready recvArg)) :=
  h.run values (.red_expr_this _ _ _ h.layout.fields.2.2.1.symm)

theorem Entry.read_iff (h : Entry cfg st fn scope recvArg cmds source vs n lex fresh cx mid post ready)
    (values : args.val = Formal.argv vs) :
    Execution.Derives cfg (.expr st caller (F.spec_entering_func_code_4 fn recvArg args readThis) out) ↔
      out.val = normalOut ready.val recvArg.val := by
  have clean : readThis.val.ok = true := by rw [read_code]; exact Script.Global.atom_clean _
  have same : cx.val.atN 2 = recvArg.val := by rw [h.layout.exactContext]; rfl
  have action : Segment ready.val cx.val .t_ext_expr readThis.val ready.val
      (Concrete.result "normal" recvArg.val) := by
    rw [read_code,← same]
    exact .atom .receiver
  rw [h.iff values clean]
  exact action.execution_iff h.binding.phases.final h.binding.frame.context ready.property rfl cfg

theorem Entry.changed (h : Entry cfg st fn scope recvArg cmds source vs n lex fresh cx mid post ready) : ready ≠ st := by
  intro same
  have clock := h.next.counter
  rw [same] at clock
  have bad : n = n + 3 := index_inj.mp (h.layout.allocation.counter.symm.trans clock)
  omega

theorem Entry.session (h : Entry cfg st fn scope recvArg cmds source vs n lex fresh cx mid post ready)
    (accepted : Param.accept src = some cmds) :
    ∃ after, Binding.Session cfg fresh cx fn (index n) vs src cmds (n+1) mid post ready after := by
  obtain ⟨after,complete⟩ := h.binding.complete
  exact ⟨after,accepted,h.input.formatted,h.binding,complete⟩

theorem initial (cfg : Input) (accepted : Param.accept src = some cmds)
    (recv : Typed.Invariant.Value F.state_initial_0.val recvArg.val)
    (input : Formal.Values F.state_initial_0.val vs) (small : vs.length ≤ 10^10) :
    ∃ n st lex fresh cx mid post ready after,
      Binding.Placed F.state_initial_0 Binding.root cmds (Binding.origin src) n st ∧
      Entry cfg st (WithStmt.pointer n) Binding.root recvArg cmds (Binding.origin src) vs
        (n+1) lex fresh cx mid post ready ∧
      Binding.Session cfg fresh cx (WithStmt.pointer n) (index (n+1)) vs src cmds (n+2)
        mid post ready after ∧
      Execution.Derives cfg (.expr st Binding.caller
        (F.spec_entering_func_code_4 (WithStmt.pointer n) recvArg input.terms readThis)
        (F.out_ter_2 ready recvArg)) := by
  obtain ⟨n,st,obj⟩ := Binding.placement src cmds
  obtain ⟨lex,fresh,cx,mid,post,ready,entry⟩ := (placed obj recv input small).atCounter cfg obj.next
  obtain ⟨after,session⟩ := entry.session accepted
  exact ⟨n,st,lex,fresh,cx,mid,post,ready,after,obj,entry,session,entry.read rfl⟩

end JsProof.JSCert.Source.Entering

#print axioms JsProof.JSCert.Source.Entering.placed
#print axioms JsProof.JSCert.Source.Entering.read_code
#print axioms JsProof.JSCert.Source.Entering.Entry.read
#print axioms JsProof.JSCert.Source.Entering.Entry.read_iff
#print axioms JsProof.JSCert.Source.Entering.Entry.changed
#print axioms JsProof.JSCert.Source.Entering.Entry.session
#print axioms JsProof.JSCert.Source.Entering.initial
