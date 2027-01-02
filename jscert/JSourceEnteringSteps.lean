import JSourceEnteringSetup

/-! Inversion of red_spec_entering_func_code_3 and _4. Binding and the
following administrative judgment are both issued at the fresh state.
Only the continuation uses the state returned by binding. -/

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

theorem resumed (good : StateOK ready.val)
    (run : Execution.Derives cfg (.expr fresh cx e out))
    (tree : e.val = .node "spec_entering_func_code_4" [normalOut ready.val emptyRV,k.val]) :
    Execution.Derives cfg (.expr ready cx k out) := by
  cases Local.at_spec_entering_func_code_4 run tree (quiet_normal rfl good .empty) with
  | red_spec_entering_func_code_4 _ after _ cont _ child =>
    obtain ⟨finish,same⟩ := pair_args (unwrap r693 tree).2
    have sameState : after = ready := Subtype.ext (Catch.void_input finish)
    have next : cont = k := Subtype.ext same
    subst after cont
    exact child

theorem resume_iff (good : StateOK ready.val) (ok : k.val.ok = true) :
    Execution.Derives cfg (.expr fresh cx (F.spec_entering_func_code_4_2 (F.out_void_1 ready) k) out) ↔
      Execution.Derives cfg (.expr ready cx k out) := by
  refine ⟨fun d => resumed good d ?_,fun d => .red_spec_entering_func_code_4 _ _ _ _ _ d⟩
  change op {} _ [op {} "out_void" [ready.val],k.val] = _
  rw [Catch.void_eq good]
  exact node_eq r693 (both_ok (Outcome.clean (.terminated good (.normal .empty))) ok)

theorem Entry.installed (h : Entry cfg st fn scope recvArg cmds source vs n lex fresh cx mid post ready)
    (ok : k.val.ok = true) (run : Execution.Derives cfg (.expr st caller e out))
    (tree : e.val = .node "spec_entering_func_code_3"
      [fn.val,Formal.argv vs,yes,(Binding.functionBody cmds source).val,recvArg.val,k.val]) :
    Execution.Derives cfg (.expr ready cx k out) := by
  cases Local.at_spec_entering_func_code_3 run tree (quiet rfl) with
  | red_spec_entering_func_code_3 path u inner prior _ _ target actuals strict bd receiver
      capture cont _ read allocated selected bind child =>
    obtain ⟨fnEq,argsEq,strictEq,bodyEq,thisEq,contEq⟩ := six (unwrap r692 tree).2
    have sameFn : target = fn := Subtype.ext fnEq
    have sameBody : bd = Binding.functionBody cmds source := Subtype.ext bodyEq
    have sameStrict : strict = F.true_0 := Subtype.ext (strictEq.trans true_bit.symm)
    have sameRecv : receiver = recvArg := Subtype.ext thisEq
    have sameCont : cont = k := Subtype.ext contEq
    subst target bd strict receiver cont
    have sameScope : capture = scope := h.input.readScope.mp read
    subst capture
    obtain ⟨samePath,sameState⟩ := h.layout.unique allocated
    subst path u
    have sameContext : inner = cx := selected.trans h.layout.context.symm
    rw [sameContext] at bind child
    rw [Binding.program_eq cmds h.input.text] at bind
    have done : prior = F.out_void_1 ready := (h.binding.exact argsEq).mp bind
    subst prior
    exact (resume_iff h.binding.phases.final ok).mp child

theorem Entry.install (h : Entry cfg st fn scope recvArg cmds source vs n lex fresh cx mid post ready)
    (values : args.val = Formal.argv vs) (child : Execution.Derives cfg (.expr ready cx k out)) :
    Execution.Derives cfg (.expr st caller (F.spec_entering_func_code_3_6 fn args F.true_0
      (Binding.functionBody cmds source) recvArg k) out) := by
  refine .red_spec_entering_func_code_3 lex fresh cx (F.out_void_1 ready) st caller fn args
    F.true_0 (Binding.functionBody cmds source) recvArg scope k out (h.input.readScope.mpr rfl)
    h.layout.allocated h.layout.context ?_ (.red_spec_entering_func_code_4 _ _ _ _ _ child)
  rw [Binding.program_eq cmds h.input.text]
  exact (h.binding.exact values).mpr rfl

end JsProof.JSCert.Source.Entering

#print axioms JsProof.JSCert.Source.Entering.resumed
#print axioms JsProof.JSCert.Source.Entering.resume_iff
#print axioms JsProof.JSCert.Source.Entering.Entry.installed
#print axioms JsProof.JSCert.Source.Entering.Entry.install
