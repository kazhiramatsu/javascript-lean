import JSourceEnteringSteps

/-! Strict function entry, JsPrettyRules.v §10.4.3. The strictness bit
comes from the code read off the function object. Every derivation must
skip the three sloppy cases, including primitive boxing via stage 2.
No condition is imposed on the result of the continuation. -/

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

theorem enabled : F.strictness_true_0 = F.true_0 := by
  have bit : F.strictness_true_0.val = yes := compute_eq (xs := []) r986 rfl rfl
  exact Subtype.ext (bit.trans true_bit.symm)

theorem disabled : F.strictness_false_0.val ≠ yes := by
  have bit : F.strictness_false_0.val = no := compute_eq (xs := []) r985 rfl rfl
  rw [bit]
  intro eq
  cases eq

theorem Entry.strict (h : Entry cfg st fn scope recvArg cmds source vs n lex fresh cx mid post ready)
    (ok : k.val.ok = true) (run : Execution.Derives cfg (.expr st caller e out))
    (tree : e.val = .node "spec_entering_func_code_1"
      [fn.val,Formal.argv vs,(Binding.functionBody cmds source).val,recvArg.val,yes,k.val]) :
    Execution.Derives cfg (.expr ready cx k out) := by
  cases Local.at_spec_entering_func_code_1 run tree (quiet rfl) with
  | red_spec_entering_func_code_1_strict _ _ target actuals bd receiver cont _ child =>
    obtain ⟨fnEq,argsEq,bodyEq,thisEq,_,contEq⟩ := six (unwrap r690 tree).2
    apply h.installed ok child
    change op {} _ [target.val,actuals.val,F.true_0.val,bd.val,receiver.val,cont.val] = _
    rw [fnEq,argsEq,true_bit,bodyEq,thisEq,contEq]
    apply node_eq r692
    simp [h.input.valid,h.input.actual.list.2,yes_clean,Binding.function_ok cmds h.input.text,
      h.input.receiver.clean,ok]
  | red_spec_entering_func_code_1_null_or_undef =>
    exact (disabled (six (unwrap r690 tree).2).2.2.2.2.1).elim
  | red_spec_entering_func_code_1_not_object =>
    exact (disabled (six (unwrap r690 tree).2).2.2.2.2.1).elim
  | red_spec_entering_func_code_1_object =>
    exact (disabled (six (unwrap r690 tree).2).2.2.2.2.1).elim

theorem Entry.force (h : Entry cfg st fn scope recvArg cmds source vs n lex fresh cx mid post ready)
    (ok : k.val.ok = true) (run : Execution.Derives cfg (.expr st caller e out))
    (tree : e.val = .node "spec_entering_func_code" [fn.val,recvArg.val,Formal.argv vs,k.val]) :
    Execution.Derives cfg (.expr ready cx k out) := by
  cases Local.at_spec_entering_func_code run tree (quiet rfl) with
  | red_spec_entering_func_code _ _ target receiver actuals bd strict cont _ read selected child =>
    obtain ⟨fnEq,thisEq,argsEq,contEq⟩ := Catch.quad (unwrap r689 tree).2
    have sameFn : target = fn := Subtype.ext fnEq
    subst target
    have sameBody : bd = Binding.functionBody cmds source := h.input.body.mp read
    subst bd
    apply h.strict ok child
    change op {} _ [fn.val,actuals.val,(Binding.functionBody cmds source).val,
      receiver.val,strict.val,cont.val] = _
    rw [argsEq,thisEq,selected,Binding.strict cmds h.input.text,true_bit,contEq]
    apply node_eq r690
    simp [h.input.valid,h.input.actual.list.2,Binding.function_ok cmds h.input.text,
      h.input.receiver.clean,yes_clean,ok]

theorem Entry.run (h : Entry cfg st fn scope recvArg cmds source vs n lex fresh cx mid post ready)
    (values : args.val = Formal.argv vs) (child : Execution.Derives cfg (.expr ready cx k out)) :
    Execution.Derives cfg (.expr st caller (F.spec_entering_func_code_4 fn recvArg args k) out) := by
  refine .red_spec_entering_func_code st caller fn recvArg args (Binding.functionBody cmds source)
    F.strictness_true_0 k out (h.input.body.mpr rfl)
    (enabled.trans (Binding.strict cmds h.input.text).symm) ?_
  exact .red_spec_entering_func_code_1_strict _ _ _ _ _ _ _ _ (h.install values child)

theorem Entry.iff (h : Entry cfg st fn scope recvArg cmds source vs n lex fresh cx mid post ready)
    (values : args.val = Formal.argv vs) (ok : k.val.ok = true) :
    Execution.Derives cfg (.expr st caller (F.spec_entering_func_code_4 fn recvArg args k) out) ↔
      Execution.Derives cfg (.expr ready cx k out) := by
  refine ⟨fun d => h.force ok d ?_,fun child => h.run values child⟩
  change op {} _ [fn.val,recvArg.val,args.val,k.val] = _
  rw [values]
  exact node_eq r689 (Catch.four_ok h.input.valid h.input.receiver.clean h.input.actual.list.2 ok)

theorem Ready.enter (h : Ready st fn scope recvArg cmds source vs) (cfg : Input) :
    ∃ n lex fresh cx mid post ready,
      Entry cfg st fn scope recvArg cmds source vs n lex fresh cx mid post ready ∧
      ∀ (caller : Ctx) (args : E (.seq .t_value)) (k : Expression) (out : E .t_out),
        args.val = Formal.argv vs → k.val.ok = true →
        (Execution.Derives cfg (.expr st caller (F.spec_entering_func_code_4 fn recvArg args k) out) ↔
          Execution.Derives cfg (.expr ready cx k out)) := by
  obtain ⟨n,lex,fresh,cx,mid,post,ready,entry⟩ := h.start cfg
  exact ⟨n,lex,fresh,cx,mid,post,ready,entry,fun _ _ _ _ values ok => entry.iff values ok⟩

end JsProof.JSCert.Source.Entering

#print axioms JsProof.JSCert.Source.Entering.enabled
#print axioms JsProof.JSCert.Source.Entering.disabled
#print axioms JsProof.JSCert.Source.Entering.Entry.strict
#print axioms JsProof.JSCert.Source.Entering.Entry.force
#print axioms JsProof.JSCert.Source.Entering.Entry.run
#print axioms JsProof.JSCert.Source.Entering.Entry.iff
#print axioms JsProof.JSCert.Source.Entering.Ready.enter
