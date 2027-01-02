import JSourceDefaultCallCode
import JSourceEntering

/-!
Compose strict function entry, the second [[Code]] lookup, the actual
program, and the return handler. The caller context is arbitrary.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.DefaultCall
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal atom_clean)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st ready after : E .t_state} {cx : E .t_execution_ctx}
  {e : Expression} {out : E .t_out} {seen : E .t_out} {fn : E .t_object_loc} {scope : E (.seq .t_env_loc)}
  {args : E (.seq .t_value)} {recv : E .t_value} {vs : List Flow.Val}
  {cmds : List Param.Command} {source : E .t_string} {src : String} {v : Flow.Val}
  {x r w s : T}
  {caller : Ctx} {n : Nat} {lex : Local.Path} {fresh mid post : St}

def call (fn recv : T) (vs : List Flow.Val) : T :=
  .node "spec_call_default" [fn,recv,Formal.argv vs]

def answer (after : St) (v : Flow.Val) : T := normalOut after.val (.val v)

theorem terms (h : Entering.Ready st fn scope recv cmds source vs)
    (values : args.val = Formal.argv vs) :
    (F.spec_call_default_3 fn recv args).val = call fn.val recv.val vs := by
  change op {} _ [fn.val,recv.val,args.val] = _
  rw [values]
  apply node_eq r588
  simp [h.valid,h.receiver.clean,h.actual.list.2]

theorem continuation (valid : fn.val.ok = true) :
    (F.spec_call_default_1_1 fn).val.ok = true := by
  change (op {} _ [fn.val]).ok = true
  rw [node_eq r589 (single_ok valid),T.ok]
  exact single_ok valid

theorem unwrap_call (run : Execution.Derives cfg (.expr st caller e out))
    (values : args.val = Formal.argv vs)
    (tree : e.val = call fn.val recv.val vs) :
    Execution.Derives cfg (.expr st caller
      (F.spec_entering_func_code_4 fn recv args (F.spec_call_default_1_1 fn)) out) := by
  cases at_spec_call_default run tree (quiet rfl) with
  | red_spec_call_default _ _ target receiver actuals _ child =>
    obtain ⟨f,t,a⟩ := triple (unwrap r588 tree).2
    have sameFn : target = fn := Subtype.ext f
    have sameThis : receiver = recv := Subtype.ext t
    have sameArgs : actuals = args := Subtype.ext (a.trans values.symm)
    subst target receiver actuals
    exact child

theorem enter (entry : Entering.Entry cfg st fn scope recv cmds source vs n lex fresh cx mid post ready)
    (values : args.val = Formal.argv vs) :
    Execution.Derives cfg (.expr st caller (F.spec_call_default_3 fn recv args) out) ↔
      Execution.Derives cfg (.expr ready cx (F.spec_call_default_1_1 fn) out) := by
  refine Iff.trans ?_ (entry.iff (caller := caller) values (continuation entry.input.valid))
  exact ⟨fun run => unwrap_call run values (terms entry.input values),
    fun child => .red_spec_call_default _ _ _ _ _ _ child⟩

theorem run_iff (entry : Entering.Entry cfg st fn scope recv cmds source vs n lex fresh cx mid post ready)
    (complete : Binding.Complete cfg ready cx cmds vs after) (values : args.val = Formal.argv vs) :
    Execution.Derives cfg (.expr st caller (F.spec_call_default_3 fn recv args) out) ↔
      out.val = answer after (Param.result cmds vs) :=
  (enter entry values).trans (execute entry.binding.phases.final entry.input.valid
    entry.input.text entry.slots complete)

theorem result (complete : Binding.Complete cfg ready cx cmds vs after) :
    ∃ out : E .t_out, out.val = answer after (Param.result cmds vs) := by
  have valid : Invariant.Value after.val (.val (Param.result cmds vs)) := (complete.stored.read cfg).result
  let slot : E .t_resvalue := ⟨_,(Normal.value valid).typed complete.sequence.effect.final⟩
  exact ⟨F.out_ter_2 after slot,emit_normal complete.sequence.effect.final (.value valid)⟩

theorem response (entry : Entering.Entry cfg st fn scope recv cmds source vs n lex fresh cx mid post ready)
    (complete : Binding.Complete cfg ready cx cmds vs after) (caller : Ctx) :
    Local.Response cfg st caller (call fn.val recv.val vs) (answer after (Param.result cmds vs)) := by
  let args := entry.input.actual.terms
  have values : args.val = Formal.argv vs := rfl
  constructor
  · obtain ⟨out,eq⟩ := result complete
    exact ⟨_,out,terms entry.input values,eq,(run_iff entry complete values).mpr eq⟩
  · intro e out run shape
    exact (run_iff (caller := caller) entry complete values).mp
      (.red_spec_call_default _ _ _ _ _ _ (unwrap_call run values shape))

end JsProof.JSCert.Source.DefaultCall

#print axioms JsProof.JSCert.Source.DefaultCall.terms
#print axioms JsProof.JSCert.Source.DefaultCall.continuation
#print axioms JsProof.JSCert.Source.DefaultCall.unwrap_call
#print axioms JsProof.JSCert.Source.DefaultCall.enter
#print axioms JsProof.JSCert.Source.DefaultCall.run_iff
#print axioms JsProof.JSCert.Source.DefaultCall.result
#print axioms JsProof.JSCert.Source.DefaultCall.response
