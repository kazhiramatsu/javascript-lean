import JSourceDefaultCallBody

/-! Read [[Code]] in the state reached after binding instantiation.
The same lookup handles both empty and populated slots. -/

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

variable {choice : E (.opt .t_funcbody)} {capture : T}

theorem lookup (state : StateOK ready.val) (valid : fn.val.ok = true)
    (ok : choice.val.ok = true) (read : slot (getObj ready.val fn.val) "object_code_" = choice.val) :
    holds (F.object_method_4 F.object_code__0 ready fn choice) := by
  change op {} "object_method" [F.object_code__0.val,ready.val,fn.val,choice.val] = yes
  rw [show F.object_code__0.val = atom "object_code_" from node_eq (xs := []) r332 rfl,Script.Global.method]
  exact ⟨Catch.four_ok (atom_clean _) state.clean valid ok,read.symm⟩

theorem fetch (read : slot (getObj ready.val fn.val) "object_code_" = choice.val)
    (run : Execution.Derives cfg (.expr ready cx e out))
    (tree : e.val = .node "spec_call_default_1" [fn.val]) :
    Execution.Derives cfg (.expr ready cx (F.spec_call_default_2_1 choice) out) := by
  cases at_spec_call_default_1 run tree (quiet rfl) with
  | red_spec_call_default_1 _ _ target actual _ selected child =>
    have eq : target = fn := Subtype.ext (singleton (unwrap r589 tree).2)
    subst target
    change op {} "object_method" [F.object_code__0.val,ready.val,fn.val,actual.val] = yes at selected
    rw [show F.object_code__0.val = atom "object_code_" from node_eq (xs := []) r332 rfl,
      Script.Global.method] at selected
    have same : actual = choice := Subtype.ext (selected.2.trans read)
    exact same ▸ child

theorem code (state : StateOK ready.val) (valid : fn.val.ok = true)
    (ok : choice.val.ok = true) (read : slot (getObj ready.val fn.val) "object_code_" = choice.val) :
    Execution.Derives cfg (.expr ready cx (F.spec_call_default_1_1 fn) out) ↔
      Execution.Derives cfg (.expr ready cx (F.spec_call_default_2_1 choice) out) :=
  ⟨fun run => fetch read run (node_eq r589 (single_ok valid)),
   fun child => .red_spec_call_default_1 _ _ _ _ _ (lookup state valid ok read) child⟩

theorem execute (state : StateOK ready.val) (valid : fn.val.ok = true)
    (ok : source.val.ok = true)
    (slots : Binding.Slots (getObj ready.val fn.val) capture (Binding.functionBody cmds source).val)
    (h : Binding.Complete cfg ready cx cmds vs after) :
    Execution.Derives cfg (.expr ready cx (F.spec_call_default_1_1 fn) out) ↔
      out.val = normalOut after.val (.val (Param.result cmds vs)) := by
  have read : slot (getObj ready.val fn.val) "object_code_" =
      (F.Some_1 (Binding.functionBody cmds source)).val :=
    slots.body.trans (node_eq r70 (single_ok (Binding.function_ok cmds ok))).symm
  have clean : (F.Some_1 (Binding.functionBody cmds source)).val.ok = true := by
    rw [← read,slots.body]
    exact Binding.present_ok (Binding.function_ok cmds ok)
  exact (code state valid clean read).trans (program h ok)

end JsProof.JSCert.Source.DefaultCall

#print axioms JsProof.JSCert.Source.DefaultCall.lookup
#print axioms JsProof.JSCert.Source.DefaultCall.fetch
#print axioms JsProof.JSCert.Source.DefaultCall.code
#print axioms JsProof.JSCert.Source.DefaultCall.execute
