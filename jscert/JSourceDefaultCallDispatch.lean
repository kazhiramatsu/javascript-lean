import JSourceDefaultCallRun

/-!
Dispatch [[Call]] according to the object's method slot. No restriction on
the function body is required for this reduction. A preallocated method
and a bound-function method have distinct constructors.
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

def invoke (fn recv args : T) : T := .node "spec_call" [fn,recv,args]

theorem tag : F.call_default_0.val = atom "call_default" := node_eq (xs := []) r140 rfl

theorem method {kind : E .t_call} (state : StateOK st.val)
    (valid : fn.val.ok = true)
    (slotEq : slot (getObj st.val fn.val) "object_call_" = present (atom "call_default")) :
    holds (F.object_method_4 F.object_call__0 st fn (F.Some_1 kind)) ↔ kind = F.call_default_0 := by
  rw [Binding.read_method (node_eq (xs := []) r327 rfl) state valid slotEq (atom_clean _)]
  exact ⟨fun h => Subtype.ext (h.trans tag.symm),fun h => h.symm ▸ tag⟩

theorem route_default (run : Execution.Derives cfg (.expr st caller e out))
    (tree : e.val = .node "spec_call_1" [atom "call_default",fn.val,recv.val,args.val]) :
    Execution.Derives cfg (.expr st caller (F.spec_call_default_3 fn recv args) out) := by
  cases at_spec_call_1 run tree (quiet rfl) with
  | red_spec_call_1_default _ _ target receiver actuals _ child =>
    obtain ⟨_,f,t,a⟩ := Catch.quad (unwrap r544 tree).2
    have sameFn : target = fn := Subtype.ext f
    have sameThis : receiver = recv := Subtype.ext t
    have sameArgs : actuals = args := Subtype.ext a
    subst target receiver actuals
    exact child
  | red_spec_call_1_prealloc =>
    exact False.elim ((by decide : ("call_prealloc" : String) ≠ "call_default")
      (unwrap r141 (Catch.quad (unwrap r544 tree).2).1).1)
  | red_spec_call_1_after_bind_full =>
    exact False.elim ((by decide : ("call_after_bind" : String) ≠ "call_default")
      (unwrap r139 (Catch.quad (unwrap r544 tree).2).1).1)

theorem dispatch_force (state : StateOK st.val) (valid : fn.val.ok = true)
    (slotEq : slot (getObj st.val fn.val) "object_call_" = present (atom "call_default"))
    (run : Execution.Derives cfg (.expr st caller e out))
    (tree : e.val = invoke fn.val recv.val args.val) :
    Execution.Derives cfg (.expr st caller (F.spec_call_default_3 fn recv args) out) := by
  cases at_spec_call run tree (quiet rfl) with
  | red_spec_call _ _ target kind receiver actuals _ lookup child =>
    obtain ⟨f,t,a⟩ := triple (unwrap r543 tree).2
    have clean := node_inputs (show op {} _ [target.val,receiver.val,actuals.val] = _ from tree)
    have sameFn : target = fn := Subtype.ext f
    have sameThis : receiver = recv := Subtype.ext t
    have sameArgs : actuals = args := Subtype.ext a
    subst target receiver actuals
    have eq := (method state valid slotEq).mp lookup
    apply route_default child
    change op {} _ [kind.val,fn.val,recv.val,args.val] = _
    rw [eq,tag]
    exact node_eq r544 (by rw [List.all_cons, atom_clean,clean]; rfl)

theorem dispatch (state : StateOK st.val) (valid : fn.val.ok = true)
    (slotEq : slot (getObj st.val fn.val) "object_call_" = present (atom "call_default"))
    (thisOK : recv.val.ok = true) (argsOK : args.val.ok = true) :
    Execution.Derives cfg (.expr st caller (F.spec_call_3 fn recv args) out) ↔
      Execution.Derives cfg (.expr st caller (F.spec_call_default_3 fn recv args) out) := by
  constructor
  · exact fun run => dispatch_force state valid slotEq run (node_eq r543 (by simp [valid,thisOK,argsOK]))
  · exact fun child => .red_spec_call _ _ _ F.call_default_0 _ _ _
      ((method state valid slotEq).mpr rfl) (.red_spec_call_1_default _ _ _ _ _ _ child)

end JsProof.JSCert.Source.DefaultCall

#print axioms JsProof.JSCert.Source.DefaultCall.tag
#print axioms JsProof.JSCert.Source.DefaultCall.method
#print axioms JsProof.JSCert.Source.DefaultCall.route_default
#print axioms JsProof.JSCert.Source.DefaultCall.dispatch_force
#print axioms JsProof.JSCert.Source.DefaultCall.dispatch
