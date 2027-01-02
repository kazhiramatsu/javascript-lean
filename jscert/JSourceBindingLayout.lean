import JSourceArgumentsProgram
import JPreservationLocalEvalLaunch

/-!
The function branch of JsPrettyRules.v 2796–2834.  We separate the layout
of the call from the two effectful phases.  The latter are instantiated
below by the existing parameter and arguments-object derivations.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Binding
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal nil_eq six seven eight arguments spelling
  bit_out false_bit atom_clean text_clean functions_empty variables_empty)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid ready : E .t_state} {cx : E .t_execution_ctx}
  {e : Expression} {out : E .t_out} {l : T} {fn : E .t_object_loc} {code : E .t_prog}
  {args : E (.seq .t_value)} {ns : E (.seq .t_string)} {env : E .t_env_loc}
  {tail : E (.seq .t_env_loc)} {vs : List Flow.Val} {cmds : List Param.Command}
  {src : String} {ptr p : T}

def ct := atom "codetype_func"

theorem function_ct : F.codetype_func_0.val = ct := node_eq (xs := []) r144 rfl

theorem ct_ok : ct.ok = true := atom_clean _

theorem no_ok : no.ok = true := Branch.boolean_clean false

theorem present_ok {v : T} (h : v.ok = true) : (present v).ok = true := by
  rw [present,T.ok]
  exact single_ok h

theorem present_view {v w : T} (h : op {} "Some" [v] = present w) : v = w :=
  (List.cons.inj (unwrap r70 h).2).1

def names := ls [GuardInput.key]

theorem names_ok : names.ok = true := by
  unfold names ls
  rw [T.ok]
  exact single_ok GuardInput.name.clean

theorem slot_label : F.object_formal_parameters__0.val = atom "object_formal_parameters_" :=
  node_eq (xs := []) r341 rfl

theorem read_formals (state : StateOK st.val) (valid : fn.val.ok = true)
    (lookup : slot (getObj st.val fn.val) "object_formal_parameters_" = present names) :
    holds (F.object_method_4 F.object_formal_parameters__0 st fn (F.Some_1 ns)) ↔
      ns.val = names := by
  change op {} "object_method" [F.object_formal_parameters__0.val,st.val,fn.val,
    op {} "Some" [ns.val]] = yes ↔ _
  rw [slot_label, Script.Global.method]
  change _ ∧ _ = slot (getObj st.val fn.val) "object_formal_parameters_" ↔ _
  rw [lookup]
  refine ⟨fun h => present_view h.2,fun eq => ?_⟩
  rw [eq,show op {} "Some" [names] = present names from node_eq r70 (single_ok names_ok)]
  exact ⟨Catch.four_ok (atom_clean _) state.clean valid (present_ok names_ok),rfl⟩

structure Phases (cfg : Input) (st : St) (cx : Ctx) (ptr p l : T) (vs : List Flow.Val)
    (mid ready : St) : Prop where
  initial : StateOK st.val
  valid : ptr.ok = true
  lookup : slot (getObj st.val ptr) "object_formal_parameters_" = present names
  declarations : EvalDeclarations p [] true
  live : l.ok = true
  head : ∃ env tail, F.execution_ctx_variable_env_1 cx = F.sym47 env tail ∧
    env.val = l ∧ tail.val.ok = true
  actual : Formal.Values st.val vs
  assigned : Formal.Binds cfg st cx vs l GuardInput.key true mid
  second : StateOK mid.val
  probe : Asked cfg mid cx l (units arguments) false
  installed : Response cfg mid cx (.node "spec_binding_inst_arg_obj"
    [ptr,names,Formal.argv vs,l,yes]) (normalOut ready.val emptyRV)
  final : StateOK ready.val

theorem Phases.selected (a : Phases cfg st cx ptr p l vs mid ready)
    (split : F.execution_ctx_variable_env_1 cx = F.sym47 env tail) : env.val = l := by
  obtain ⟨x,rest,pick,envEq,clean⟩ := a.head
  have eq : (F.execution_ctx_variable_env_1 cx).val = ls (l :: rest.val.args) := by
    rw [pick]
    change op {} _ [x.val,rest.val] = _
    rw [envEq]
    exact compute_eq r47 (both_ok a.live clean) rfl
  exact (cons_view (a := env.val) (tail := tail.val)
    ((congrArg Subtype.val split.symm).trans eq) rfl).1

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.function_ct
#print axioms JsProof.JSCert.Source.Binding.ct_ok
#print axioms JsProof.JSCert.Source.Binding.no_ok
#print axioms JsProof.JSCert.Source.Binding.present_ok
#print axioms JsProof.JSCert.Source.Binding.present_view
#print axioms JsProof.JSCert.Source.Binding.names_ok
#print axioms JsProof.JSCert.Source.Binding.slot_label
#print axioms JsProof.JSCert.Source.Binding.read_formals
#print axioms JsProof.JSCert.Source.Binding.Phases.selected
