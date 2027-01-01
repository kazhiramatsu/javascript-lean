import JPreservationGlobalInitial
import JPreservationBindCreate

/-!
The scope of the binding proof is global code whose function and variable
declaration lists are empty. The execution context must expose the global
environment as its variable environment. An arbitrary heap from a caller
is allowed when it still satisfies the required lookup conditions.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Global
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {l : Ptr} {key : Key}
  {s a b c p q t : T} {u : KeyText} {x : GetRequest} {r : Getter}
  {e : Expression} {o : Out}


structure Plain (p : T) : Prop where
  clean : p.ok = true
  strict : (op {} "prog_intro_strictness" [p]).ok = true
  functions : op {} "prog_funcdecl" [p] = nilV
  variables : op {} "prog_vardecl" [p] = nilV

structure Scope (s : T) : Prop where
  state : StateOK s
  chain : ChainMiss s arguments (loc 21)
  dispatch : OrdinaryHas s (loc 21)

def Root (cx : Ctx) := (F.execution_ctx_variable_env_1 cx).val = rootLex
def globalCode := atom "codetype_global"
def invoke (program : Prog) :=
  F.spec_binding_inst_4 F.codetype_global_0 F.None_0 program F.nil_0

theorem initial_scope : Scope F.state_initial_0.val :=
  ⟨initial_typed_state,initial_miss.1,initial_miss.2⟩

theorem global_clean : globalCode.ok = true := atom_clean _
theorem global_ct : F.codetype_global_0.val = globalCode := node_eq (xs := []) r145 rfl
theorem nil_eq {α : Ty} : (@F.nil_0 α).val = nilV := compute_eq (xs := []) r321 rfl rfl
theorem not_function (h : F.codetype_func_0.val = globalCode) : False :=
  (by decide : ("codetype_func" : String) ≠ "codetype_global") (unwrap r144 h).1

theorem differ : F.codetype_global_0 ≠ F.codetype_func_0 := by
  intro h
  exact not_function ((congrArg Subtype.val h.symm).trans global_ct)

theorem not_eval : F.codetype_global_0 ≠ F.codetype_eval_0 := by
  intro h
  have eq := (congrArg Subtype.val h.symm).trans global_ct
  exact (by decide : ("codetype_eval" : String) ≠ "codetype_global") (unwrap r143 eq).1

theorem cons_nonempty (h : op {} "::" [a,b] = nilV) : False := by
  rw [compute_eq (v := ls (a :: b.args)) r47 (node_inputs h) rfl] at h
  cases h

theorem cons_root (h : op {} "::" [a,b] = rootLex) : a = globalEnv := by
  rw [compute_eq (v := ls (a :: b.args)) r47 (node_inputs h) rfl] at h
  exact (List.cons.inj (T.node.inj h).2).1

theorem initial_root {b : Bit} {v : Bool} (h : b.val = flag v) :
    Root (F.execution_ctx_initial_1 b) := by
  have good := (initial_typed_context h).clean initial_typed_state
  unfold Root
  change op {} "execution_ctx_variable_env" [(F.execution_ctx_initial_1 b).val] = _
  rw [compute_eq (v := (F.execution_ctx_initial_1 b).val.atN 1) r191 (single_ok good) rfl,projection h]
  rfl

theorem variable_head (root : Root cx) :
    F.execution_ctx_variable_env_1 cx = F.sym47 globalLoc F.nil_0 := by
  apply Subtype.ext
  rw [show (F.execution_ctx_variable_env_1 cx).val = rootLex from root]
  change rootLex = op {} "::" [globalLoc.val,(@F.nil_0 .t_env_loc).val]
  rw [location,nil_eq]
  exact (compute_eq (v := rootLex) r47 (both_ok globalEnv_clean Catch.nil_ok) rfl).symm

theorem void_result (state : StateOK st.val) :
    (F.out_void_1 st).val = normalOut st.val emptyRV := Catch.void_eq state

theorem six {a b c d e f a' b' c' d' e' f' : T}
    (h : [a,b,c,d,e,f] = [a',b',c',d',e',f']) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' :=
  ⟨(List.cons.inj h).1,Catch.quint (List.cons.inj h).2⟩

theorem seven {a b c d e f g a' b' c' d' e' f' g' : T}
    (h : [a,b,c,d,e,f,g] = [a',b',c',d',e',f',g']) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' ∧ g = g' :=
  ⟨(List.cons.inj h).1,six (List.cons.inj h).2⟩

theorem eight {a b c d e f g h a' b' c' d' e' f' g' h' : T}
    (eq : [a,b,c,d,e,f,g,h] = [a',b',c',d',e',f',g',h']) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' ∧ g = g' ∧ h = h' :=
  ⟨(List.cons.inj eq).1,seven (List.cons.inj eq).2⟩

end JsProof.JSCert.Typed.Invariant.Script.Global
