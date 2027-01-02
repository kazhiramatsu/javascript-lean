import JSourceReceiverDeref

/-! Resolve an expression target in its entry state. Continue the
    read in the state produced by the target and keep the caller's
    context for the rest of the expression. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}


variable {raised : E .t_out} {req : E (.request .t_value)}
  {ans : E (.reply .t_value)} {ref : E .t_ref} {entry : E .t_state}

theorem Receiver.fetch
    (target : Local.Target cfg entry cx e.val st (PropertyRef.raw i word strict))
    (state : StateOK st.val) (addr : l.val = loc i) (name : key.val = units word) :
    Execution.Derives cfg (.spec entry cx (F.spec_expr_get_value_1 e) ans) ↔
      Receiver.Deref cfg st cx l key ans := by
  constructor
  · intro run
    have code : (F.spec_expr_get_value_1 e).val = .node "spec_expr_get_value" [e.val] :=
      node_eq r724 (single_ok target.source.clean)
    generalize F.spec_expr_get_value_1 e = request at run code
    cases PropertyRef.Steps.at_spec_expr_get_value run code (Script.Global.quiet rfl) with
    | red_spec_expr_get_value _ _ a result _ eval tail =>
      have same : a = e := Subtype.ext (singleton (unwrap r724 code).2)
      subst a
      have image := target.response.force eval rfl
      apply Receiver.forward (strict := strict) addr name _ tail
      change op {} "spec_expr_get_value_1" [result.val] = _
      rw [image]
      exact node_eq r725 (single_ok (by
        simp [normalOut,done,Concrete.result,atom,emptyLab,T.ok,Concrete.asVal,state.clean,
          PropertyRef.raw,loc,units,flag]))
  · intro both
    let r : E .t_ref := ⟨_,target.reference.typed state⟩
    have entered : Execution.Derives cfg (.expr entry cx e (F.out_ter_2 st r)) :=
      (target.response.iff rfl).mpr (PropertyRef.emit_ref (r := r) state.clean rfl)
    have read := (Receiver.deref (ref := r) (strict := strict) rfl addr name).mpr both
    exact .red_spec_expr_get_value entry cx e _ _ entered
      (.red_spec_expr_get_value_1 entry st cx r _ read)

theorem Receiver.statement (clean : e.val.ok = true) :
    Execution.Derives cfg (.stat entry cx (F.stat_expr_1 e) out) ↔
      ∃ result, Execution.Derives cfg (.spec entry cx (F.spec_expr_get_value_1 e) result) ∧
        Execution.Derives cfg (.stat entry cx (F.stat_expr_1_1 result) out) := by
  refine ⟨?_,fun ⟨_,read,tail⟩ => .red_stat_expr _ _ _ _ _ read tail⟩
  intro run
  let ext : E .t_ext_stat := F.stat_expr_1 e
  have shape : ext.val = .node "stat_expr" [e.val] := node_eq r918 (single_ok clean)
  change Execution.Derives cfg (.stat entry cx ext out) at run
  generalize ext = code at run shape
  rcases Control.reveal run shape (by decide) with bad | direct
  · exact False.elim (bad.invalid (by rw [shape]; rfl))
  cases direct with
  | red_stat_expr _ _ val _ a eval cont =>
    have same : val = e := Subtype.ext (singleton (unwrap r918 shape).2)
    subst val
    exact ⟨a,eval,cont⟩

theorem Receiver.with_tail
    (target : Local.Target cfg entry cx e.val st (PropertyRef.raw i word strict))
    (state : StateOK st.val) (addr : l.val = loc i) (name : key.val = units word) :
    Execution.Derives cfg (.stat entry cx (F.stat_expr_1 e) out) ↔
      ∃ result, Receiver.Deref cfg st cx l key result ∧
        Execution.Derives cfg (.stat entry cx (F.stat_expr_1_1 result) out) := by
  rw [Receiver.statement target.source.clean]
  exact exists_congr (fun _ => and_congr (Receiver.fetch target state addr name) Iff.rfl)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Receiver.fetch
#print axioms JsProof.JSCert.Source.Receiver.statement
#print axioms JsProof.JSCert.Source.Receiver.with_tail
