import JPreservationAtoms
import JPreservationGet

/-!
Return, throw and expression statements consume the reply of the
corresponding GetValue request. The continuations are handled uniformly
even when a reply has a noncanonical raw Number representation.
-/
namespace JsProof.JSCert.Typed.Invariant.Window
open Concrete Total
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {s t c e v x work o : T}

theorem Atom.read (a : Atom c e v) (hs : StateOK s) (hc : Context s c)
    (first : Agrees s c (op {} "spec_expr_get_value" [e]) work) :
    ∃ x, work = answer s x ∧ asVal x = v ∧ Value s (asVal x) ∧ (answer s x).ok = true := by
  obtain ⟨x,h,eq⟩ := first hs hc (.read a) (node_eq r724 (single_ok a.source.clean))
  have raw : Value s (asVal x) := eq.symm ▸ a.value hc
  exact ⟨x,h,eq,raw,answer_ok hs raw⟩

theorem return_expr_action (first : Agrees s c (op {} "spec_expr_get_value" [e]) work)
    (next : Agrees s c (op {} "stat_return_1" [work]) o) :
    Agrees s c (op {} "stat_return" [op {} "Some" [e]]) o := by
  refine onNode .returned [op {} "Some" [e]] r936 ?_
  intro ys post hs hc pred args
  cases pred with
  | returned =>
    have bad := (unwrap r70 (singleton args)).1
    exact False.elim ((by decide : ("Some" : String) ≠ "None") bad)
  | @returnExpr expr v a =>
    have same := singleton (unwrap r70 (singleton args)).2
    subst expr
    obtain ⟨x,run,val,raw,ok⟩ := a.read hs hc first
    rw [run] at next
    have res := next hs hc (.returnValue raw) (node_eq r937 (single_ok ok))
    rwa [val] at res

theorem throw_expr_action (first : Agrees s c (op {} "spec_expr_get_value" [e]) work)
    (next : Agrees s c (op {} "stat_throw_1" [work]) o) :
    Agrees s c (op {} "stat_throw" [e]) o := by
  refine onNode .raised [e] r960 ?_
  intro ys post hs hc pred args
  cases pred with
  | @throwExpr expr v a =>
    have same := singleton args
    subst expr
    obtain ⟨x,run,val,raw,ok⟩ := a.read hs hc first
    rw [run] at next
    have res := next hs hc (.throwValue raw) (node_eq r961 (single_ok ok))
    rwa [val] at res

theorem eval_action (first : Agrees s c (op {} "spec_expr_get_value" [e]) work)
    (next : Agrees s c (op {} "stat_expr_1" [work]) o) :
    Agrees s c (op {} "stat_expr" [e]) o := by
  refine onNode .eval [e] r918 ?_
  intro ys post hs hc pred args
  cases pred with
  | @eval expr v a =>
    have same := singleton args
    subst expr
    obtain ⟨x,run,val,raw,ok⟩ := a.read hs hc first
    rw [run] at next
    have res := next hs hc (.evaluated raw) (node_eq r919 (single_ok ok))
    rwa [val] at res

theorem return_value_action :
    Agrees s c (op {} "stat_return_1" [op {} "ret" [t,v]])
      (op {} "out_ter" [t,op {} "res_return" [op {} "resvalue_value" [v]]]) := by
  refine onNode .returnedValue [op {} "ret" [t,v]] r937 ?_
  intro ys post hs _ pred args
  cases pred with
  | returnValue h =>
    obtain ⟨rfl,rfl⟩ := read_answer (singleton args)
    exact emit_return hs h

theorem throw_value_action :
    Agrees s c (op {} "stat_throw_1" [op {} "ret" [t,v]])
      (op {} "out_ter" [t,op {} "res_throw" [op {} "resvalue_value" [v]]]) := by
  refine onNode .raisedValue [op {} "ret" [t,v]] r961 ?_
  intro ys post hs _ pred args
  cases pred with
  | throwValue h =>
    obtain ⟨rfl,rfl⟩ := read_answer (singleton args)
    exact emit_throw hs h

theorem evaluated_action :
    Agrees s c (op {} "stat_expr_1" [op {} "ret" [t,v]])
      (op {} "out_ter" [t,op {} "res_normal" [op {} "resvalue_value" [v]]]) := by
  refine onNode .evalValue [op {} "ret" [t,v]] r919 ?_
  intro ys post hs _ pred args
  cases pred with
  | evaluated h =>
    obtain ⟨rfl,rfl⟩ := read_answer (singleton args)
    exact emit_value hs h


end JsProof.JSCert.Typed.Invariant.Window
