import JSourceDefaultCallObserve

/-!
Extend Param.compare to full function calls. Equal forms agree on every
admissible call sequence. A reported witness needs one actual call of
each function, using an initially live argument list.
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
  {u t d l : T} {xs : List T}
  {ws : List Flow.Val} {recv' : E .t_value} {next : St} {u' : Flow.Val}
  {inputs : List (List Flow.Val)} {answers : List Flow.Val} {subject : Flow.Val}
  {left right : String} {p q : List Param.Command}

theorem same_flow (cfg : Input) (a : Param.accept left = some p) (b : Param.accept right = some q) :
    Same cfg left right ↔ Param.SameCall (Param.program p) (Param.program q) :=
  (same_iff cfg a b).trans (Param.flow_iff p q).symm

theorem equivalent_iff (cfg : Input)
    (a : Flow.parse left = .ok (Param.program p)) (b : Flow.parse right = .ok (Param.program q)) :
    Param.compare left right = some .equivalent ↔ Same cfg left right :=
  (Param.equivalent_iff a b).trans
    (same_flow cfg ((Param.accept_iff _ _).mpr a) ((Param.accept_iff _ _).mpr b)).symm

def Different (cfg : Input) (left right : String) (vs : List Flow.Val) : Prop :=
  Inputs [vs] ∧ ∃ a b : Flow.Val, a ≠ b ∧
    Observed cfg left Binding.caller plain [vs] [a] ∧ Observed cfg right Binding.caller plain [vs] [b] ∧
    ¬ Observed cfg left Binding.caller plain [vs] [b] ∧ ¬ Observed cfg right Binding.caller plain [vs] [a]

theorem Different.refutes (h : Different cfg left right vs) : ¬Same cfg left right := by
  rintro agree
  obtain ⟨live,a,_,_,yes,_,_,no⟩ := h
  exact no ((agree Binding.caller plain plain_ok [vs] live [a]).mp yes)

theorem separate (cfg : Input) (a : Param.accept left = some p) (b : Param.accept right = some q)
    (diff : Param.form p ≠ Param.form q) :
    Different cfg left right (Param.probe (Param.form p) (Param.form q)) := by
  let vs := Param.probe (Param.form p) (Param.form q)
  have ne : Param.result p vs ≠ Param.result q vs := Param.distinguish _ _ diff
  have live : Inputs [vs] := probe _ _
  refine ⟨live,Param.result p vs,Param.result q vs,ne,?_,?_,?_,?_⟩
  · exact (observed_iff cfg a plain_ok live _ _).mpr rfl
  · exact (observed_iff cfg b plain_ok live _ _).mpr rfl
  · intro run
    exact ne (List.cons.inj ((observed_iff cfg a plain_ok live _ _).mp run)).1.symm
  · intro run
    exact ne (List.cons.inj ((observed_iff cfg b plain_ok live _ _).mp run)).1

def Decision (cfg : Input) (left right : String) : Param.Verdict → Prop
  | .equivalent => Same cfg left right
  | .different args => Different cfg left right args ∧ ¬Same cfg left right

theorem correct (cfg : Input) {verdict : Param.Verdict}
    (checked : Param.compare left right = some verdict) :
    Param.Correct cfg left right verdict ∧ Decision cfg left right verdict := by
  have previous := Param.correct cfg checked
  refine ⟨previous,?_⟩
  obtain ⟨p,q,l,r,_⟩ := previous
  have hp := (Param.accept_iff _ _).mpr l
  have hq := (Param.accept_iff _ _).mpr r
  rw [Param.complete l r] at checked
  obtain rfl := Option.some.inj checked
  rw [Param.decide]
  split
  · next eq => exact (same_iff cfg hp hq).mpr eq
  · next ne =>
      have miss := separate cfg hp hq ne
      exact ⟨miss,miss.refutes⟩

end JsProof.JSCert.Source.DefaultCall

#print axioms JsProof.JSCert.Source.DefaultCall.same_flow
#print axioms JsProof.JSCert.Source.DefaultCall.equivalent_iff
#print axioms JsProof.JSCert.Source.DefaultCall.Different.refutes
#print axioms JsProof.JSCert.Source.DefaultCall.separate
#print axioms JsProof.JSCert.Source.DefaultCall.correct
