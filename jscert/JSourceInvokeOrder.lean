import JSourceCreationInitial

/-! Normal evaluation of actual arguments in source order.
Each operand has a full Expression/GetValue evaluation in the state
returned by its predecessor. The initial and final stores may differ. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Invoke

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal six false_bit bit_out atom_clean text_clean arguments spelling)
open WithStmt (pointer pointer_clean)
open WithStmt (boxed boxed_value)
open Script.Global (nil_eq)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post after : St} {cx : Ctx} {scope : Local.Path}
  {source : E .t_string} {vs more prior : List Flow.Val} {cmds : List Param.Command}
  {n i : Nat} {e : Expression} {out : Out} {v : Flow.Val} {p : E .t_expr}
  {es rest : List (E .t_expr)} {xs : E (.seq .t_expr)} {args : E (.seq .t_value)}
  {s t x y : T}

inductive Ordered (cfg : Input) (cx : Ctx) :
    St → List (E .t_expr) → St → List Flow.Val → Prop where
  | nil {st : St} : StateOK st.val → Ordered cfg cx st [] st []
  | cons {st mid post : St} {p : E .t_expr} {v : Flow.Val}
      {es : List (E .t_expr)} {vs : List Flow.Val} :
      Evaluation cfg st cx p.val mid (.val v) → Ordered cfg cx mid es post vs →
      Ordered cfg cx st (p :: es) post (v :: vs)

theorem Ordered.length (h : Ordered cfg cx st es post vs) : es.length = vs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Ordered.initial (h : Ordered cfg cx st es post vs) : StateOK st.val := by
  cases h with
  | nil ok => exact ok
  | cons step _ => exact step.state

theorem Ordered.final (h : Ordered cfg cx st es post vs) : StateOK post.val := by
  induction h with
  | nil ok => exact ok
  | cons _ _ ih => exact ih

theorem Ordered.frame (h : Ordered cfg cx st es post vs) : Later st.val post.val := by
  induction h with
  | nil => exact .refl _
  | cons step _ ih => exact step.frame.trans ih

theorem Ordered.values (h : Ordered cfg cx st es post vs) : Formal.Values post.val vs := by
  induction h with
  | nil => intro _ mem; cases mem
  | cons step tail ih =>
    intro y mem
    rcases List.mem_cons.mp mem with same | rest
    · subst y
      exact step.result.later tail.frame
    · exact ih _ rest

theorem Ordered.append (h : Ordered cfg cx st es post vs) (tail : Ordered cfg cx post rest after more) :
    Ordered cfg cx st (es ++ rest) after (vs ++ more) := by
  induction h with
  | nil => exact tail
  | cons step _ ih => exact .cons step (ih tail)

theorem Ordered.split (h : Ordered cfg cx st (es ++ rest) post vs) :
    ∃ mid left right, vs = left ++ right ∧ Ordered cfg cx st es mid left ∧
      Ordered cfg cx mid rest post right := by
  induction es generalizing st vs with
  | nil => exact ⟨st,[],vs,rfl,.nil h.initial,h⟩
  | cons p es ih =>
    rw [List.cons_append] at h
    cases h with
    | cons step tail =>
      obtain ⟨mid,left,right,rfl,first,last⟩ := ih tail
      exact ⟨mid,_ :: left,right,rfl,.cons step first,last⟩

theorem Ordered.unique (h : Ordered cfg cx st es post vs) (other : Ordered cfg cx st es after more) :
    after = post ∧ more = vs := by
  induction h generalizing after more with
  | nil => cases other; exact ⟨rfl,rfl⟩
  | cons step _ ih =>
    cases other with
    | cons first tail =>
      have same := step.force first.run rfl
      obtain ⟨state,value⟩ := read_answer same
      cases Subtype.ext state
      cases T.val.inj value
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.Ordered.length
#print axioms JsProof.JSCert.Source.Invoke.Ordered.initial
#print axioms JsProof.JSCert.Source.Invoke.Ordered.final
#print axioms JsProof.JSCert.Source.Invoke.Ordered.frame
#print axioms JsProof.JSCert.Source.Invoke.Ordered.values
#print axioms JsProof.JSCert.Source.Invoke.Ordered.append
#print axioms JsProof.JSCert.Source.Invoke.Ordered.split
#print axioms JsProof.JSCert.Source.Invoke.Ordered.unique
