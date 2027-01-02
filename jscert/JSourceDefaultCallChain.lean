import JSourceDefaultCallReceiver

/-! A list of full [[Call]] judgments linked by their observed output
states. The relation is defined without an evaluator or a syntactic
summary. Results follow from the individual call judgments.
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

inductive Calls (cfg : Input) (caller : Ctx) (fn : E .t_object_loc) (recv : E .t_value) :
    St → List (List Flow.Val) → List Flow.Val → St → Prop where
  | nil (st : St) : Calls cfg caller fn recv st [] [] st
  | cons {st mid after : St} {vs : List Flow.Val} {v : Flow.Val}
      {inputs : List (List Flow.Val)} {answers : List Flow.Val} {args : E (.seq .t_value)} {out : E .t_out}
      (values : args.val = Formal.argv vs)
      (run : Execution.Derives cfg (.expr st caller (F.spec_call_3 fn recv args) out))
      (receipt : out.val = answer mid v)
      (tail : Calls cfg caller fn recv mid inputs answers after) :
      Calls cfg caller fn recv st (vs :: inputs) (v :: answers) after

theorem Calls.cons_iff (h : Called cfg st fn scope recv cmds source vs mid) :
    Calls cfg caller fn recv st (vs :: inputs) answers after ↔
      ∃ rest, answers = Param.result cmds vs :: rest ∧ Calls cfg caller fn recv mid inputs rest after := by
  constructor
  · intro chain
    cases chain with
    | cons values run receipt tail =>
      obtain ⟨rfl,rfl⟩ := answer_inj.mp (receipt.symm.trans ((h.iff values).mp run))
      exact ⟨_,rfl,tail⟩
  · rintro ⟨rest,rfl,tail⟩
    have values : h.input.actual.terms.val = Formal.argv vs := rfl
    obtain ⟨out,run⟩ := h.exists_run caller values
    exact .cons values run ((h.iff values).mp run) tail

theorem Calls.append {more : List (List Flow.Val)} {results : List Flow.Val}
    (a : Calls cfg caller fn recv st inputs answers mid)
    (b : Calls cfg caller fn recv mid more results after) :
    Calls cfg caller fn recv st (inputs ++ more) (answers ++ results) after := by
  induction a with
  | nil => exact b
  | cons values run receipt _ ih => exact .cons values run receipt (ih b)

def Supported (s : T) (inputs : List (List Flow.Val)) :=
  ∀ vs ∈ inputs, Formal.Values s vs ∧ ArgObject.Formats vs.length

theorem Supported.tail (h : Supported s (vs :: inputs)) (growth : Later s t) :
    Supported t inputs := by
  intro ws member
  obtain ⟨valid,size⟩ := h ws (.tail _ member)
  exact ⟨valid.later growth,size⟩

theorem chain (cfg : Input) (h : Entering.Ready st fn scope recv cmds source [])
    (counter : Allocation st.val n) (usable : Supported st.val inputs) :
    ∃ after : St, Allocation after.val (n + 3 * inputs.length) ∧ Later st.val after.val ∧
      Entering.Ready after fn scope recv cmds source [] ∧
      ∀ caller answers next, Calls cfg caller fn recv st inputs answers next ↔
        answers = inputs.map (Param.result cmds) ∧ next = after := by
  induction inputs generalizing st n with
  | nil =>
    refine ⟨st,counter,.refl _,h,fun caller answers next => ?_⟩
    constructor
    · intro events
      cases events
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact .nil _
  | cons vs inputs ih =>
    obtain ⟨actual,size⟩ := usable vs (.head _)
    have first : Entering.Ready st fn scope recv cmds source vs :=
      ⟨h.state,h.slots,h.text,h.receiver,h.thrower,actual,size⟩
    obtain ⟨mid,called⟩ := start first cfg
    have frame := called.footprint counter
    have again := called.resume (h.receiver.later frame.later) (h.actual.later frame.later) h.formatted
    obtain ⟨after,clock,growth,ready,relation⟩ := ih again frame.final (usable.tail frame.later)
    refine ⟨after,?_,frame.later.trans growth,ready,fun caller answers next => ?_⟩
    · rw [List.length_cons,show n + 3 * (inputs.length + 1) = n + 3 + 3 * inputs.length by omega]
      exact clock
    · rw [Calls.cons_iff called,List.map_cons]
      constructor
      · rintro ⟨rest,rfl,tail⟩
        obtain ⟨rfl,rfl⟩ := (relation _ _ _).mp tail
        exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨_,rfl,(relation _ _ _).mpr ⟨rfl,rfl⟩⟩

end JsProof.JSCert.Source.DefaultCall

#print axioms JsProof.JSCert.Source.DefaultCall.Calls.cons_iff
#print axioms JsProof.JSCert.Source.DefaultCall.Calls.append
#print axioms JsProof.JSCert.Source.DefaultCall.Supported.tail
#print axioms JsProof.JSCert.Source.DefaultCall.chain
