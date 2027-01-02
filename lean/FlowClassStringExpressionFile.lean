import FlowClassStringExpressionStatement

/-! A single final environment works for every initial heap and every
    implementation satisfying the string operations contract. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringExpression.ExpressionFlow
open Objects
open Values (Text Datum)
open Strings.Composition (Env Term Range text lookup)
open Flow.Linear (effect sequence fetch insist expectTrue machine)
open Flow.Linear.Query (Reads)
variable {S : Type} {m : Flow.StringPlan.Methods S} {ops : Strings.Ops S}

theorem command_iff (ok : Flow.StringPlan.Models m ops) {st env h t} :
    Flow.Runs machine (command m ops st) (env,h) () t ↔
      Applied env st t.1 ∧ t.2 = h := by
  rw [Flow.Linear.runs_iff,command_effect ok,← apply_iff]
  rcases t with ⟨next,u⟩
  cases StringExpression.apply env st with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no.1)⟩
  | some t =>
    constructor
    · intro eq
      cases eq
      exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩
      cases eq
      rfl

def Trace (m : Flow.StringPlan.Methods S) (ops : Strings.Ops S) (p : Program)
    (w u : Env × Heap S) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile (command m ops) p) w)
    (Flow.VM.start (.done ()) u)

theorem append {p q w u} :
    Trace m ops (p ++ q) w u ↔ ∃ t, Trace m ops p w t ∧ Trace m ops q t u :=
  Flow.Series.trace_append

theorem trace_iff (ok : Flow.StringPlan.Models m ops) {p env h u} :
    Trace m ops p (env,h) u ↔ Runs env p u.1 ∧ u.2 = h := by
  rw [Trace,Flow.VM.execution_iff]
  induction p generalizing env h with
  | nil =>
    rw [Flow.Series.empty]
    constructor
    · rintro rfl
      exact ⟨.empty,rfl⟩
    · rcases u with ⟨xs,t⟩
      rintro ⟨pr,rfl⟩
      cases pr
      rfl
  | cons st tail ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨⟨xs,t⟩,head,rest⟩
      obtain ⟨start,rfl⟩ := (command_iff ok).mp head
      obtain ⟨endRun,frame⟩ := ih.mp rest
      exact ⟨.next start endRun,frame⟩
    · rintro ⟨runs,frame⟩
      cases runs with
      | next start rest =>
        exact ⟨(_,h),(command_iff ok).mpr ⟨start,rfl⟩,ih.mpr ⟨rest,frame⟩⟩

def Complete (p : Program) :=
  StringPosition.library.Specified ∧ StringForm.library.Specified ∧
    invoked p = true ∧ ∃ final, ∀ {S : Type} {m : Flow.StringPlan.Methods S}
      {ops : Strings.Ops S}, Flow.StringPlan.Models m ops → ∀ h, Trace m ops p ([],h) (final,h)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨pos,form,hit,final,proof⟩
    have ok := StringScripts.StringFlow.plain_models
    exact ⟨pos,form,hit,final,((trace_iff ok).mp (proof ok StringScripts.initial)).1⟩
  · rintro ⟨pos,form,hit,final,runs⟩
    exact ⟨pos,form,hit,final,fun ok _ => (trace_iff ok).mpr ⟨runs,rfl⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringLiteralScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringExpression.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringExpression.ExpressionFlow
