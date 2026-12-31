import Test262FunctionNameMethodCalls

/-! Accept a nonempty sequence of up to thirty-two method groups.
Each invocation has a fresh ordinary object or class and inspects
the full sequence of descriptor names. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameMethod
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameProperty (Name methods symbols Spells)
open FunctionMetadata (Role Label Resolved)
open Objects.RegExpDisplay (Original Render)

structure Program where
  marks : Prefixes
  queries : List Query
  calls : List Plan
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let (marks,t) ← definition (← head (← FunctionNameProperty.preamble ts))
  let (qs,t) ← questions methods t
  let calls ← invocations 32 (← take [.rc] t)
  guard (!calls.isEmpty)
  return ⟨marks,qs,calls⟩

inductive Prepared (r : Render) (marks : Prefixes) (p : Plan) : List Query → Prop where
  | done : Prepared r marks p []
  | more : Observed r marks p q → Prepared r marks p qs → Prepared r marks p (q::qs)

inductive Executed (r : Render) (m : Prefixes) (qs : List Query) : List Plan → Prop where
  | done : Executed r m qs []
  | more : p.Valid → p.Spelling → Prepared r m p qs → Executed r m qs ps →
      Executed r m qs (p::ps)

open RegExpReplacementRendering (compact grouped)

def check (p : Program) :=
  p.calls.all fun plan => p.queries.all (isRight compact p.marks plan)

theorem prepared {r : Render} (sp : Spells r) {m p qs}
    (ok : List.all qs (isRight compact m p) = true) : Prepared r m p qs := by
  induction qs with
  | nil => exact .done
  | cons q qs ih =>
    obtain ⟨observed,rest⟩ := Bool.and_eq_true_iff.mp ok
    refine .more (answered ?_) (ih rest)
    unfold isRight Plan.name
    rw [FunctionNameProperty.display_eq sp]
    exact observed

theorem executed {r : Render} (sp : Spells r) {m qs ps}
    (ok : List.all ps (fun p => List.all qs (isRight compact m p)) = true) :
    Executed r m qs ps := by
  induction ps with
  | nil => exact .done
  | cons p ps ih =>
    obtain ⟨seen,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .more (valid _) (spelling _) (prepared sp seen) (ih rest)

end JsProof.Test262.FunctionNameMethod
