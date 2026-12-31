import Test262FunctionAnonymousBindingTokens

/-! Reject unparsed inner source, and keep the one-versus-two-call distinction even for negative assertions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionAnonymousBinding
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionBodyConversion (literal parameter all_arguments parameters)
open AsyncNamedScope (Environment descend named)

def steps : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (s,t) ← assertion t
    let code ← compile s.source
    guard (s.nested = code.nested)
    return s::(← steps n t)

def parse (ts : Tokens) : Option Program := do
  guard (!ts.isEmpty)
  steps 6 ts

def accepts (s : Site) :=
  match compile s.source with
  | none => false
  | some c => decide (s.nested = c.nested) && Harness.same (observed c) (.text s.expected)

def check : Program → Bool
  | [] => true
  | s::p => accepts s && check p

theorem accepted {s} (ok : accepts s = true) :
    ∃ c, compile s.source = some c ∧ s.nested = c.nested ∧ observed c = .text s.expected := by
  unfold accepts at ok
  cases parsed : compile s.source <;> rw [parsed] at ok
  · cases ok
  · have h := Bool.and_eq_true_iff.mp ok
    exact ⟨_,rfl,of_decide_eq_true h.1,(Harness.same_iff _ _).mp h.2⟩

end JsProof.Test262.FunctionAnonymousBinding
