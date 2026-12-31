import Test262FunctionEvalDeclarationExecute

/-! Repeated invocations start with fresh function variables. Only object allocations are retained for the next assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionEvalDeclaration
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
open FunctionAnonymousBinding (scanBody Fresh fresh prepared build Gate)

def valid (x : Site) :=
  match compile x with
  | none => false
  | some q => decide (x.call = q.closure)

def correct (x : Site) :=
  match compile x with
  | none => false
  | some q => decide (x.call = q.closure) && Harness.same q.value x.expected

theorem site {x} (ok : correct x = true) {g : Gate}
    (allowed : Permits g x) (ambient h) :
    ∃ t, Evaluates g ambient h x x.expected t := by
  unfold correct at ok
  cases matched : compile x with
  | none => rw [matched] at ok; cases ok
  | some q =>
    rw [matched] at ok
    have ⟨calls,result⟩ := Bool.and_eq_true_iff.mp ok
    have eq := (Harness.same_iff _ _).mp result
    exact ⟨nextState h q,eq ▸ evaluated allowed ambient h matched (of_decide_eq_true calls)⟩

abbrev Program := List Site

def Allowed (g : Gate) : Program → Prop
  | [] => True
  | x::xs => Permits g x ∧ Allowed g xs

inductive Ran (g : Gate) (ambient : Env) : Store → Program → Store → Prop where
  | done : Ran g ambient h [] h
  | next {x} : Evaluates g ambient h x x.expected t →
    Ran g ambient t xs u → Ran g ambient h (x::xs) u

end JsProof.Test262.FunctionEvalDeclaration
