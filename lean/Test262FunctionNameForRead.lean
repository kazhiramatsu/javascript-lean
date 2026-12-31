import Test262FunctionNameForHead

/-! Require all three declarations and the call from the single for-of loop. Both branches of the expected value are source inputs. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameFor
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)

structure Program where
  entries : List Sample
  template : Text
  yes : Text
  no : Text
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let (entries,t) ← table ts
  let (q,t) ← direct (← routine "testForInHead" t)
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word binder,.dot,.word "name",.comma] t
  let (yes,no,t) ← branch t
  let [] ← outside "testForInHead" t | none
  return ⟨entries,q,yes,no⟩

def expected (p : Program) (x : Sample) : Text := if x.named then p.yes else p.no

def assertName (p : Program) (x : Sample) : Bool :=
  match expand p.template x with
  | none => false
  | some f => decide (title f (FunctionMetadata.ascii binder) = expected p x)

def NameOf (p : Program) (x : Sample) :=
  ∃ f, Evaluated p.template x f ∧ title f (FunctionMetadata.ascii binder) = expected p x

theorem checked_name {p x} (ok : assertName p x = true) : NameOf p x := by
  unfold assertName at ok
  split at ok
  · cases ok
  next f compiled => exact ⟨f,expanded compiled,of_decide_eq_true ok⟩

end JsProof.Test262.FunctionNameFor
