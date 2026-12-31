import Test262FunctionNameBindingExpanded

/-! A primitive string comparison witnesses both the default's callable cell and an ordinary metadata descriptor on the corresponding newly allocated object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameBinding
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Pair Checked checked title Created created)

def checkOne (k : Site) (data : Option Assertion) (q : Text) (x : Sample) :=
  match generate k data q x with
  | none => false
  | some (f,a) => decide (tag k f = a.expected x)

def Correct (strict : Bool) (k : Site) (data : Option Assertion) (q : Text) (x : Sample) :=
  ∃ f a, Expanded k data q x f a ∧ Transferred strict data.isSome k f ∧ tag k f = a.expected x

theorem passed {k data q x} (strict : Bool) (ok : checkOne k data q x = true) :
    Correct strict k data q x := by
  unfold checkOne at ok
  split at ok
  · cases ok
  next f a code => exact ⟨f,a,expanded code,transferred ..,of_decide_eq_true ok⟩

def checkBoth (k : Site) (b : Block) (x : Sample) :=
  checkOne k (some b.expectation) b.parameter x &&
    match b.declaration with
    | some d => checkOne k none d x
    | none => decide (k = .parameter)

def Both (strict : Bool) (k : Site) (b : Block) (x : Sample) :=
  Correct strict k (some b.expectation) b.parameter x ∧
    match b.declaration with
    | some d => Correct strict k none d x
    | none => k = .parameter

theorem both {k b x} (strict : Bool) (ok : checkBoth k b x = true) : Both strict k b x := by
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨passed strict first,?_⟩
  cases decl : b.declaration with
  | some d => rw [decl] at last; exact passed strict last
  | none => rw [decl] at last; exact of_decide_eq_true last

end JsProof.Test262.FunctionNameBinding
