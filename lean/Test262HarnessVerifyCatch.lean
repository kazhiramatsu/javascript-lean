import Test262HarnessVerifyJudge

/-!
A throws assertion needs the same-realm constructor. The single
diagnostic client declares its global flag and inspects both constructor
and message from the caught error. Its closing guard runs after exit
from the catch scope.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessVerify
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)
open HarnessProbe (asValue)
open HarnessArray (Decision)
open TryCatch (World)
open DescriptorScripts (readKey)

inductive Expect where
  | success
  | raises
  | caught (expected : Text)
  deriving Lean.ToExpr

def inspect (strict : Bool) (expected : Text) : TryCatch.Action := fun s => do
  let (.normal _,t) ← HarnessSelf.inspect strict false s | none
  let e ← TryCatch.fetch strict "err" t
  let message ← TryCatch.property t e "message"
  guard (HarnessSelf.equal message (.primitive (.text expected)))
  HarnessSelf.normal t

def handler (strict : Bool) (expected : Text) := TryCatch.catchAs "err" (inspect strict expected)

def protectedFailure (strict : Bool) (message expected : Text) : Option TryCatch.World := do
  let s ← HarnessSelf.declare strict "threw" (flag false) HarnessSelf.initial
  let (.normal _,t) ← TryFlow.run .undef (HarnessSelf.failWith message)
    (some (handler strict expected)) none s | none
  guard (decide ((← TryCatch.fetch strict "threw" t) = flag true))
  return t

def Caught (strict : Bool) (message expected : Text) (t : TryCatch.World) : Prop :=
  ∃ s v, HarnessSelf.declare strict "threw" (flag false) HarnessSelf.initial = some s ∧
    TryFlow.Execution .undef (HarnessSelf.failWith message)
      (some (handler strict expected)) none s (.normal v,t) ∧
    TryCatch.fetch strict "threw" t = some (flag true)

theorem caught_sound {strict message expected u} (ok : protectedFailure strict message expected = some u) :
    Caught strict message expected u := by
  unfold protectedFailure at ok
  obtain ⟨start,markInit,res⟩ := unpack ok
  obtain ⟨⟨r,t⟩,ran,rest⟩ := unpack res
  cases r <;> try cases rest
  obtain ⟨mark,hit,finish⟩ := unpack rest
  obtain ⟨_,yes,eq⟩ := unpack finish
  have set := of_decide_eq_true (guarded yes)
  subst mark
  cases eq
  exact ⟨start,_,markInit,TryFlow.run_iff.mp ran,hit⟩

def accept (strict : Bool) (h : World) : Expect → Decision → Option World
  | .success,result => HarnessArray.checkOutcome strict h .returns result
  | .raises,result => HarnessArray.checkOutcome strict h .raises result
  | .caught expected,.fail text => do
    guard (decide (text = expected))
    protectedFailure strict text expected
  | .caught _,.pass => none

def Observed (strict : Bool) (h u : World) : Expect → Decision → Prop
  | .success,result => HarnessArray.Observed strict h u .returns result
  | .raises,result => HarnessArray.Observed strict h u .raises result
  | .caught expected,.fail text => text = expected ∧ Caught strict text expected u
  | .caught _,.pass => False

theorem observed {strict h u e r} (ok : accept strict h e r = some u) :
    Observed strict h u e r := by
  cases e with
  | success => exact HarnessArray.observed (expect := .returns) ok
  | raises => exact HarnessArray.observed (expect := .raises) ok
  | caught expected =>
    cases r with
    | pass => cases ok
    | fail text =>
      rw [accept] at ok
      obtain ⟨_,test,next⟩ := unpack ok
      exact ⟨of_decide_eq_true (guarded test),caught_sound next⟩

end JsProof.Test262.HarnessVerify
