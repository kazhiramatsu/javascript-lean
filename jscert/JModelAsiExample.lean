import JModelAsiFile
import Test262Reflexivity

/-!
The last condition test occurs at the seventeenth head. An exhausted
evaluator budget is neither a failed assertion nor divergence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.AsiMachine.Example
open Test262 Test262.Asi

def source := "for (var i=0; i<=15; i++) {} i"

def read (body : String) : Option Asi.Stmt := do
  let .ok tokens := Asi.lexAll body | none
  Asi.parse tokens

def execute (budget : Nat) :=
  (read source).bind fun p => Asi.evaluate budget p (Asi.initial p)

def sixteen := Values.Datum.number (Values.Number.ofNat 16)

theorem incomplete : execute 16 = none := by kernel_rfl

theorem reached :
    execute 17 = some (Asi.normal sixteen,[("i",sixteen)]) := by kernel_rfl

theorem unbounded :
    ∃ ts p, Asi.lexAll source = .ok ts ∧ Asi.parse ts = some p ∧
      Asi.evaluate 16 p (Asi.initial p) = none ∧
      Trace (compile p) (Asi.initial p) (Asi.normal sixteen) [("i",sixteen)] := by
  have ok := reached
  obtain ⟨p,parsed,ran⟩ := Objects.Assign.bind_some_iff.mp ok
  have limited := incomplete
  rw [execute,parsed] at limited
  unfold read at parsed
  cases scanned : Asi.lexAll source with
  | error e =>
    rw [scanned] at parsed
    cases parsed
  | ok ts =>
    rw [scanned] at parsed
    exact ⟨ts,p,rfl,parsed,limited,evaluated.mp ⟨17,ran⟩⟩

end JsProof.JSCert.Registered.AsiMachine.Example
