import Test262FunctionRestNamesRead

/-! A script checks every call and, when present, the complete strict iteration with both syntax errors for each element. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionRestNames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Negative
open Negative.Bindings (Parameter Definition)
open GeneratorMeta (unpack)
open JsProof.Test262.Runtime (Lexeme Tokens)

def checks : Option (List Name) → Bool
  | none => true
  | some ns => decide (visit ns = some (ns.map Name.value))

def Checked : Option (List Name) → Prop
  | none => True
  | some ns => Traversed ns ∧ Caught (ns.map Name.value) (sources ns)

def check (p : Program) := p.calls.all verify && checks p.invalid
def Verified (p : Program) := Passed p.calls ∧ Checked p.invalid

theorem checked {task} (ok : checks task = true) : Checked task := by
  cases task with
  | none => exact True.intro
  | some ns => exact ⟨traversed (of_decide_eq_true ok),caught ns⟩

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨passed a,checked b⟩

end JsProof.Test262.FunctionRestNames
