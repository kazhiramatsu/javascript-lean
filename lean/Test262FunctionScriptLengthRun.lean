import Test262FunctionScriptLengthRead

/-! Termination is structural on the script. Every assertion receives the heap left by preceding operations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionScriptLength
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (lengthKey infoName parent fresh capture)

def execute : Program → State → Option State
  | [],s => some s
  | c::cs,s => do execute cs (← step s c)

inductive Runs : Program → State → State → Prop where
  | nil : Runs [] s s
  | cons : Step s c u → Runs cs u t → Runs (c::cs) s t

theorem runs {p s t} (ok : execute p s = some t) : Runs p s t := by
  induction p generalizing s with
  | nil => cases ok;exact .nil
  | cons c cs ih =>
    obtain ⟨_,hit,r⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped hit) (ih r)

def check (p : Program) := (execute p initial).isSome
def Verified (p : Program) := ∃ t, Runs p initial t

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases r : execute p initial with
  | none => rw [r] at ok;cases ok
  | some t => exact ⟨t,runs r⟩

end JsProof.Test262.FunctionScriptLength
