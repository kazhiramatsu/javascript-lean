import Test262FunctionCallVectorsFrame

/-! Standard metadata and a bounded host premise for concatenating a diagnostic prefix with a built-in function's implementation-defined source representation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionCallVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open DescriptorScripts (Store)
open FunctionThis (Family ctor target)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

def Metadata := Test262.Properties.lookup (Test262.Properties.standard "Function")
    ⟨["Function","prototype","call"],"length",none,false,false,true⟩ =
    some ⟨⟨["Function","prototype"],"call","call",1⟩,.length⟩

theorem metadata : Metadata := by rfl'

def Fits (render : Family → Text) := ∀ k, (render k).length ≤ 9007199254740479

def Printable := ∀ render, Fits render → ∀ (k : Family) (msg : Text), msg.length ≤ 512 →
  (msg ++ render k).length ≤ 9007199254740991

theorem printable : Printable := by
  intro render h k msg size
  rw [List.length_append]
  exact Nat.add_le_add size (h k)

def execute (p : Program) : Option Saved := do
  let s ← run ⟨false,some p.sloppyCount⟩ p.first {}
  let s ← run ⟨true,some p.strictCount⟩ p.second s
  let s ← run ⟨false,none⟩ p.third s
  run ⟨true,none⟩ p.fourth s

def check (p : Program) :=
  same (num 1) (num p.arity) && forEach rejected p.failures && (execute p).isSome

def Verified (p : Program) :=
  Metadata ∧ Printable ∧ same (num 1) (num p.arity) = true ∧ Each ThrowsAt p.failures ∧
  ∃ s t u r, Runs ⟨false,some p.sloppyCount⟩ p.first {} s ∧
    Runs ⟨true,some p.strictCount⟩ p.second s t ∧ Runs ⟨false,none⟩ p.third t u ∧
    Runs ⟨true,none⟩ p.fourth u r

end JsProof.Test262.FunctionCallVectors
