import Test262FunctionMembershipLoopsConstruction

/-! Only the first iteration reaches the user-defined hook. A false left operand performs no membership call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembershipLoops
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)
open FunctionMembership (callable localFn overrideFn method own fn plainObj Defined installed)
open Values (Number)

inductive AndThen : Nat → Bool → Bool → Prop where
  | first : ChecksX → AndThen i true false
  | skipped : AndThen i false false

def live (i : Nat) := decide (i = 0)

theorem shortCircuit {n} (small : n ≤ 2^53) :
    Runs n AndThen 0 true (live n) := by
  refine visits small live ?_
  intro i _
  cases i with
  | zero => exact .first setup.2.2
  | succ => exact .skipped

def One (n : Nat) (answer : Bool) (_ : Nat) (_ _ : Unit) :=
  Built ∧ Runs n AndThen 0 true answer

def ShortChecks (inner outer : Nat) (answer : Bool) :=
  Defined FunctionMembership.initial localFn true overrideFn simple ∧
    Runs outer (One inner answer) 0 () ()

theorem shortChecks {n m} (inner : n ≤ 2^53) (outer : m ≤ 2^53) :
    ShortChecks n m (live n) :=
  ⟨setup.1, visits outer (fun _ => ()) (fun _ _ => ⟨setup.2.1,shortCircuit inner⟩)⟩

end JsProof.Test262.FunctionMembershipLoops
