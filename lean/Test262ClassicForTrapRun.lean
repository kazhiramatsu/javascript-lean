import Test262ClassicForTrapCounter

/-!
The executable summary is derived from a finite loop run with
the exact failure phase, post-state and payload. Catch compares the
primitive itself, including when a later unreachable throw differs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForTrap
open ClassicFor (Action Begin Countdown Execution Final Loop Tick Trace always skip)
open ForOf (Exit Scalar)
open JsProof.Values (Text)
open GeneratorMeta (ascii)

/-- Each route retains the literal operands of later, unreachable code.
In particular the first route can contain three different exceptions. -/
inductive Code where
  | init (x : Text) (test : Option Text) (body : Work) (inc : Option Text)
  | test (a b x : Text) (body : Work) (inc : Option Text)
  | body (x : Text) (inc : Option Text)
  | change (v x : Text)
  | count (limit x : Nat)
  deriving Lean.ToExpr

def Code.loop : Code → Loop Frame
  | .init x t work inc => machine (.trap x) t work inc
  | .test a b x work inc => machine (.pair a b) (some x) work inc
  | .body x inc => machine .absent none (.trap x) inc
  | .change v x => machine .absent none (.declare v) (some x)
  | .count n x => spinning n x

def Code.cost : Code → Nat
  | .init .. => 0
  | .count n _ => n+1
  | _ => 1

def Code.stage : Code → ClassicFor.Phase
  | .init .. => .init
  | .test .. => .test
  | .body .. | .count .. => .body
  | .change .. => .increment

def Code.reason : Code → Scalar
  | .init x .. | .test _ _ x .. | .body x .. | .change _ x => .text x
  | .count _ x => .num x

def Code.store : Code → Slots
  | .init .. | .body .. => {}
  | .test a b .. => {left := some a,right := some b}
  | .change v _ => {reached := some v}
  | .count n _ => {counter := n+1}

def Code.result (c : Code) := failed c.stage c.reason {store := c.store}

theorem complete (c : Code) : Execution c.loop [] c.cost {} c.result := by
  cases c with
  | init x test body inc => exact first x test body inc {}
  | test a b x body inc => exact second a b x body inc {}
  | body x inc => exact third x inc {}
  | change v x => exact fourth v x {}
  | count n x => exact count_exact n x

theorem characterize {c : Code} {n r} :
    Execution c.loop [] n {} r ↔ n = c.cost ∧ r = c.result := by
  exact ⟨fun run => run.deterministic (complete c),fun ⟨h,g⟩ => by rw [h,g];exact complete c⟩

/-- CatchClauseEvaluation binds the thrown primitive to a local name.
Neither that binding nor the private payload slot enters the Script's
global variable record. -/
def catchValue (r : Final Frame) : Option (Scalar × Slots) := do
  let .raised .ordinary := r.exit | none
  let some payload := r.state.payload | none
  pure (payload,r.state.store)

theorem caught (c : Code) : catchValue c.result = some (c.reason,c.store) := rfl

theorem under_budget (c : Code) {k} (few : k < c.cost) :
    ClassicFor.run c.loop [] k {} = none :=
  ((complete c).exact _).2.mpr few

end JsProof.Test262.ClassicForTrap
