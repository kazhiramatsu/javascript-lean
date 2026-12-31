import Test262FunctionMembershipLoopsRepeated

/-! The two expected tally values are checked against the exact final counters. The public result includes each mutation and the original constructor return override. -/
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

def Moving (n a b yes no : Nat) :=
  Set setter inner 19 Prototypes.legacyKey (.object 10) (.object 19) 4 (.normal true,linked) ∧
  FunctionNew.Base.Constructed FunctionSurface.call body 0 localFn 4 source
      (.normal (.object 19),linked) ∧
  Defined linked 10 true overrideFn hooked ∧
  Prototypes.Change.Applied 0 .object hooked (.object 19) (.object 1)
    (.normal (.object 19),reset) ∧
  Runs n (Body a b) 0 ⟨linked,0,0⟩ ⟨reset,yes,no⟩

theorem moving {n a b} (first : a < b) (second : b < n) (small : n ≤ 2^53) :
    Moving n a b (b-a) (a+(n-b)) :=
  ⟨nested.2.1,nested.2.2.2,installation.1,installation.2,phases first second small⟩

inductive Section where
  | short (inside outside : Nat) (expected : Bool)
  | moving (n a b yes no : Nat)
  | pair (n : Nat) (now later : Bool)
  | group (n : Nat) (now later : Bool)
  deriving Lean.ToExpr

abbrev Program := List Section

end JsProof.Test262.FunctionMembershipLoops
