import Test262StringPatternPairFields

/-! Execute both calls and compare the retained result arrays. There
is no oracle array and no rendering of the RegExp source. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringPatternPair
open Objects
open Values (Text Datum)
open StringScripts (World)

structure Program where
  left : Input
  first : Argument
  second : Argument
  right : Text
  deriving Lean.ToExpr

def execute (p : Program) : Option Bool := do
  let (subject,h) ← receive p.left
  let (a,t) ← matched h subject p.first
  let (b,u) ← executed t p.second p.right
  guard (decide (a ≠ b))
  return fields u ⟨a,b⟩

def check (p : Program) := (execute p).getD false

def Verified (p : Program) :=
  ∃ subject h a t b u, Received p.left subject h ∧ Matched h subject p.first a t ∧
    Executed t p.second p.right b u ∧ a ≠ b ∧ Observed u ⟨a,b⟩

theorem verified (ok : check p = true) : Verified p := by
  have good : execute p = some true := by
    unfold check at ok
    cases ran : execute p with
    | some b => rw [ran] at ok; exact congrArg some ok
    | none => rw [ran] at ok; cases ok
  obtain ⟨⟨subject,h⟩,recv,rest⟩ := Assign.bind_some_iff.mp good
  obtain ⟨⟨a,t⟩,left,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨b,u⟩,right,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,fresh,done⟩ := Assign.bind_some_iff.mp rest
  exact ⟨_,_,_,_,_,_,received recv,matched_ok left,executed_ok right,
    of_decide_eq_true (GeneratorMeta.guarded fresh),observed (Option.some.inj done)⟩

end JsProof.Test262.StringPatternPair
