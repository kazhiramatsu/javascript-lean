import Test262RegExpBracedStatement

/-! Join fragments in order. An unterminated call or an extra assertion
continuation prevents a full-program certificate. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
namespace JsProof.Test262.RegExpBraced
open Objects
open Values (Text Number Datum)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpCore (Pattern Class Member Code AnswerId)
open RegExpRawUnits (Rule code inspect Inspected inspected)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpMatch (Lookup)
open RegExpModifier (ctorName)
open RegExpLine (evalName)
open Objects.Compound.Power (Engine ExactAt)

def assemble (rev : List Command) (pending : Option Start) : Program → Option (List Command)
  | [] => if rev.isEmpty || pending.isSome then none else some rev.reverse
  | .trivia :: rest => assemble rev pending rest
  | .execute c :: rest => if pending.isSome then none else assemble (c :: rev) none rest
  | .start call :: rest => if pending.isSome then none else assemble rev (some call) rest
  | .finish target :: rest => do
    let s ← pending
    let cmd ← close s target
    assemble (cmd :: rev) none rest

def produced := assemble [] none

def check (items : Program) := (produced items).any all

def Verified (items : Program) : Prop :=
  ∃ steps, produced items = some steps ∧
    ∀ engine, ExactAt engine 2 24 → Executed engine steps (steps.flatMap trace)

theorem verified (ok : check items = true) : Verified items := by
  unfold check at ok
  cases hit : produced items with
  | none => rw [hit] at ok; cases ok
  | some cs =>
    rw [hit] at ok
    exact ⟨cs,hit,fun _ => executed ok⟩

end JsProof.Test262.RegExpBraced
