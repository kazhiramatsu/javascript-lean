import ObjectRegExpDisplayPattern
import Test262RegExpRecompileDisplay
import Test262StringMatchCreation
import ObjectDelete

/-! The two source languages accepted here both have a concrete
witness of the display contract. All subsequent steps permit every
grammar and spelling satisfying that contract. An independent
counterexample explains why the fresh matcher's behavior is outside
the conclusion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpNewMatcher
open Objects
open Values (Text)
open StringScripts (World)
open RegExpIterator (Pattern)
open StringFlags (Realm prototype matchingKey)
open RegExpDisplay.Syntax (Grammar Printed Valid display)

def exampleGrammar : Grammar :=
  ⟨fun s => s = [46] ∨ s = [92,119],fun _ => True⟩

theorem inhabited (p : Pattern) : Printed exampleGrammar p.source := by
  have ok : exampleGrammar.term p.source := by
    cases p with
    | dot => exact Or.inl rfl
    | word => exact Or.inr rfl
  have alt : RegExpDisplay.Syntax.Alternative exampleGrammar p.source [p.source] := by
    have t := RegExpDisplay.Syntax.Alternative.term ok .empty
    rw [List.append_nil] at t
    exact t
  refine ⟨⟨_,.last alt,trivial⟩,?_⟩
  cases p <;> exact Strings.allowed_iff.mp rfl

def parseGlobal (s : Text) := RegExpModifier.compile ⟨s,some [103]⟩

def wrappedMatch (s input : Text) := do
  let p ← parseGlobal (display s)
  if RegExpCore.supported p.rule.header input then
    return (p.rule.search input .posZero).isSome
  else none

def disjunction : Text := [97,124,98]
def grouped : Text := [40,63,58,97,124,98,41]

set_option exponentiation.threshold 4096
set_option maxHeartbeats 600000 in
theorem equivalent_original :
    ∃ p q, parseGlobal disjunction = some p ∧ parseGlobal grouped = some q ∧
      (∀ s, Objects.RegExpContext.compile s p.rule.modes p.rule.body =
        Objects.RegExpContext.compile s q.rule.modes q.rule.body) ∧
      ∀ s n, p.rule.search s n = q.rule.search s n := by
  let p := (parseGlobal disjunction).get rfl
  let q := (parseGlobal grouped).get rfl
  exact ⟨p,q,rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩

set_option maxHeartbeats 600000 in
theorem changed_behavior :
    wrappedMatch disjunction [47,97] = some true ∧
    wrappedMatch grouped [47,97] = some false := by exact ⟨rfl,rfl⟩

end JsProof.Test262.RegExpNewMatcher
