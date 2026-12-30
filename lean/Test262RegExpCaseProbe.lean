import Test262RegExpCaseProbeTicket

/-! Complete Script input with no unsupported statements. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpCaseProbe
open Objects
open Values (Text)
open Objects.RegExpFold (Enclosure)
open TypedArrayBrands (Tokens Reader)
open RegExpLegacyCase (Mode accepts Canonicalized)
open RegExpSimple (Edition compiled)
open RegExpCursor (initial create Context Method)
open RegExpSteps (ops)
open StringScripts (World)
open RegExpUnicodeExec (primitive)
open RegExpModifierParts (Slice)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ss : List Slice, LexedWith (RegExpModifierParts.lex (ss.map Slice.text))
    strict effective (RegExpModifierParts.tokens ss) ∧ ss ≠ [] ∧ All 0 ss

theorem pass {header : String} (s : Batch 0) (comment : headerOK header = true)
    (nonempty : s.slices.isEmpty = false) :
    ∀ strict, Pass strict (script strict (header ++ s.body)) := by
  intro strict
  exact ⟨s.slices,lexedWith _ rfl comment
    (RegExpModifierParts.validated rfl s.valid.covered) strict,
    (fun eq => by rw [eq] at nonempty; cases nonempty),s.valid⟩

end JsProof.Test262.RegExpCaseProbe
