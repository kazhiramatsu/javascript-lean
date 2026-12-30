import Test262RegExpCaseProbeRead

/-! All assertions use disjoint freshly allocated expressions. The
scripts never expose a receiver or share a match result across calls. -/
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

def check (p : Program) := p.all Site.check
def Verified (p : Program) := ∀ s ∈ p, s.Passed

theorem verified (ok : check p = true) : Verified p := by
  induction p with
  | nil => intro _ no;cases no
  | cons s ss ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro x mem
    cases mem with
    | head => exact checked head
    | tail _ prior => exact ih tail x prior

def accepted (n : Nat) (ts : Lex.Tokens) :=
  (readAt n ts).any check

theorem acceptedAt (ok : accepted n ts = true) :
    ∃ p, readAt n ts = some p ∧ Verified p := by
  cases hit : readAt n ts with
  | none => rw [accepted,hit] at ok; cases ok
  | some p =>
    rw [accepted,hit] at ok
    exact ⟨p,rfl,verified ok⟩

end JsProof.Test262.RegExpCaseProbe
