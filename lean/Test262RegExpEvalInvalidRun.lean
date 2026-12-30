import Test262RegExpEvalInvalidLiteral
import Test262RegExpInvalidRun

/-! The constructor observes the literal's result as flags. A specific
RegExpInitialize violation is required. A parser miss cannot justify
the caught error or suppress the outer Test262Error constructor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpEvalInvalid
open Objects
open Values (Text Number)

structure Program where
  pattern : Text
  flags : Argument
  deriving Repr, Lean.ToExpr

def attempt (p : Program) : RegExpInvalid.Program :=
  ⟨⟨p.pattern,some p.flags.result⟩,.catchError none⟩

def check (p : Program) := p.flags.check && RegExpInvalid.check (attempt p)

def Verified (p : Program) :=
  Executed p.flags ∧ RegExpInvalid.Verified (attempt p) ∧
    RegExpFault.Rejects p.pattern p.flags.result

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨arg,bad⟩ := Bool.and_eq_true_iff.mp ok
  have trapped := RegExpInvalid.verified bad
  exact ⟨admitted arg,trapped,trapped.violation⟩

theorem caught {p : Program} (ok : Verified p) :
    ∀ after : Objects.Value → StringScripts.World → Option (Outcome StringScripts.State Objects.Value),
      Outcome.after (RegExpFault.rejectedCall RegExpInvalid.ops RegExpInvalid.syntaxPrototype
        (attempt p).target RegExpInvalid.initial) after =
          some (.throwValue (.object RegExpInvalid.raised.1),RegExpInvalid.raised.2) :=
  ok.2.1.interrupted

end JsProof.Test262.RegExpEvalInvalid
