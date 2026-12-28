import Test262RegExpUnicodeMatchScalar

/-! Scalar assertions and array assertions have disjoint result checks.
Each path evaluates its own method before observing the post-state. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeMatch
open Values (Text)

inductive Program where
  | array (p : RegExpItems.Program)
  | query (p : RegExpProtocol.Program)
  | replace (r : Text) (p : RegExpProtocol.Program)
  deriving Lean.ToExpr

def check : Program → Bool
  | .array p => verifyArray p
  | .query p => RegExpProtocol.check .search search p
  | .replace r p => RegExpProtocol.check .replace (replacement r) p

def Verified : Program → Prop
  | .array p => VerifiedArray p
  | .query p => RegExpProtocol.Verified .search Searched p
  | .replace r p => RegExpProtocol.Verified .replace (Replaced r) p

theorem verified (ok : check p = true) : Verified p := by
  cases p with
  | array => exact array_verified ok
  | query => exact RegExpProtocol.verified searched ok
  | replace r => exact RegExpProtocol.verified (replaced r) ok

end JsProof.Test262.RegExpUnicodeMatch
