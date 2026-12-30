import Test262StringReplaceMatrixGuards

/-! Check each source assertion independently. Neither regexp
construction nor operation selection sees the expected value. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.StringReplaceMatrix
open Objects
open Values (Text Number)
open LiteralCallback (Body Piece)
open LiteralMatrix (Row Loop Query data)
open LiteralProtocol (Home Own text)

inductive Action where
  | typeCheck (expected : Text)
  | nameCheck (expected : Text)
  | lengthCheck (expected : Nat)
  | raises (violation : Violation)
  | regular (origin : Home) (s q t expected : Text)
  | replaceHook (s flag value t expected : Text)
  | arrow (mode : Own) (s q expected : Text)
  deriving Repr, Lean.ToExpr

def Action.check : Action → Bool
  | .typeCheck v => decide (typeName (.object 1) = some v)
  | .nameCheck v => decide (Tagging.ascii method.name = v)
  | .lengthCheck n => decide (method.length = n)
  | .raises v => v.check
  | .regular _ s q t v =>
    (LiteralMatrix.Query.valid false ⟨s,.construct q⟩ && data t) &&
      Strings.allowed v && decide (Strings.Replacement.applyText .all s q t = v)
  | .replaceHook s flag value t v =>
    data s && data flag && data value && data t && decide (value = v)
  | .arrow mode s q v =>
    data s && data q && LiteralProtocol.check mode s q v

def Action.TrueInRealm : Action → Prop
  | .typeCheck v => read 0 request.property (.object 1) ∧ typeName (.object 1) = some v
  | .nameCheck v => read 1 "name" (text v)
  | .lengthCheck n => read 1 "length" (.primitive (.number (.ofNat n)))
  | .raises v => v.Throws
  | .regular origin s q t v =>
    LiteralMatrix.Source.compileG (.construct q) = some (LiteralReplace.code q) ∧
    Text.Representable v ∧
    ∃ tail, Strings.Protocol.Executed .es2025 (LiteralProtocol.direct q)
      (LiteralProtocol.plain s t) (LiteralCursor.heap 0 [] origin)
      (.normal (some (text v)),LiteralCursor.heap 0 tail origin)
  | .replaceHook s flag value t v =>
    Strings.Protocol.Executed .es2025 (LiteralProtocol.custom value)
      (LiteralProtocol.plain s t) (LiteralProtocol.overrideTable flag)
      (.normal (some (text v)),LiteralProtocol.overrideTable flag)
  | .arrow mode s q v => LiteralProtocol.Returned mode s q v

theorem true_in_realm {a : Action} (ok : a.check = true) : a.TrueInRealm := by
  cases a with
  | typeCheck x => exact ⟨found,of_decide_eq_true ok⟩
  | nameCheck x =>
    have eq : Tagging.ascii method.name = x := of_decide_eq_true ok
    subst x
    exact function_name
  | lengthCheck x =>
    have eq : method.length = x := of_decide_eq_true ok
    subst x
    exact arity
  | raises v => exact thrown ok
  | regular origin s q t v =>
    obtain ⟨before,result⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨yes,bound⟩ := Bool.and_eq_true_iff.mp before
    obtain ⟨inputs,template⟩ := Bool.and_eq_true_iff.mp yes
    have c := LiteralMatrix.checked inputs
    have same := of_decide_eq_true result
    subst v
    exact ⟨c.compiled,Strings.allowed_iff.mp bound,
      LiteralProtocol.replacement (s := s) (q := q)
        (c.input.allowed (by decide)) (Nat.lt_of_le_of_lt c.input.2 (by decide))
        (c.search.allowed (by decide)) ((LiteralMatrix.fits template).allowed (by decide)) origin⟩
  | replaceHook s flag value t v =>
    have same : value = v := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
    subst v
    exact LiteralProtocol.custom_return flag value s t
  | arrow mode s q v => exact LiteralProtocol.returned.mp (Bool.and_eq_true_iff.mp ok).2

end JsProof.Test262.StringReplaceMatrix
