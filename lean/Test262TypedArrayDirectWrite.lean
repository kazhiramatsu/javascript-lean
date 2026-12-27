import Test262TypedArrayDirectRead

/-! Bind both agent byte orders and both Script modes to the complete
input. BigInt replay is uniform in byte order, so the checker needs
one pass even though the theorem quantifies over both interpretations. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayDirectWrite

def check : Program → Bool
  | .forward p => p.run false && p.run true
  | .growth p => p.run false && p.run true
  | .series p => p.run

def Verified : Program → Prop
  | .forward p => ∀ little, p.Passed little
  | .growth p => ∀ little, p.Passed little
  | .series p => ∀ little, p.Passed little

theorem verified_iff : check program = true ↔ Verified program := by
  cases program with
  | forward p =>
    rw [check,Bool.and_eq_true,p.run_iff,p.run_iff,Verified]
    exact ⟨(fun both little => by cases little;exact both.1;exact both.2),
      fun run => ⟨run false,run true⟩⟩
  | growth p =>
    rw [check,Bool.and_eq_true,p.run_iff,p.run_iff,Verified]
    exact ⟨(fun both little => by cases little;exact both.1;exact both.2),
      fun run => ⟨run false,run true⟩⟩
  | series p => exact ⟨fun ok little => (p.run_iff little).mp ok,
      fun ok => (p.run_iff false).mpr (ok false)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (TypedArrayResizeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : TypedArrayResizeScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true)
    (strict : Bool) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,verified_iff.mp ok⟩

end JsProof.Test262.TypedArrayDirectWrite
