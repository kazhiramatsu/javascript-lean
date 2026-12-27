import Test262LiteralEval
import Test262StringCaseLegacy

/-! No local declaration can capture eval. A permitted direct eval
returns the value of its one ExpressionStatement. Its result is the
receiver, with lookup and strict comparison as in the legacy reader. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCaseEval
open Values (Text)
open StringCaseLegacy (initial)
open StringCalls.Parser (datum)

structure Program where
  source : Text
  direction : Objects.Strings.Casing.Direction
  expected : Text
  deriving Lean.ToExpr

def Program.test (p : Program) (value : Text) : StringCaseLegacy.Guard :=
  ⟨⟨.plain (datum (.text value)),p.direction⟩,true,.plain (datum (.text p.expected))⟩

def run (allow : Text → Bool) (p : Program) := do
  let v ← LiteralEval.evaluate allow p.source
  StringCaseLegacy.observe initial (p.test v)

def check (p : Program) := (run (fun _ => true) p).isSome

def Verified (p : Program) :=
  StringGuard.Listed (StringCase.method p.direction) ∧
  ∃ v final, LiteralEval.Literal p.source v ∧
    StringCaseLegacy.Skipped initial (p.test v) final ∧
    ∀ allow : Text → Bool, allow p.source = true → run allow p = some final

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  cases hit : run (fun _ => true) p with
  | none => rw [check,hit] at ok;cases ok
  | some last =>
    obtain ⟨v,read,done⟩ := Objects.Assign.bind_some_iff.mp hit
    have literal : LiteralEval.single p.source = some v := read
    refine ⟨StringGuard.listed _,v,last,LiteralEval.literal literal,
      StringCaseLegacy.skipped done,?_⟩
    intro allow yes
    rw [run,LiteralEval.evaluate,ite_eq_left yes,literal]
    exact done

end JsProof.Test262.StringCaseEval
