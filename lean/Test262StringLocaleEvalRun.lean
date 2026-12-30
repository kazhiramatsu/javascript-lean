import Test262LiteralEval
import Test262StringLocaleLegacy

/-! No local declaration can capture eval. A permitted direct eval
returns the value of its one ExpressionStatement. Its result is the
receiver, with lookup and strict comparison as in the legacy reader. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringLocaleEval
open Values (Text)
open StringLocale (initial)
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
  StringLocaleLegacy.observe initial (p.test v)

def check (p : Program) := (run (fun _ => true) p).isSome

def Verified (p : Program) :=
  StringLocale.Listed p.direction ∧
  ∃ v final, LiteralEval.Literal p.source v ∧
    StringLocaleLegacy.Skipped initial (p.test v) final ∧
    ∀ allow : Text → Bool, allow p.source = true → run allow p = some final

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  cases hit : run (fun _ => true) p with
  | none => rw [check,hit] at ok;cases ok
  | some last =>
    obtain ⟨v,read,done⟩ := Objects.Assign.bind_some_iff.mp hit
    have literal : LiteralEval.single p.source = some v := read
    refine ⟨StringLocale.listed _,v,last,LiteralEval.literal literal,
      StringLocaleLegacy.skipped done,?_⟩
    intro allow yes
    rw [run,LiteralEval.evaluate,ite_eq_left yes,literal]
    exact done

theorem denied {p : Program} {policy : Text → Bool} (no : policy p.source = false) :
    run policy p = none := by
  rw [run,LiteralEval.evaluate,no]
  rfl

end JsProof.Test262.StringLocaleEval
