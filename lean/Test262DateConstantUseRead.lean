import Test262DateConstants
import Test262DateAppearance

/-!
A Date input is a reference to one of the checked integer bindings.
No var may replace a helper binding, even indirectly through an older
row. The rest of the input uses exactly the standard DateAppearance
grammar and ordinary observation model.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateConstantUse
open Objects Objects.Dates
open JsProof.Test262.Runtime (Tokens)
open DateConstants (expected)

abbrev Program := DateAppearance.Program
abbrev lexAll := DateAppearance.lexAll
abbrev check := DateAppearance.check
abbrev Verified := DateAppearance.Verified


def argument : DateAppearance.Inputs
  | ⟨.word x,_⟩::⟨.rp,_⟩::t => do
    let n ← DateExpr.lookup expected x
    guard (exact n)
    return (.millis n,t)
  | _ => none

theorem read_argument {x : String} {line afterLine out t}
    (ok : argument (⟨.word x,line⟩::⟨.rp,afterLine⟩::t) = some out) :
    ∃ n, DateExpr.lookup expected x = some n ∧ out = (.millis n,t) ∧
      fromNumber (.ofInt n) = some (.finite n) ∧ Construct (.millis n) (Epoch.clip n) := by
  rw [argument] at ok
  obtain ⟨n,hit,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨within,ok⟩ := DescriptorScripts.guard_then.mp ok
  exact ⟨n,hit,(Option.some.inj ok).symm,DateConstants.representable within,.millis within⟩

def disjoint : Tokens → Bool
  | [] => true
  | ⟨.word "var",_⟩::⟨.word x,_⟩::t => (DateExpr.lookup expected x).isNone && disjoint t
  | _::t => disjoint t

def parse (ts : Tokens) : Option Program := do
  guard (disjoint ts)
  DateAppearance.parseWith argument ts

theorem no_shadow (ok : parse ts = some p) : disjoint ts = true :=
  (DescriptorScripts.guard_then.mp ok).1

end JsProof.Test262.DateConstantUse
