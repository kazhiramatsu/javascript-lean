import Test262ScopeEvalParameters
import Test262ScopeEvalConflictRead

/-!
Both syntactic alternatives consume the full outer Script. Errors in its
reader leave no accepted activation or exception certificate.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ScopeEval
open Values Objects

def raw (ts : Tokens) : Option Program :=
  (Read.activation ts).map Program.activation <|> (Read.conflict ts).map Program.conflict

def parse (ts : Tokens) : Option Program := do
  let p ← raw ts
  if p.valid then return p
  none

theorem parsed {ts p} (ok : parse ts = some p) :
    raw ts = some p ∧ p.valid = true := by
  rw [parse] at ok
  obtain ⟨r,seen,ok⟩ := Defaults.splitBind ok
  change (if r.valid then some r else none) = some p at ok
  split at ok
  · rename_i good
    cases ok
    exact ⟨seen,good⟩
  · cases ok
end JsProof.Test262.ScopeEval
