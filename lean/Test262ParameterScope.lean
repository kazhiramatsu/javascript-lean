import Test262ParameterScopeParse
import Test262ParameterScopeRun

/-!
This strict-safe Script profile binds a full parse, one activation and
every source assertion to the same effective original.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ParameterScope
open Values Objects

def Program.check (p : Program) : Bool :=
  p.valid && p.run.any (fun r => p.checks.all (Check.accepts r.final))

def Program.Success (p : Program) : Prop :=
  p.valid = true ∧ ∃ r, Executed p r ∧ AllObserved r.final p.checks

theorem Program.success {p : Program} (ok : p.check = true) : p.Success := by
  rw [check,Bool.and_eq_true] at ok
  refine ⟨ok.1,?_⟩
  cases done : p.run with
  | none => rw [done] at ok; cases ok.2
  | some r =>
    rw [done] at ok
    exact ⟨r,executed done,all_observed ok.2⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,Program.success ok⟩
end JsProof.Test262.ParameterScope
