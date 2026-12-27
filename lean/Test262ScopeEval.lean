import Test262ScopeEvalParse
import Test262ScopeEvalRun
import Test262ScopeEvalDispatch

/-!
Source-bound runtime assertions for direct eval in two disjoint sites.
All requested modes must pass. Both branches require a positive parse of
the eval Script. A dynamic exception is certified only by a name conflict.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ScopeEval
open Values Objects

def accepts (strict : Bool) : Program → Bool
  | .activation p => (p.run strict).any (fun r => p.checks.all (ParameterScope.Check.accepts r.final))
  | .conflict p => (p.failure strict).isSome

def check (required : Modes) (p : Program) : Bool :=
  p.valid && (!required.includes false || accepts false p) &&
    (!required.includes true || accepts true p)

def Success (strict : Bool) : Program → Prop
  | .activation p => ∃ r, Executed strict p r ∧ ParameterScope.AllObserved r.final p.checks ∧
      ∃ text d, Inner.Parsed text d ∧ d.name = p.outer ∧
        ((p.first.text = some text ∧ p.second.text = none) ∨
         (p.second.text = some text ∧ p.first.text = none))
  | .conflict p => (∃ d, Performed strict p.interval p.text ⟨d,.syntaxError⟩ ∧
      Inner.Parsed p.text d ∧ strict = false ∧ d.name = p.localName) ∧
      Triggered p strict ∧ Caught p strict

theorem selected {p required} (ok : check required p = true) (strict : Bool)
    (included : required.includes strict = true) :
    p.valid = true ∧ accepts strict p = true := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨ok.1.1,?_⟩
  cases strict with
  | false =>
    have yes := ok.1.2
    rw [included] at yes
    exact yes
  | true =>
    have yes := ok.2
    rw [included] at yes
    exact yes

theorem success {p required} (ok : check required p = true) (strict : Bool)
    (included : required.includes strict = true) : Success strict p := by
  obtain ⟨valid,test⟩ := selected ok strict included
  cases p with
  | activation p =>
    rw [accepts] at test
    cases ran : p.run strict with
    | none => rw [ran] at test; cases test
    | some r =>
      rw [ran] at test
      exact ⟨r,executed ran,ParameterScope.all_observed test,executed_source (executed ran) valid⟩
  | conflict p =>
    rw [accepts] at test
    cases failed : p.failure strict with
    | none => rw [failed] at test; cases test
    | some d => exact ⟨⟨d,caused failed,origin failed⟩,triggered failed,caught failed⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.valid = true ∧ Success strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program} {required : Modes}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : check required p = true) (strict : Bool) (included : required.includes strict = true) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,(parsed read).2,success ok strict included⟩
end JsProof.Test262.ScopeEval
