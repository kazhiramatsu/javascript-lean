import Test262CallActivationIsolation

/-!
Each accepted Script produces either a list of evaluated call events or a completed trace of the sequential, recursive or bare call. The abrupt branch of each if statement is outside successful executions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallActivation
open GeneratorMeta (V key ascii num str flag unpack repack)
open FunctionReturn (Frame Env fetch)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open ThisForward (Reader)

inductive Program where
  | ordinary (qs : List Check)
  | isolated (scenario : Scenario)
  deriving Lean.ToExpr

inductive Output where
  | ordinary (es : List Event)
  | isolated (trace : Trace)

def run (strict : Bool) : Program → Option Output
  | .ordinary qs => do
    let es ← calls strict qs
    some (.ordinary es)
  | .isolated scenario => do
    let trace ← scenario.trace strict
    if GeneratorMeta.strict trace.assignment scenario.desired then some (.isolated trace)
    else none

inductive Runs (strict : Bool) : Program → Output → Prop where
  | ordinary : Called strict qs es → Runs strict (.ordinary qs) (.ordinary es)
  | isolated : (scenario = .unbound → strict = true) →
      Runs strict (.isolated scenario) (.isolated (scenario.result strict))

theorem run_iff : run strict p = some out ↔ Runs strict p out := by
  constructor
  · intro ok
    cases p with
    | ordinary =>
      rw [run] at ok
      obtain ⟨_,called,done⟩ := unpack ok
      cases done
      exact .ordinary (calls_iff.mp called)
    | isolated scenario =>
      rw [run,execution] at ok
      dsimp only [Bind.bind,Option.bind] at ok
      split at ok
      next yes => cases ok;exact .isolated ((same ..).mp yes)
      next => cases ok
  · intro ok
    cases ok with
    | ordinary called => exact repack (calls_iff.mpr called) rfl
    | isolated held =>
      rw [run,execution]
      exact ite_eq_left ((same ..).mpr held)

theorem Runs.unique (left : Runs strict p x) (right : Runs strict p y) : x = y :=
  Option.some.inj ((run_iff.mpr left).symm.trans (run_iff.mpr right))

theorem Runs.declarations (ok : Runs strict (.ordinary qs) out) :
    ∃ es, out = .ordinary es ∧ ∀ i q, FunctionReturn.slot i qs = some q →
      ∃ ev, FunctionReturn.slot i es = some ev ∧ Observed strict q ev := by
  cases ok with
  | ordinary calls => exact ⟨_,rfl,fun _ q hit => calls.at_index q hit⟩

theorem Runs.isolated_call (ok : Runs strict (.isolated scenario) out) :
    out = .isolated (scenario.result strict) ∧
    scenario.trace strict = some (scenario.result strict) ∧
    GeneratorMeta.strict (scenario.result strict).assignment scenario.desired = true := by
  cases ok with
  | isolated held => exact ⟨rfl,execution ..,(same ..).mpr held⟩

end JsProof.Test262.CallActivation
