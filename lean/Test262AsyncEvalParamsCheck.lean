import Test262AsyncEvalParamsLaw
import Test262AsyncEvalParamsRead

/-!
The checker executes a single fresh realm. Its equivalence theorem quantifies over every possible initial arguments data property. The completion and client must agree in both directions. The only accepted harness mode is noStrict.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncEvalParams
def Program.Positive (p : Program) : Prop :=
  p.target.generator = !p.client.promise ∧ p.expected = .syntax ∧
  ∃ decl, Inner.parse p.target.text = some decl ∧
    ScopeEval.Clash decl.name.spelling p.target.interval

def Program.checkAt (p : Program) (old : Global) : Bool :=
  (p.evaluate old).any Route.check

theorem syntax_iff (place : ScopeEval.Place) :
    (place == ScopeEval.Place.syntaxError) = true ↔ place = .syntaxError := by
  cases place <;> decide

theorem Program.checkAt_iff (p : Program) (old : Global) :
    p.checkAt old = true ↔ p.Positive := by
  unfold checkAt Positive
  cases read : Inner.parse p.target.text with
  | none =>
    rw [evaluate,no_parse read]
    constructor
    · intro h; cases h
    · rintro ⟨_,_,_,bad,_⟩; cases bad
  | some decl =>
    rw [p.executed read,inspected,adjudicate,syntax_iff,conflict_iff]
    constructor
    · exact fun ⟨gen,clash,error⟩ => ⟨gen,error,decl,rfl,clash⟩
    · rintro ⟨gen,error,other,eq,conflict⟩
      cases eq
      exact ⟨gen,conflict,error⟩

def Program.Succeeds (p : Program) (old : Global) : Prop :=
  ∃ r, p.evaluate old = some r ∧ r.driver.Passes

theorem Program.succeeds_iff (p : Program) (old : Global) :
    p.Succeeds old ↔ p.Positive := by
  rw [← p.checkAt_iff old]
  unfold Succeeds checkAt
  cases found : p.evaluate old with
  | none =>
    constructor
    · rintro ⟨_,bad,_⟩; cases bad
    · intro h; cases h
  | some r =>
    rw [Option.any_some,r.checked]
    constructor
    · rintro ⟨_,eq,pass⟩; cases eq; exact r.success.mp pass
    · exact fun h => ⟨r,rfl,r.success.mpr h⟩

def check (required : Modes) (p : Program) : Bool :=
  decide (required = .sloppy) && p.checkAt none

theorem check_iff {required : Modes} {p : Program} : check required p = true ↔
    required = .sloppy ∧ ∀ old, p.Succeeds old := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq,p.checkAt_iff]
  constructor
  · exact fun ⟨mode,positive⟩ => ⟨mode,fun old => (p.succeeds_iff old).mpr positive⟩
  · exact fun ⟨mode,all⟩ => ⟨mode,(p.succeeds_iff none).mp (all none)⟩

theorem recognized {promise : Bool} {ts : Tokens} {p : Program}
    (read : parse promise ts = some p) : p.fits promise = true := by
  unfold parse at read
  obtain ⟨_,_,read⟩ := AsyncEdge.bind_some read
  obtain ⟨⟨target,tail⟩,_,read⟩ := AsyncEdge.bind_some read
  obtain ⟨_,guarded,read⟩ := AsyncEdge.bind_some read
  have different : (target.generator != promise) = true := AsyncEdge.guard_true guarded
  cases promise with
  | true =>
    obtain ⟨⟨_,_⟩,_,read⟩ := AsyncEdge.bind_some read
    cases read
    exact different
  | false =>
    obtain ⟨_,_,read⟩ := AsyncEdge.bind_some read
    cases read
    exact different

end JsProof.Test262.AsyncEvalParams
