import Test262AsyncParamsFacts

/-! Synchronous assert.throws observes a call, with no request for next
    and no promise job. This profile cannot certify an async listener. -/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.AsyncParamThrow
open AsyncParams (Evaluation Fault readProgram evaluate completed checkEffects
  checkEffects_iff thrown_iff facts Facts abrupt)

abbrev Tokens := AsyncParams.Tokens
abbrev lexAll := AsyncParams.lexAll

structure Program where
  model : AsyncParams.Program
  expected : Fault
  deriving Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let p ← readProgram ts
  let .throws e := p.observation | none
  return ⟨p,e⟩

theorem source {ts : Tokens} {p : Program} (found : parse ts = some p) :
    readProgram ts = some p.model ∧ p.model.observation = .throws p.expected ∧
      p.model.valid = true ∧ p.model.isAsync = false := by
  rw [parse] at found
  cases r : readProgram ts with
  | none => rw [r] at found; cases found
  | some model =>
    rw [r] at found
    dsimp only [Bind.bind,Option.bind] at found
    cases o : model.observation <;> rw [o] at found <;> cases found
    refine ⟨rfl,o,AsyncParams.source_accepts r,?_⟩
    change model.isAsync = false
    rw [AsyncParams.Program.isAsync,o]

def Program.check (p : Program) : Bool :=
  (evaluate p.model).any fun e =>
    decide (completed p.model e = .thrown p.expected) && checkEffects p.model e

structure Post (p : Program) (e : Evaluation) : Prop where
  common : Facts p.model e
  generator : p.model.form.generator = true
  initialization : e.bound.fault = some p.expected
  thrown : completed p.model e = .thrown p.expected
  neverEntered : (p.model.stage e.bound).entered = false
  neverCounted : p.model.expectedCount = 0

def Program.Passes (p : Program) := ∃ e, Post p e

theorem Program.check_iff {p : Program} (valid : p.model.valid = true) :
    p.check = true ↔ p.Passes := by
  constructor
  · intro ok
    obtain ⟨e,ran⟩ := AsyncParams.evaluation_exists valid
    rw [Program.check,ran,Option.any_some,Bool.and_eq_true,
      decide_eq_true_eq,checkEffects_iff valid ran] at ok
    obtain ⟨gen,fail⟩ := (thrown_iff _ _ _).mp ok.1
    obtain ⟨_,skipped,count⟩ := abrupt (p := p.model) fail
    exact ⟨e,facts valid ran ok.2,gen,fail,ok.1,skipped,ok.2.1.symm.trans count⟩
  · rintro ⟨e,h⟩
    rw [Program.check,h.common.computed,Option.any_some,Bool.and_eq_true,
      decide_eq_true_eq,checkEffects_iff valid h.common.computed]
    exact ⟨h.thrown,h.common.checked⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Passes

theorem pass {src header body : String} {tokens : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok tokens) (parsed : parse tokens = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨tokens,p,lexedWith lexAll bind comment tokenized strict,parsed,
    (Program.check_iff (source parsed).2.2.1).mp checked⟩

theorem Pass.effects {strict : Bool} {raw : String} (h : Pass strict raw) :
    ∃ ts p e, LexedWith lexAll strict raw ts ∧ parse ts = some p ∧
      p.model.isAsync = false ∧ Post p e := by
  obtain ⟨ts,p,lex,parsed,e,post⟩ := h
  exact ⟨ts,p,e,lex,parsed,(source parsed).2.2.2,post⟩

end JsProof.Test262.AsyncParamThrow
