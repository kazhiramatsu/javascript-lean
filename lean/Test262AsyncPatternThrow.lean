import Test262AsyncPatternThrowLink

/-! Closed synchronous Script certificates, for both strict and sloppy
    execution of a positive Test262 test with no extra includes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncPatternThrow

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Passes

theorem pass {src header body : String} {tokens : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok tokens) (parsed : parse tokens = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨tokens,p,lexedWith lexAll bind comment tokenized strict,parsed,p.check_iff.mp checked⟩

theorem Pass.effects {strict : Bool} {raw : String} (h : Pass strict raw) :
    ∃ ts p t, LexedWith lexAll strict raw ts ∧ parse ts = some p ∧ Post p t := by
  obtain ⟨ts,p,lex,parsed,t,run⟩ := h
  exact ⟨ts,p,t,lex,parsed,AsyncPatternThrow.effects run⟩

theorem post_iff {strict : Bool} {raw : String} :
    Pass strict raw ↔
      ∃ ts p t, LexedWith lexAll strict raw ts ∧ parse ts = some p ∧ Post p t :=
  ⟨Pass.effects,fun ⟨ts,p,t,lex,parsed,run⟩ => ⟨ts,p,lex,parsed,t,run.execution⟩⟩

end JsProof.Test262.AsyncPatternThrow
