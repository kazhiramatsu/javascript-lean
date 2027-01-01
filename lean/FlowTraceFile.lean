import Test262Source

/-!
Replace a certificate's execution by a pointwise equivalent trace, keeping
the lexer, parser, effective bytes, program and result witnesses fixed. The
two directions work for each particular result, including heap changes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TraceFile

variable {T P Z : Type}

def Pass (lex : String → Result T) (parse : T → Option P) (trace : P → Z → Prop)
    (strict : Bool) (effective : String) : Prop :=
  ∃ ts p z, LexedWith lex strict effective ts ∧ parse ts = some p ∧ trace p z

variable {lex : String → Result T} {parse : T → Option P}
  {trace eval : P → Z → Prop} {strict : Bool} {effective : String}

theorem transport (equiv : ∀ p z, trace p z ↔ eval p z) :
    Pass lex parse trace strict effective ↔ Pass lex parse eval strict effective := by
  constructor
  · rintro ⟨ts,p,z,token,read,run⟩
    exact ⟨ts,p,z,token,read,(equiv p z).mp run⟩
  · rintro ⟨ts,p,z,token,read,run⟩
    exact ⟨ts,p,z,token,read,(equiv p z).mpr run⟩

theorem from_check {src header body : String} {ts : T} {p : P} {ok : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (read : parse ts = some p)
    (check : ok = true ↔ ∃ z, trace p z) (passed : ok = true) (strict : Bool) :
    Pass lex parse trace strict (script strict src) := by
  obtain ⟨z,run⟩ := check.mp passed
  exact ⟨ts,p,z,lexedWith lex bind comment tokens strict,read,run⟩

theorem Pass.post {post : P → Z → Prop} (file : Pass lex parse trace strict effective)
    (law : ∀ p z, trace p z → post p z) :
    ∃ ts p z, LexedWith lex strict effective ts ∧ parse ts = some p ∧ trace p z ∧ post p z := by
  obtain ⟨ts,p,z,token,read,run⟩ := file
  exact ⟨ts,p,z,token,read,run,law p z run⟩

end JsProof.Test262.TraceFile
