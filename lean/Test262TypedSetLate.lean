import Test262TypedSetEffects

/-! One detachment during an indexed read, then another getter
observation. This profile requires the separate detach host. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedSetLate
abbrev Tokens := TypedSetEffects.Tokens
abbrev Program := TypedSetEffects.Program
def lexAll := TypedSetEffects.lexAll
def parse := TypedSetEffects.parseLate
def verify := TypedSetEffects.check true
def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ TypedSetEffects.Passed true p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,TypedSetEffects.verified checked⟩

end JsProof.Test262.TypedSetLate
