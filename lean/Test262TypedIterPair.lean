import Test262TypedIterCore

/-! This profile alone requires compareArray.js after testTypedArray.js. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedIterPair

abbrev Tokens := TypedIterCore.Tokens
abbrev Program := TypedIterCore.Program
def lexAll := TypedIterCore.lexAll
def parse := TypedIterCore.readFor true
def verify := TypedIterCore.verify

open TypedIterCore (Passed verified)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedIterPair
