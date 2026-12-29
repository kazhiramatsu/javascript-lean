import Test262TypedJoinGrowth

/-!
No harness constructors or typed constructor helpers are used here.
The increment precedes resize. Both counts and the final result are
consumed by the source reader.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedJoinOnce

abbrev Tokens := Lex.Tokens
abbrev Program := TypedJoinGrowth.Case
def lexAll := TypedJoinGrowth.lexAll
def parse := TypedJoinGrowth.Read.once
def verify := TypedJoinGrowth.check

def Passed (c : Program) := ∀ le, TypedJoinGrowth.Runs c .int8 le

theorem verified {p : Program} (ok : verify p = true) : Passed p :=
  TypedJoinGrowth.run ok .int8

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩


end JsProof.Test262.TypedJoinOnce
