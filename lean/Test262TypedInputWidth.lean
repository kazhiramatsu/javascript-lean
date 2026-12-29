import Test262TypedInputBig

/-!
Direct BigInt64Array and BigUint64Array construction. The caller supplies
source values and per-index expectations. The proof reuses the array
iterator and converts each value to its canonical signed/unsigned width.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedInputWidth
open Objects Values
open TypedInputBig (probe Derived derived)
abbrev Tokens := Lex.Tokens
abbrev Program := TypedInputBig.Direct
def lexAll := TypedInputBig.lexAll
def parse := TypedInputBig.Read.direct
def verify (p : Program) := TypedArrayWrite.isBig p.kind && probe .array p.items (.values p.expected) [p.kind]
def Passed (p : Program) := ∃ out, Derived p.items (.values p.expected) p.kind .passthrough out
theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨kind,q⟩ := Bool.and_eq_true_iff.mp ok
  exact derived (flags:=⟨false,false,false⟩) kind q (.head _) rfl (.head _)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩

end JsProof.Test262.TypedInputWidth
