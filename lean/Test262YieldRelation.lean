import Test262YieldRelationRead
import Test262YieldRelationResults

/-!
Evaluate each Script mode independently. The two proof paths use
the same source but bind the delegated generator's receiver differently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldRelation
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorControl (Flow Receipt)
open GeneratorPause (Stage)
open BoxedBrand (World)
open GeneratorMethod (Reply)
open GeneratorMeta (ascii)

def verify (p : Program) := (observed false p).isSome && (observed true p).isSome

theorem checked {p} (ok : verify p = true) (strict : Bool) : Passed strict p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  cases strict with
  | false => exact passed a
  | true => exact passed b

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed strict p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,checked yes mode⟩

end JsProof.Test262.YieldRelation
