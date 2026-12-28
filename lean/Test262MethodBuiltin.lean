import Test262MethodBuiltinModel

/-!
The proof binds the complete Script to the declarations and assertions.
Each accepted source works in both strict variants. Assertions hold in
every realm meeting the stated initial slot conditions, and an explicit
ordinary projection witnesses those conditions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.MethodBuiltin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Pass (modern strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    Verified modern strict p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {modern : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify modern p = true) (mode : Bool) : Pass modern mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified mode checked⟩

theorem edition_distinct {p : Program} (a : verify false p = true) :
    verify true p = false := by
  have old := (verify_iff.mp a).1
  rw [verify,old];rfl
end JsProof.Test262.MethodBuiltin
