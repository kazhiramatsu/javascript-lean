import Test262ArrayLocaleResize

/-!
A checked partition of the entire body. The model keeps the numeric
host condition under both Script variants.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Staged
open IteratorFragments (Spells Chunk)

structure Certificate (s : String) where
  tree : Chunk readPiece true s
  program : Script
  parse : grouped tree.items = some program
  executed : verify program = true

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ Spells readPiece true items source ∧
    grouped items = some p ∧ Passed strict p

theorem passBoth {src pre source : String} (cert : Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  ⟨pre,source,_,_,congrArg (script strict) bind,comment,cert.tree.source,cert.parse,
    sound cert.executed strict⟩

end Staged
end JsProof.Test262.ArrayLocaleResize
