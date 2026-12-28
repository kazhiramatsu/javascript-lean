import Test262ArrayRatingsRun
import Test262ArrayRatingsPropose

/-!
Strict and ordinary Script goals bind the exact rendered rows and
the fully consumed suffix. The adapter echoes the same source expression
as the one occurring in the proved declaration.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayRatings
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ArraySort.Ratings (Grade group buckets ranked stable_payload sortedRows entry stamp lookup
  address gradeOf identity_preserved unique_permutation)

def Pass (strict : Bool) (effective : String) :=
  ∃ header, ∃ s : Source, ∃ ts c, effective = script strict (header ++ s.body) ∧
    headerOK header = true ∧ lexAll s.tail = .ok ts ∧ parse ts = some c ∧
    Passed s.blocks c

theorem passBoth {header : String} {s : Source} {ts c}
    (comment : headerOK header = true) (lex : lexAll s.tail = .ok ts)
    (parsed : parse ts = some c) (ok : verify s.blocks c = true) (mode : Bool) :
    Pass mode (script mode (header ++ s.body)) :=
  ⟨header,s,ts,c,rfl,comment,lex,parsed,ran ok⟩

def candidate (body : String) : Bool :=
  match Propose.input body with
  | none => false
  | some s =>
    match lexAll s.tail with
    | .ok ts => (parse ts).any (verify s.blocks)
    | _ => false
end JsProof.Test262.ArrayRatings
