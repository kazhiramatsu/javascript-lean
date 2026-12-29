import Test262ArrayJoinNumbers
import Test262IteratorFragments

/-!
Checked fragment trees bind decimal rows, the loop and assertions to the full source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayJoinNumbers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
/-- Search hint only. No string splitting or unverified coverage
assumption occurs in the source theorem. -/
def segments (s : String) : Option (Array (String × Piece)) := do
  let mut pending : List String := []
  let mut chunks : List (String × Piece) := []
  for line in s.splitOn "\n" do
    pending := line :: pending
    unless line.contains ';' || line.contains '}' || line.contains '[' || line.contains '{' || line.contains ',' do continue
    let raw := String.intercalate "\n" pending.reverse
    let some p := readPiece raw | continue
    chunks := (raw,p) :: chunks
    pending := []
  if pending.isEmpty then return chunks.reverse.toArray
  let (last,_)::earlier := chunks | none
  let complete := last ++ "\n" ++ String.intercalate "\n" pending.reverse
  let p ← readPiece complete
  return ((complete,p)::earlier).reverse.toArray

def proposal (s : String) : Option Program := do
  let xs ← segments s
  grouped (xs.toList.map Prod.snd)

namespace Staged
open IteratorFragments (Spells Chunk)

structure Certificate (s : String) where
  tree : Chunk readPiece true s
  program : Program
  parse : grouped tree.items = some program
  executed : verify program = true

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ Spells readPiece true items source ∧
    grouped items = some p ∧ Passed p

theorem passBoth {src pre source : String} (cert : Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  ⟨pre,source,_,_,congrArg (script strict) bind,comment,cert.tree.source,cert.parse,sound (all_rows cert.tree.source cert.parse) cert.executed⟩

end Staged
end JsProof.Test262.ArrayJoinNumbers
