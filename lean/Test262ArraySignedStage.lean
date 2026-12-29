import Test262ArraySigned
import Test262IteratorFragments

/-!
Each fragment is a complete prelude or input, operation and test.
Only the indexed reads and divisions in the reachable branches run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySigned
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Iteration
open Conversion (valueOfKey toStringKey)
open ArrayJoin (joinKey)

open ArrayCoercion (src Memory Book inert)
open Compound.ArithmeticNumber (quotient)
open KeyedTable.Read (number)

/-- Search hint only. No string splitting or unverified coverage
assumption occurs in the source theorem. -/
def segments (s : String) : Option (Array (String × Piece)) := do
  let mut pending : List String := []
  let mut chunks : List (String × Piece) := []
  for line in s.splitOn "\n" do
    pending := line :: pending
    unless line.contains ';' || line.contains '}' do continue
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

theorem stop (h : Memory) : run h [] = true := rfl

theorem more (h u : Memory) (t : Trial) (ts : List Trial) (ok : step h t = some u)
    (tail : run u ts = true) : run h (t::ts) = true := by rw [run,ok];exact tail

theorem complete (p : Program) (h : Memory) (init : start p.mode = some h)
    (ok : run h p.tests = true) : verify p = true := by rw [verify,init];exact ok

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
  ⟨pre,source,_,_,congrArg (script strict) bind,comment,cert.tree.source,cert.parse,sound cert.executed⟩

end Staged
end JsProof.Test262.ArraySigned
