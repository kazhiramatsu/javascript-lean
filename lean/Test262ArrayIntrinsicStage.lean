import Test262ArrayIntrinsic
import Test262IteratorFragments

/-!
Each separate kernel reduction is bounded by one statement.
The balanced parse tree accounts for the whole source. Every execution
edge compares both endpoints using the entire heap and callback state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayIntrinsic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Conversion (valueOfKey toStringKey)
open ArrayJoin (joinKey)

open ObjectTag (World Native)
open Tagging (tagKey)
open ObjectBox (Brand)

open ObjectTag (allocate record link shape ordinary callback call)
open Iteration
/-- A proposed heap carries only the changed intrinsic descriptors, the
fresh suffix and the additional state. Every edge compares the full
decoded worlds by definitional equality in the kernel. -/
structure Picture where
  changes : List (Nat × Object)
  fresh : List Object
  extra : ObjectTag.State
  deriving Lean.ToExpr

def Picture.decode (p : Picture) : World :=
  let base := p.changes.foldl (fun nodes e => nodes.set e.1 e.2) boot.nodes
  ⟨base ++ p.fresh,p.extra⟩

/-- Used by the elaborator, not the certificate. -/
def save (t : World) : Picture :=
  let changes := (t.nodes.take boot.nodes.length).zipIdx.filterMap fun pair =>
    if (boot.node pair.2) = some pair.1 then none else some (pair.2,pair.1)
  ⟨changes,t.nodes.drop boot.nodes.length,t.extra⟩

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

theorem stop (h : Picture) : run h.decode [] = true := rfl

theorem more (h u : Picture) (t : Command) (ts : List Command) (ok : step h.decode t = some u.decode)
    (tail : run u.decode ts = true) : run h.decode (t::ts) = true := by rw [run,ok];exact tail

theorem complete (p : Program) (h : Picture) (init : start = some h.decode)
    (ok : run h.decode p.tests = true) : verify p = true := by rw [verify,init];exact ok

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
end JsProof.Test262.ArrayIntrinsic
