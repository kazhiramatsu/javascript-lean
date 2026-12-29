import Test262TypedRABSetSource

/-!
One balanced fragment tree connects the untrusted adapter to
the full script. The replay proves each transition independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetSource
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Species (big)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot exactCell Filled)
open TypedSetCopy (Contents)
open TypedCtorCopy (readAt)
open DataViews (Bytes zeros)
open ForOf.Resize (scalar conversion)
open ByteConversions (Column atIndex)
open IteratorResizeEdit (cell pack unpackCells)
open IteratorResize (Buffer Region Image Name owner extent)
open IteratorRegrow (Views)
open IteratorStable (Setup)
open Resizable (Block)
open TypedRABOrigin (Cells Sampled Compared values column below)

open TypedArrays.Transfer (scalarOffset Runs rawOps remote Present offset_normal target_live bad_source)
open TypedSetCopy (slots load Pair)
open TypedSetTables (Transferred)
open TypedRABOrigin (edit Edited edited)
open TypedRABBatch (validate)
open TypedArrayFamily (Visits)
open ForOf.Resize (constructors)

namespace Staged
open IteratorFragments (Spells Chunk)

theorem stop (vs : Views) (s : Packet) : check vs s [] = true := rfl

theorem more (vs : Views) (s t : Packet) (a : Command) (rest : List Command)
    (ok : step vs s a = some t) (tail : check vs t rest = true) :
    check vs s (a::rest) = true := by rw [check,ok];exact tail

theorem checked (p : Script) (init : p.ready = true)
    (ran : check p.setup.views (begin p) p.commands = true) : verify p = true :=
  Bool.and_eq_true_iff.mpr ⟨init,ran⟩

structure Certificate (s : String) where
  tree : Chunk readPiece true s
  program : Script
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
end JsProof.Test262.TypedRABSetSource
