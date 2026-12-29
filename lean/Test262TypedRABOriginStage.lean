import Test262TypedRABOrigin

/-!
One packet certificate covers all selected target/source pairs and
both byte orders. Reassemble the raw body and carry out each proven
transition without trusting the proposal generator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayResize (format)
open TypedArrays.Species (big)
open ForOf.Resize (scalar conversion)
open TypedCtorCopy (readAt)
open TypedArrays.Transfer (lane Copied)
open DataViews (Bytes Stores)

open Resizable (Block)
open IteratorResize (Region Buffer Image Name)
open IteratorResizeEdit (pack)
open ForOf.Resize (load observed number_of_scalar)

open IteratorRegrow (Views)
open IteratorResize (extent owner)
open IteratorStable (Setup)
open IteratorResizeEdit (unpackCells)
open TypedRABBatch (perform Update Updated)

open TypedArrays.Copy (plan)
open TypedArrays.Construction (Initialized)

open DataViews (zeros)
open ForOf.Resize (constructors)
open TypedArrayFamily (Visits)

namespace Staged
open IteratorFragments (Spells Chunk)

theorem stop (vs : Views) (s : Packet) : check vs s [] = true := rfl

theorem more (vs : Views) (s t : Packet) (a : Command) (rest : List Command)
    (ok : step vs s a = some t) (tail : check vs t rest = true) :
    check vs s (a::rest) = true := by rw [check,ok];exact tail

theorem checked (p : Script) (init : p.ready = true)
    (ran : check p.setup.views (begin p.setup) p.commands = true) : verify p = true :=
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
end JsProof.Test262.TypedRABOrigin
