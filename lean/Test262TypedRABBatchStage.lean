import Test262TypedRABBatch

/-!
Separate kernel equations for each decoded fragment and packet
transition. A final proof reassembles the complete source in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABBatch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorStable (Mutation Setup setCell)
open IteratorRegrow (Views)
open IteratorResizeEdit (Mode Context Job)
open KeyedTable.Read (Reader take)
open ForOf.Resize (scalar conversion load)

open IteratorResizeEdit (pack unpackCells transfer)
namespace Staged
open IteratorFragments (Spells Chunk)

theorem stop (c : Context) (big : Bool) (s : Packet) : traceOK c big s [] = true := rfl

theorem more (c : Context) (big : Bool) (s t : Packet) (a : Command) (rest : List Command)
    (ok : step c big s a = some t) (tail : traceOK c big t rest = true) :
    traceOK c big s (a::rest) = true := by rw [traceOK,ok];exact tail

theorem checked (p : Script) (init : p.ready = true)
    (numbers : p.ran false = true) (bigints : p.ran true = true) : verify p = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨init,numbers⟩,bigints⟩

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
end JsProof.Test262.TypedRABBatch
