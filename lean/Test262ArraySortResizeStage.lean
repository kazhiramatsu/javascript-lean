import Test262ArraySortResize

/-!
Per-command compact equations are sufficient. Every source fragment is
parsed and its bytes are recombined into the entire checked script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResize.Read (nat width)
open KeyedTable.Read (take Reader Atom)
open ByteConversions (Column)
open IteratorResizeEdit (pack unpackCells transfer Packet)
open TypedArrayResize (format)
open TypedSortResize (full writes numbers observes)
open IteratorResizeCallback (emitted cells)
open Resizable (Block)
open TypedArrays.NatSort (scalar datum sign)
open TypedArrays.Order (Allowed Query)
open TypedSortResize (Command Context Order Piece Script)
open TypedArrays.NatSort (Grade sort)

namespace Staged
open IteratorFragments (Spells Chunk)
open IteratorResizeEdit (Packet)

theorem stop (c : Context) (s : Packet) : traceOK c s [] = true := rfl

theorem more (c : Context) (s t : Packet) (a : Command) (rest : List Command)
    (ok : step c s a = some t) (tail : traceOK c t rest = true) :
    traceOK c s (a::rest) = true := by rw [traceOK,ok];exact tail

theorem checked (p : Script) (init : p.ready = true)
    (all : traceOK p.context (TypedSortResize.begin p.context) p.commands = true) : verify p = true :=
  Bool.and_eq_true_iff.mpr ⟨init,all⟩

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
end JsProof.Test262.ArraySortResize
