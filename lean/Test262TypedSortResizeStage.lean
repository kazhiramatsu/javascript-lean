import Test262TypedSortResize

/-!
Per-command equations and one source-bound certificate. Each transition
is checked once on compact cells, then interpreted by the general proof
for all kinds and both byte orders.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)
open TypedArrays.NatSort (Grade scalar)
open IteratorResizeCallback (emitted cells concrete projected)
open Resizable (Block)
open IteratorResizeEdit (pack unpackCells transfer Packet)
namespace Staged
open IteratorFragments (Spells Chunk)
open IteratorResizeEdit (Packet)

theorem stop (c : Context) (s : Packet) : traceOK c s [] = true := rfl

theorem more (c : Context) (s t : Packet) (a : Command) (rest : List Command)
    (ok : step c s a = some t) (tail : traceOK c t rest = true) :
    traceOK c s (a::rest) = true := by rw [traceOK,ok];exact tail

theorem checked (p : Script) (init : p.ready = true)
    (all : traceOK p.context (begin p.context) p.commands = true) : verify p = true :=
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
end JsProof.Test262.TypedSortResize
