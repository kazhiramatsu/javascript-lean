import Test262IteratorResizeEdit

/-!
Consume checked lexical fragments in order. A separate kernel equality
binds each command to its next scalar packet, independently for both
Number and BigInt. No metaprogram chooses a trusted final state.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (emitted cells concrete atIndex)
open IteratorStable (Rule Write Mutation Setup)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open IteratorRegrow (Views)
open IteratorResize (span)
open IteratorStable (setCell)
open ForOf.Resize (scalar conversion load)
open TypedArrays (SetRead)


namespace Staged
open IteratorFragments (Spells Chunk)

theorem stop (c : Context) (big : Bool) (s : Packet) : check c big s [] = true := rfl

theorem more (c : Context) (big : Bool) (s t : Packet) (a : Command) (rest : List Command)
    (ok : step c big s a = some t) (tail : check c big t rest = true) :
    check c big s (a::rest) = true := by rw [check,ok];exact tail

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
end JsProof.Test262.IteratorResizeEdit
