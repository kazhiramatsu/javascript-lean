import Test262TypedMixedSet

/-!
Reassemble the source without sharing the reduction of one assertion
with the next. Each element kind needs an independent proof on both
paths, even on machines using only one byte order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedMixedSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedStaticStore (record)
open TypedArrayStates (bufferId targetId)
open TypedSetGate.Id (typedSrc)
open ByteConversions (Column atIndex)
open TypedArrayIndex (Snapshot Filled exactCell converted region)
open TypedArrayResize (format)
open TypedSetCopy (Contents Pair)
open TypedSetTables (Initialized Supply Policy)
open DataViews (Bytes zeros)
open TypedArrays.Species (big)
open TypedSetSameResize (OwnWrite)
open TypedSetTables (recode ops active)
open TypedArrays.Transfer (Runs remote typed_success)


namespace Staged
open IteratorFragments (Spells Chunk)

def rows (p : Program) (es : List Element) :=
  es.all fun e => check p e true && check p e false

theorem stop (p : Program) : rows p [] = true := rfl

theorem more (p : Program) (e : Element) (rest : List Element)
    (little : check p e true = true) (big : check p e false = true)
    (tail : rows p rest = true) : rows p (e::rest) = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨little,big⟩,tail⟩

theorem checked (p : Program) (ok : ready p = true)
    (done : rows p (Family.numeric.elements true) = true) : verify p = true :=
  Bool.and_eq_true_iff.mpr ⟨ok,done⟩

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
end JsProof.Test262.TypedMixedSet
