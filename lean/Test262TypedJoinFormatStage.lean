import Test262TypedJoinFormat

/-!
Split expensive conversions by constructor and separator, and bind
every independently checked source slice to the complete body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take number Reader)
open TypedJoin (Separator argument convert initial)
open TypedCallback.Read (binding)
open Assignments (ascii)
open TypedWindow (Memory Event)
open ArrayJoin (item)
open TypedArrayIndex (Snapshot)
open TypedJoin (strings codec)
open TypedArrayFamily (Family Factory Features)
open TypedColumn (Built normalize image)
open DataViews (History Admits Encoding)
open TypedRange (Sequence sequence)

namespace Staged
open IteratorFragments (Spells Chunk)

def objects (rows : List Row) := rows.all fun row => (run row).isSome

theorem empty : objects [] = true := rfl

theorem row (d : Row) (tail : List Row) (ok : (run d).isSome = true)
    (more : objects tail = true) : objects (d::tail) = true :=
  Bool.and_eq_true_iff.mpr ⟨ok,more⟩

def kinds (xs : Column) (es : List Element) := es.all (check xs)

theorem stop (xs : Column) : kinds xs [] = true := rfl

theorem more (xs : Column) (e : Element) (rest : List Element)
    (ok : check xs e = true) (tail : kinds xs rest = true) : kinds xs (e::rest) = true :=
  Bool.and_eq_true_iff.mpr ⟨ok,tail⟩

def valid (p : Program) := decide (p.raw.length ≤ 10) && !p.rows.isEmpty

theorem checked (p : Program) (ok : valid p = true) (trace : objects p.rows = true)
    (done : kinds p.raw (Family.numeric.elements true) = true) : verify p = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok,trace⟩,done⟩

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
end JsProof.Test262.TypedJoinFormat
