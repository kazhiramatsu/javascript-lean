import Test262TypedSortStableRead
import Test262TypedSortStableCall

/-!
Tie the source's array creation, both returned typed arrays and both
compareArray assertions to a single length and the explicit expectation.
The proof handles both endian choices and all mutable factory rosters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrays.NatSort (Sorted)
open TypedColumn (Built witness)
open TypedSpan (Every every)
open TypedSort (Opens Reordered)
open SourceArray (ascending descending)
open Iteration.ArrayFrom (Runs)

def verify (p : Program) :=
  let g := p.size/4
  decide (p.size ≤ 128 ∧ 4*g = p.size ∧ p.expected = blocks g)

def Generated (n : Nat) :=
  Runs SourceArray.ctx SourceArray.ops (SourceArray.state n 0) .start (SourceArray.complete n) ∧
  (SourceArray.complete n).heap.extra.reverse = (ascending n).map SourceArray.emit ∧
  TypedCtorNew.Dense ((ascending n).map cell)

structure Passed (p : Program) : Prop where
  initial : Generated p.size
  all : ∀ flags : Features, flags.immutable = false → ∀ half le,
    Every (fun f => Visits (fun e => Both p.size p.expected e f le)
      (Family.numeric.elements half)) (TypedCtorNew.options true flags)

theorem generated {n : Nat} (lt : n ≤ 128) : Generated n := by
  refine ⟨SourceArray.created (Nat.le_trans lt (by decide)),?_,TypedCtorNew.dense _ ?_⟩
  · exact (List.map_reverse ..).symm
  · rw [List.length_map,ascending,List.length_reverse,SourceArray.length]
    exact Nat.le_trans lt (by decide)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨small,eq,expected⟩ := of_decide_eq_true ok
  refine ⟨generated small,fun flags off half le => every (fun f mem =>
    TypedArrayFamily.visits_iff.mpr (fun e seen => ?_))⟩
  have sized := Nat.le_trans (Nat.le_of_eq eq) small
  have answer := both sized off mem ((Family.numeric.admitted e half).mp seen).1 le
  rw [eq,← expected] at answer
  exact answer

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSortStable
