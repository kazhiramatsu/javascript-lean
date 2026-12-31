import Test262SmTypedShadowRoute
import Test262SmClassLoopRepeat

/-!
For each resumed iterator step obtain the concrete iterator result, read its done descriptor, check it against the loop expectation and preserve the earlier heap. The loop counter is a binary64 value with exact increments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedShadow
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot Classified fetch)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSet (config live built)
open SmTypedSeries (view cell)
open SmTypedDense (blank)
open TypedSetGate.Id (typedSrc)
open IteratorObjects (nextKey)
open Objects.Iteration

open TypedArrays.Iter (Trace Row Extends Delivered rows)
open Indexed (Layout Answer Cells viewNext)
open SmClassLoop (Advance)

abbrev World := Indexed.World Unit

section
variable {foreign : Bool} {p : Layout} {a : Witness} {cells : Cells}
  {u t : World} {out : Answer Unit} {item : Row} {xs : List Row} {n i : Nat}

def Observed (out : Answer Unit) (expected : Bool) :=
  ∀ call : Calls Unit, Get call out.2.heap out.1 IteratorResult.doneKey
    (.object out.1) 1 (.normal (flag expected),out.2.heap) ∧
    Harness.same (.flag expected) (.flag expected) = true

theorem read {d : Bool} (fresh : IteratorResult.Created h j value d out.1 out.2.heap) :
    Observed out d :=
  fun call => ⟨(fresh.reads call).2,(Harness.same_iff ..).mpr rfl⟩

theorem seen (result : Delivered p h item out) : Observed out false := by
  cases result with
  | single fresh => exact read fresh
  | pair _ _ _ fresh => exact read fresh

end

/-- Expected loop iterations precede exactly one final next call. -/
inductive Tested (foreign : Bool) (p : Layout) (a : Witness) (cells : Cells) (bound : Nat) :
    Nat → World → List Row → World → Prop where
  | stop {u : World} {out : Answer Unit} (guard : (Number.ofNat bound).lt (.ofNat bound) = false)
      (lookup : Next foreign u.heap)
      (call : viewNext p a cells u = some (.normal out))
      (made : IteratorResult.Created u.heap p.object .undef true out.1 out.2.heap)
      (tested : Observed out true) (ended : out.2.cursor.source = none) :
      Tested foreign p a cells bound bound u [] out.2
  | more {i : Nat} {u t : World} {out : Answer Unit} {item : Row} {xs : List Row}
      (advance : Advance i bound)
      (lookup : Next foreign u.heap)
      (call : viewNext p a cells u = some (.normal out))
      (made : Delivered p u.heap item out)
      (tested : Observed out false)
      (tail : Tested foreign p a cells bound (i+1) out.2 xs t) :
      Tested foreign p a cells bound i u (item::xs) t

variable {foreign : Bool} {p : Layout} {a : Witness} {cells : Cells}
  {u t : World} {xs : List Row} {n i : Nat}

theorem Tested.post (run : Tested foreign p a cells n i u xs t) :
    i + xs.length = n ∧ t.cursor.source = none ∧ Extends u.heap t.heap := by
  induction run with
  | stop _ _ _ fresh _ ended => exact ⟨rfl,ended,fresh.2.2.1⟩
  | more _ _ _ made _ _ ih =>
    obtain ⟨count,ended,keep⟩ := ih
    rw [Nat.add_assoc,Nat.add_comm 1] at count
    exact ⟨count,ended,fun j o old => keep _ _ (made.preserved j o old)⟩

theorem tested (trace : Trace (Next foreign) p a cells u xs t)
    (bound : n ≤ 2^53) (start : i + xs.length = n) :
    Tested foreign p a cells n i u xs t := by
  induction trace generalizing i with
  | done lookup call made ended =>
    have same : i = n := start
    rw [same]
    exact .stop ((Number.natural_lt bound bound).trans (decide_eq_false (Nat.lt_irrefl _)))
      lookup call made (read made) ended
  | more lookup call made _ ih =>
    rw [List.length_cons,Nat.add_comm _ 1,← Nat.add_assoc] at start
    exact .more (SmClassLoop.advance (start ▸ Nat.le_add_right (i+1) _) bound)
      lookup call made (seen made) (ih start)

theorem count (k : Indexed.Kind) (i : Nat) (xs : Column) :
    (rows k i xs).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => rw [rows,List.length_cons,List.length_cons,ih]

end JsProof.Test262.SmTypedShadow
