import Test262AsyncIteratorCopyJobs

/-!
Dense logs shared by Array.fromAsync profiles. They depend on indexed
storage and descriptor checks only. This module stays independent of
the property-bag parser, observer routes and callback state machines.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncIteratorObserve
open Values Objects
open GeneratorMeta (V)
open Assign (lengthKey indexKey)
open IteratorCells (State Memory)
open IteratorCells.Id (arrayProto control)
open AsyncIteratorCopy (matchesAt match_value)

abbrev Response := Outcome State V
def freshLog := Arrays.build (some arrayProto) 0 []
def logId := control

def fieldLabel (label : Text) (field : Text) :=
  if label.isEmpty then field else label ++ [46] ++ field

def orFail (h : Memory) : Option Response → Response
  | none => (.typeError,h)
  | some r => r

def checkArray (h : Memory) (i : Nat) (xs : List Datum) : Bool :=
  match h.node i with
  | none => false
  | some o =>
    decide (o.own lengthKey = some (Arrays.lengthDesc xs.length true)) && matchesAt o 0 xs

def ArrayContents (h : Memory) (i : Nat) (xs : List Datum) : Prop :=
  ∃ o, h.node i = some o ∧ o.own lengthKey = some (Arrays.lengthDesc xs.length true) ∧
    ∀ j v vs, xs.drop j = v :: vs → o.own (indexKey j) = some (.fresh (.primitive v))

theorem confirmed {h i xs} (hit : checkArray h i xs = true) : ArrayContents h i xs := by
  dsimp only [checkArray] at hit
  split at hit
  · cases hit
  · next o node =>
    rw [Bool.and_eq_true] at hit
    refine ⟨o,node,of_decide_eq_true hit.1,?_⟩
    intro j v vs atIndex
    have got := match_value hit.2 j atIndex
    rw [Nat.zero_add] at got
    exact got

end JsProof.Test262.AsyncIteratorObserve
