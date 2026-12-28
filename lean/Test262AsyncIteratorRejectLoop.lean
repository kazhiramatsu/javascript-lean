import Test262AsyncIteratorRejectSyntax

/-!
For-of reads every item from a private dense array through the
shared indexed iterator. A test sees its current lexical binding only.
No tested code can reach the hidden array or its iterator at any
suspension. Distinct symbols and objects occupy separate slots. Their
only observable property here is callability and typeof.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorReject
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open Assertion (Constructor Placement Case)
open KeyedTable.Read (Atom)

namespace Loop

def values (i : Nat) : List Leaf → List V
  | [] => []
  | x :: xs =>
    let v := match x with
      | .ordinary => Value.object (20+i)
      | .symbol => .symbol (204+i)
      | .scalar d => .primitive d
    v :: values (i+1) xs

abbrev Stage := Indexed.World State

def ops : Indexed.Ops State := Indexed.plain IteratorCells.layout

def follows (w : Stage) : List V → Bool
  | [] =>
    match Indexed.next ops w with
    | none => false
    | some (ans,u) => decide (Indexed.read u.heap ans doneKey = some (flag true))
  | v::vs =>
    match Indexed.next ops w with
    | none => false
    | some (ans,u) =>
      decide (Indexed.read u.heap ans doneKey = some (flag false)) &&
      decide (Indexed.read u.heap ans valueKey = some v) && follows u vs

inductive Reads : Stage → List V → Prop where
  | finished : Indexed.Step ops w (ans,u) →
      Indexed.read u.heap ans doneKey = some (flag true) → Reads w []
  | next : Indexed.Step ops w (ans,u) →
      Indexed.read u.heap ans doneKey = some (flag false) →
      Indexed.read u.heap ans valueKey = some v → Reads u vs → Reads w (v::vs)

theorem verified {w xs} (ok : follows w xs = true) : Reads w xs := by
  induction xs generalizing w with
  | nil =>
    rw [follows] at ok
    split at ok
    · cases ok
    · next ans t got => exact .finished (Indexed.step_iff.mp got) (of_decide_eq_true ok)
  | cons v vs ih =>
    rw [follows] at ok
    split at ok
    · cases ok
    · next ans t got =>
      rw [Bool.and_eq_true,Bool.and_eq_true] at ok
      exact .next (Indexed.step_iff.mp got) (of_decide_eq_true ok.1.1)
        (of_decide_eq_true ok.1.2) (ih ok.2)

def stage (o : Object) (n : Nat) : Stage :=
  let h := IteratorCells.realm o plain plain plain plain {}
  Indexed.start {h with nodes:=h.nodes ++ List.replicate n plain} source .value

def ordered (xs : List Leaf) : Bool :=
  let vs := values 0 xs
  match Arrays.literal (some arrayProto) (vs.map some) with
  | none => false
  | some o => follows (stage o vs.length) vs

theorem ordered_read {xs} (ok : ordered xs = true) :
    let vs := values 0 xs
    ∃ o, Arrays.literal (some arrayProto) (vs.map some) = some o ∧
      Reads (stage o vs.length) vs := by
  dsimp only [ordered] at ok
  split at ok
  · cases ok
  · next o made => exact ⟨o,made,verified ok⟩

end Loop
end JsProof.Test262.AsyncIteratorReject
