import Test262TypedCallback
import Test262TypedArrayUpdateStep

/-!
Record each Get, (possibly repeated) Set, length access, and detachment
of a mutable typed receiver. The validation before dispatch snapshots
the number of visits. The individual Gets see the then-current bytes.
Projected images are discharged by the integer-indexed write simulation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackChange
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrayUpdate (Image Mirrors Frame image)
open TypedArrayWrite (Layout State fromView fromHeap)
open TypedCallback (Target Inherited Species sinkId)
open TypedArrays.Callback (Traversal)


inductive Step where
  | read (i : Nat) (value : Datum)
  | set (i : Nat) (value : Datum)
  | length (n : Nat)
  | detach
  deriving Repr, Lean.ToExpr

def fetch (a : Image) (i : Nat) : Option V := do
  let n ← TypedArrayUpdate.numeric (Assign.indexKey i)
  TypedArrayIndex.observed .read (a.own n)

def move (a : Image) : Step → Option Image
  | .read i d => if fetch a i = some (.primitive d) then some a else none
  | .set i d => do
    let n ← TypedArrayUpdate.numeric (Assign.indexKey i)
    let (.normal true,w) ← TypedArrayUpdate.put a n (.primitive d) | none
    return w
  | .length n => if a.size.getD 0 = n then some a else none
  | .detach => if a.size.isSome then some a.detach else none

def replay (a : Image) : List Step → Option Image
  | [] => some a
  | x::xs => do replay (← move a x) xs

variable {S : Type} {c : Layout} {s : State S} {a b : Image}

def ReadAt (c : Layout) (s : State S) (i : Nat) (value : V) :=
  ∃ n, TypedArrayIndex.Classified (Assign.indexKey i) (.numeric n) ∧
    TypedArrayIndex.observed .read ((c.snapshot s).descriptor n) = some value ∧
    TypedArrayIndex.NoLookup (c.snapshot s) (Assign.indexKey i) ((c.snapshot s).descriptor n)

theorem fetched (ok : Mirrors a c s) (got : fetch a i = some v) : ReadAt c s i v := by
  obtain ⟨n,route,found⟩ := Assign.bind_some_iff.mp got
  have valid := TypedArrayUpdate.numeric_iff.mp route
  rw [ok.own] at found
  exact ⟨n,valid,found,TypedArrayIndex.no_lookup valid _⟩

inductive Moves (c : Layout) (s : State S) : Step → State S → Prop where
  | read : ReadAt c s i (.primitive v) → Moves c s (.read i v) s
  | write : (∀ call, TypedArrayWrite.setIndexed TypedArrayUpdate.abrupt call c s
        (Assign.indexKey i) (.primitive d) (.object c.id) = some (.normal true,t)) →
      Moves c s (.set i d) t
  | length : (c.record s).length.getD 0 = n → Moves c s (.length n) s
  | detach : (c.record s).length.isSome = true →
      Moves c s .detach {s with capacity:=.detached}

theorem moved (ok : Mirrors a c s) (next : move a x = some b) :
    ∃ t, Moves c s x t ∧ Mirrors b c t := by
  cases x with
  | read i v =>
    rw [move] at next
    split at next
    · rename_i found
      cases next
      exact ⟨s,.read (fetched ok found),ok⟩
    · cases next
  | set i d =>
    obtain ⟨n,route,tail⟩ := Assign.bind_some_iff.mp next
    obtain ⟨⟨answer,w⟩,write,done⟩ := Assign.bind_some_iff.mp tail
    cases answer with
    | normal flag =>
      cases flag with
      | false => cases done
      | true =>
        cases done
        obtain ⟨t,wrote,after⟩ := ok.put write
        exact ⟨t,.write (fun _ => TypedArrayWrite.indexed_iff.mpr
          ⟨_,TypedArrayUpdate.numeric_iff.mp route,.same rfl wrote⟩),after⟩
    | _ => cases done
  | length n =>
    rw [move] at next
    split at next
    · rename_i yes
      cases next
      exact ⟨s,.length (by rw [ok.size,yes]),ok⟩
    · cases next
  | detach =>
    rw [move] at next
    split at next
    · rename_i yes
      cases next
      exact ⟨_,.detach (by rw [ok.size,yes]),ok.detached⟩
    · cases next

inductive Trace (c : Layout) : State S → List Step → State S → Prop where
  | nil {start : State S} : Trace c start [] start
  | next {start t u : State S} : Moves c start x t → Trace c t xs u → Trace c start (x::xs) u

theorem traced (ok : Mirrors a c s) (runs : replay a xs = some b) :
    ∃ t, Trace c s xs t ∧ Mirrors b c t := by
  induction xs generalizing a s with
  | nil => cases runs;exact ⟨s,.nil,ok⟩
  | cons x xs ih =>
    obtain ⟨mid,first,rest⟩ := Assign.bind_some_iff.mp runs
    obtain ⟨t,step,next⟩ := moved ok first
    obtain ⟨u,tail,after⟩ := ih next rest
    exact ⟨u,.next step tail,after⟩

theorem replay_append (ok : replay a xs = some b) (ys : List Step) :
    replay a (xs ++ ys) = replay b ys := by
  induction xs generalizing a with
  | nil => cases ok;rfl
  | cons x xs ih =>
    obtain ⟨mid,first,rest⟩ := Assign.bind_some_iff.mp ok
    rw [List.cons_append,replay,first]
    exact ih rest
end JsProof.Test262.TypedCallbackChange
