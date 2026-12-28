import Test262ArrayConcatCreateInherited

/-!
Inspect the species result before copying. The same receiver would reject
an ordinary Set. Show that the defined property belongs to the fresh
array and the sequence of ordinary observations reaches that result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads defineId)
open IteratorCells.Id (numberProto)

open Arrays.OwnOnly (empty filled)

def invoke (h : Memory) (old : Nat) (a : Input) : Option (Nat × Memory) := do
  let u := a.prepare h
  guard (resolved u)
  guard (checkedField u methodId (key "call") (.object callId))
  let (.normal (i,j),t) ← ArrayConcat.beginCall ops u a.receiver | none
  guard (locked old t)
  guard (decide (t.node j = some (empty arrayProto)))
  let (.normal (.object k),z) ← ArrayConcat.visit ops j 1 t 0 [.object i] | none
  guard (decide (j=k))
  return (j,z)

def Contrast (h : Memory) (j : Nat) :=
  ∀ (v : V) (call : Calls State),
    Set call h j (indexKey 0) v (.object j) 2 (.normal false,h) ∧
    ops.range.edit.create h j 0 v =
      some (Completion.normal (),h.setNode j (filled arrayProto v))

def Invoked (h : Memory) (old : Nat) (a : Input) (j : Nat) (z : Memory) :=
  let u := a.prepare h
  Resolved u ∧ Reads u methodId (key "call") (.object callId) ∧
  ∃ (i : Nat) (t : Memory) (n : Nat),
    ArrayConcat.beginCall ops u a.receiver = some (Completion.normal (i,j),t) ∧
    Locked old t ∧ Contrast t j ∧
    ArrayConcat.Executes ops u a.receiver [] (.normal (.object j),z) n

theorem invoked {h old a j z} (ok : invoke h old a = some (j,z)) : Invoked h old a j z := by
  obtain ⟨_,method,ok⟩ := unpack ok
  obtain ⟨_,call,ok⟩ := unpack ok
  obtain ⟨⟨s,t⟩,start,ok⟩ := unpack ok
  cases s with
  | normal pair =>
    obtain ⟨i,k⟩ := pair
    obtain ⟨_,locked,ok⟩ := unpack ok
    obtain ⟨_,child,ok⟩ := unpack ok
    obtain ⟨⟨result,u⟩,visit,ok⟩ := unpack ok
    cases result with
    | normal v =>
      cases v with
      | object l =>
        obtain ⟨_,matchesIndex,ok⟩ := unpack ok
        cases ok
        obtain rfl := of_decide_eq_true (guarded matchesIndex)
        obtain ⟨n,work,_⟩ := (ArrayConcat.visit_iff (Nat.zero_le 1)).mp visit
        have parent := locked_ok (guarded locked)
        refine ⟨resolved_ok (guarded method),checked_get (guarded call),i,t,n,start,
          parent,?_,.run start work⟩
        obtain ⟨o,node,slot,_⟩ := parent
        intro v calls
        have both := Arrays.OwnOnly.contrast (of_decide_eq_true (guarded child)) node slot v calls
        exact ⟨both.1,both.2.1⟩
      | _ => cases ok
    | _ => cases ok
  | _ => cases ok

theorem boxed {h i j t n}
    (ok : ArrayConcat.beginCall ops h (num n) = some (.normal (i,j),t)) :
    ∃ u : Memory, h.node i = none ∧ u.node i = some {prototype:=some numberProto} ∧
      u.extra.wrapped = some (i,num n) ∧
      ops.range.edit.allocate u i 0 = some (Completion.normal j,t) := by
  obtain ⟨u,created,allocated⟩ := ArrayConcat.begin_iff.mp ok
  have box : Assign.freshBox ArrayBorrow.proto IteratorCells.wrappers.remember h (num n) =
      some (.normal i,u) := created
  obtain ⟨id,o,desc,eq,fresh,atObject,wrapped,_⟩ := Assign.freshBox_effect box
  cases eq
  cases desc
  exact ⟨u,fresh,atObject,congrArg IteratorCells.State.wrapped wrapped,allocated⟩
end JsProof.Test262.ArrayConcatCreate
