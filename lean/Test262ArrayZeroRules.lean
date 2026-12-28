import Test262ArrayZeroCall

/-!
Zero fuel alone proves nothing. A normal result requires a
successful preparation, a zero captured length and the genuine
map destination allocated with length zero.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayZero
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
open ArrayInherited (spawn child ctor lookup)
variable {p : Program} {i : Nat} {h : Memory} {r : Trail State} {v : V}

theorem zero_ready (over : p.receiver.direct = false)
    (ok : evaluate p i h = some r) (normal : r.result = .normal v) :
    ∃ q, ArrayCallback.prepare (ops p i) h (request p i) = some (.normal q,r.heap) ∧
      q.length = 0 ∧ r.result = q.finish q.begin := by
  have empty := zero_view over ok
  have exec := (execute_iff.mp ok).1
  cases exec with
  | typeError | thrown => cases normal
  | ready made visits =>
    cases visits with
    | done endPos => exact ⟨_,made,Nat.eq_zero_of_not_pos endPos,rfl⟩
    | stop | more => cases empty

theorem measured {q t} (over : p.receiver.direct = false) (start : p.setup = some (i,h))
    (made : ArrayCallback.prepare (ops p i) h (request p i) = some (.normal q,t)) :
    ∃ n u, convert p.receiver.width h p.receiver.width.raw = some (.normal n,u) ∧
      ArrayCallback.ready (ops p i) (request p i) i (ArraySearch.toLength n) u =
        some (.normal q,t) := by
  have box : ArraySearch.toObject (ops p i).base h (request p i).receiver =
    some (.normal i,h) := rfl
  have hit : (ops p i).base.get h i lengthKey =
    some (.normal p.receiver.width.raw,h) := get_iff.mp (hidden_length over start).2
  rw [ArrayCallback.prepare,box] at made
  dsimp only [Option.bind,Outcome.bind] at made
  rw [hit] at made
  dsimp only [Option.bind,Outcome.bind] at made
  obtain ⟨⟨status,u⟩,ran,rest⟩ := Assign.bind_some_iff.mp made
  cases status with
  | normal n => exact ⟨n,u,ran,rest⟩
  | _ => cases rest

theorem inherited_zero (map : p.method = .map) (over : p.receiver.direct = false)
    (start : p.setup = some (i,h)) (ok : evaluate p i h = some r)
    (normal : r.result = .normal v) :
    ∃ n u j, convert p.receiver.width h p.receiver.width.raw = some (.normal n,u) ∧
      ArraySearch.toLength n = 0 ∧ v = .object j ∧ u.node j = none ∧
      r.heap.node j = some (Arrays.build (some arrayProto) 0 []) ∧
      r.heap.extra.destinations = j::u.extra.destinations := by
  obtain ⟨q,ready,zero,done⟩ := zero_ready over ok normal
  obtain ⟨n,u,got,rest⟩ := measured over start ready
  have yes : (ops p i).callable u (request p i).callback = true := rfl
  have alloc : (request p i).method.allocation (ArraySearch.toLength n) =
      some (ArraySearch.toLength n) := by
    change p.method.allocation _ = _
    rw [map]; rfl
  rw [ArrayCallback.ready,ite_eq_left yes,alloc] at rest
  dsimp only at rest
  obtain ⟨⟨status,z⟩,allocated,eq⟩ := Assign.map_some rest
  cases status with
  | normal j =>
    have fresh := child_fresh over allocated
    cases eq
    change ArraySearch.toLength n = 0 at zero
    rw [zero] at fresh
    refine ⟨n,u,j,got,zero,?_,fresh⟩
    rw [normal] at done
    simp only [ArrayCallback.Loop.finish,ArrayCallback.Loop.method,request,map] at done
    exact Objects.Completion.normal.inj done
  | _ => cases eq
end JsProof.Test262.ArrayZero
