import Test262AsyncIteratorConstructTarget

/-!
Ordinary construction does not make the result an Array exotic.
A configurable read-only own element admits the full fresh property
descriptor. An unconfigurable writable element does not. Length is
assigned through Set regardless of configurability.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorConstruct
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
open Assignment.Closing (returnKey)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (Constructor Case allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach establish)
open AsyncIteratorCopy (Item request asyncKey Cell Entries Route)

variable {h : Memory} {i k n seed parent : Nat} {o a : Object} {v : V}

theorem preserves_length (ok : fill seed o n = some a) :
    a.own lengthKey = o.own lengthKey := by
  induction n generalizing a with
  | zero => cases ok;rfl
  | succ n ih =>
    obtain ⟨before,prev,ok⟩ := unpack ok
    obtain ⟨_,small,ok⟩ := unpack ok
    have ne := Arrays.indexKey_not_length (i:=n) (of_decide_eq_true (guarded small))
    have frame := (Properties.define_iff.mp ok).frame.2.2 lengthKey ne.symm
    exact frame.trans (ih prev)

theorem configurable (old : o.own (indexKey k) = some (modifiable seed)) :
    Properties.Applied o (indexKey k) (.full (.fresh v)) (o.put (indexKey k) (.fresh v)) := by
  apply Properties.define_iff.mp
  unfold Properties.define
  rw [old]
  change some (Properties.install _ _ (.fresh v)) = _
  unfold Properties.install
  rw [old]
  have ne : some (modifiable seed) ≠ some (.fresh v) := by intro e;cases e
  rw [ite_eq_right ne]

theorem replaced (present : h.node i = some o)
    (old : o.own (indexKey k) = some (modifiable seed)) :
    ArrayFrom.ordinaryDefine h i k v =
      some (.normal (),h.setNode i (o.put (indexKey k) (.fresh v))) := by
  unfold ArrayFrom.ordinaryDefine
  refine repack present ?_
  rw [Properties.define_iff.mpr (configurable (v:=v) old)];rfl

theorem denied (present : h.node i = some o)
    (old : o.own (indexKey k) = some (locked seed)) :
    ArrayFrom.ordinaryDefine h i k v = some (.typeError,h) := by
  refine ArrayFrom.unavailable present (Properties.rejected_iff.mp ?_)
  unfold Properties.define
  rw [old];rfl

theorem readonly_length
    (found : Search h i lengthKey h.nodes.length (some ⟨parent,modifiable seed⟩)) :
    (Builder.readonly seed).finish h i n = some (.typeError,h) := by
  have put : Set (invoke i) h i lengthKey (ArrayFrom.index n) (.object i)
      h.nodes.length (.normal false,h) := ⟨_,found,.readonly⟩
  change ArrayFrom.ordinaryLength (IteratorCells.hooks (invoke i)) h i n = _
  unfold ArrayFrom.ordinaryLength strictSet
  change (Option.map _ (set (invoke i) h i lengthKey _ (.object i) _ ) >>= _) = _
  rw [set_iff.mp put];rfl

theorem thrown_setter (h : Memory) (i n : Nat) :
    invoke i setter (.object i) [ArrayFrom.index n] h = IteratorCells.thrown h := by
  unfold invoke;rw [ite_eq_left ⟨rfl,rfl,rfl⟩]

theorem setter_length
    (found : Search h i lengthKey h.nodes.length (some ⟨parent,poison⟩)) :
    Builder.setter.finish h i n =
      some (.throwValue (.object h.nodes.length),(IteratorCells.thrown h).2) := by
  have put : Set (invoke i) h i lengthKey (ArrayFrom.index n) (.object i)
      h.nodes.length (Outcome.map (fun _ => true)
        (invoke i setter (.object i) [ArrayFrom.index n] h)) := ⟨_,found,.setter⟩
  change ArrayFrom.ordinaryLength (IteratorCells.hooks (invoke i)) h i n = _
  unfold ArrayFrom.ordinaryLength strictSet
  change (Option.map _ (set (invoke i) h i lengthKey _ (.object i) _ ) >>= _) = _
  rw [set_iff.mp put,thrown_setter];rfl
end JsProof.Test262.AsyncIteratorConstruct
