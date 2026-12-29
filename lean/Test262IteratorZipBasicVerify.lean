import Test262IteratorZipBasicLayout

/-!
Relate successful helper assertions to actual writes, reads and
deletes. Every packed element is below the original length, so the
array [[DefineOwnProperty]] override permits both writes without
changing length. Rows are retained before result-property probes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipBasic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open Iteration.Zip (Mode atColumn)
open Iteration.Zip.Dense (Column Verdict)
open IteratorZipRows (Memory ProbedAll)

theorem array_write {n} {o : Object} {k v} (data : o.own k = some (.fresh v))
    (low : Arrays.eligible n k = false) (trial : V) :
    Arrays.Element o n true k {value := some trial} (o.put k (.fresh trial)) := by
  refine ⟨.fresh trial,?_,.inl ⟨low,rfl⟩⟩
  rw [data]
  exact Properties.validate_iff.mp rfl

theorem array_restore {n} {o : Object} {k v} (data : o.own k = some (.fresh v))
    (low : Arrays.eligible n k = false) (trial : V) :
    let changed := o.put k (.fresh trial)
    Arrays.Element o n true k {value := some trial} changed ∧
    Arrays.Element changed n true k {value := some v} (changed.put k (.fresh v)) :=
  ⟨array_write data low trial,array_write (Object.own_put _ _ _) low v⟩

theorem slot_at {n o pairs} (available : slots n o pairs)
    {p} (member : p ∈ pairs) :
    ∃ s, p.1 = .string s ∧ o.own p.1 = some (.fresh p.2) ∧ Arrays.eligible n p.1 = false := by
  induction pairs with
  | nil => cases member
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    cases k with
    | symbol => cases available
    | string s =>
      cases member with
      | head => exact ⟨s,rfl,available.1,available.2.1⟩
      | tail _ mem => exact ih available.2.2 mem

theorem valid {pairs : Cells} {n obj} (distinct : (pairs.map Prod.fst).Nodup)
    (available : slots n obj pairs) (eligible : ∀ v ∈ pairs.map Prod.snd, Checkable v) :
    ValidCells pairs obj := by
  refine ⟨distinct,?_⟩
  intro pair mem
  obtain ⟨s,key,field,_⟩ := slot_at available mem
  refine ⟨s,key,eligible _ ?_,field⟩
  clear available distinct eligible field
  induction mem with
  | head _ => exact .head _
  | tail _ _ ih => exact .tail _ ih

def Pairs (v : V) (done : Bool) : Cells :=
  [(IteratorResult.valueKey,v),(IteratorResult.doneKey,flag done)]

theorem pair_valid {v : V} (ok : Checkable v) (done : Bool) :
    ValidCells (Pairs v done) (IteratorResult.object 0 v done) := by
  apply valid (n := 0)
  · change [IteratorResult.valueKey,IteratorResult.doneKey].Nodup
    decide
  · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  · intro v mem
    cases mem with
    | head => exact ok
    | tail _ mem =>
      cases mem with
      | head => exact (non_string 0 done).2.1
      | tail _ mem => cases mem

def CheckedPair (v : V) (done : Bool) : Prop :=
  let obj := IteratorResult.object 0 v done
  obj.extensible = true ∧ obj.prototype = some 0 ∧
    obj.ownKeys = [IteratorResult.valueKey,IteratorResult.doneKey] ∧
    ∀ h : Memory, let pair := IteratorResult.create h 0 v done
      IteratorResult.Created h 0 v done pair.1 pair.2 ∧
      ∃ t, ProbedAll pair.1 (Pairs v done) pair.2 t

theorem pair_checked {v : V} (ok : Checkable v) (done : Bool) :
    CheckedPair v done := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro h
  have made := IteratorResult.created h 0 v done
  exact ⟨made,probes made.2.1 (pair_valid ok done)⟩

def Probed (keyed : Bool) (vs : List V) : Prop :=
  ∀ (h : Memory) i, h.node i = some (shape keyed vs) →
    ∃ t, ProbedAll i (fields keyed vs) h t

theorem Layout.probed {keyed vs} (ok : Layout keyed vs) (safe : ∀ v ∈ vs, Checkable v) :
    Probed keyed vs := by
  intro h i hit
  exact probes hit (valid ok.distinct ok.contents (by rw [ok.values]; exact safe))

end JsProof.Test262.IteratorZipBasic
