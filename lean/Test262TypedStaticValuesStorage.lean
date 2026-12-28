import Test262TypedStaticValuesSimulation
import Test262TypedSearchSnapshot

/-!
Connecting a write-only fresh target to its bytes. Each successful
append is an in-bounds integer index with the checked primitive
conversion. A selected type must validate every indexed key. The
observed values are independent of implementation-specific NaN bits.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticValues
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Context Input Frame Phase End Ops Runs run)
open TypedArrays.Species (number)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)


open TypedStaticGate (Method)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Encoding Update)
open TypedArraySetup (Request)

open Iteration.Indexed (Cursor)
open TypedStaticGate (iteratorKey ordinary errorObject intrinsic concrete)
open TypedColumn (normalize image)
open TypedArrays.Static (Compatible)


def flags : Features := ⟨false,false,false⟩

def Supported (b : Batch) (h : Memory) (e : Element) :=
  h.extra.made = true ∧ b.input.size ≤ 10 ∧ TypedArrayWrite.isBig e = b.g.big

def allocated (b : Batch) (h : Memory) (e : Element) :=
  let layout := layout b e
  let cap := (q b).capacity e
  TypedArraySetup.Built (q b) e .passthrough ∧
  TypedArrays.validate ((ops b e).slots h) ((ops b e).load h) target = .normal (receipt b e) ∧
  TypedCtorNew.Access layout cap .length (number b.input.size) ∧
  ∀ le, TypedArrayIndex.Filled (receipt b e) le 0
    (List.replicate b.input.size (TypedSpeciesDestination.zero e)) DataViews.zeros DataViews.zeros

variable {b : Batch} {h t : Memory} {e : Element} {k id : Nat} {v : V}

theorem Supported.bound (ok : Supported b h e) : b.input.size ≤ 4096 :=
  Nat.le_trans ok.2.1 (by decide)

theorem Supported.allocated (ok : Supported b h e) : allocated b h e := by
  have access := (TypedCtorNew.lengths (layout b e) ((q b).capacity e)).1
  change TypedCtorNew.Access _ _ .length (number ((receipt b e).length.getD 0)) at access
  rw [extent e ok.bound] at access
  exact ⟨TypedArraySetup.built (flags:=flags) (size e ok.bound) (.head _),
    present ok.bound ok.1 e,access,fun le => TypedSpeciesDestination.zero_filled _ le 0 _⟩

theorem write_advanced (ok : Supported b h e)
    (ran : write b.g.big b.input.size h id k v = some (.normal (),t)) :
    id = targetId ∧ k = h.extra.raw.length ∧
    TypedArrayIndex.Classified (Assign.indexKey k) (.numeric (.ofNat k)) ∧
    TypedArrayIndex.Valid (receipt b e) (.ofNat k) k ∧
    ∃ x y, v = .primitive x ∧
      TypedArrayWrite.scalar (TypedArrayWrite.isBig e) x = some (.normal y) ∧
      t.extra.raw = h.extra.raw ++ [x] := by
  unfold write at ran
  obtain ⟨_,guarded,step⟩ := Assign.bind_some_iff.mp ran
  unfold guard at guarded
  split at guarded
  case isFalse => cases guarded
  rename_i check
  obtain ⟨_,rfl,same,small⟩ := check
  have key := TypedSearch.key_proof (Nat.lt_of_lt_of_le small ok.2.1)
  refine ⟨rfl,same,key.canonical,key.valid _ _ (extent e ok.bound) small,?_⟩
  cases v with
  | primitive x =>
    obtain ⟨status,scalar,next⟩ := Assign.bind_some_iff.mp step
    cases status with
    | normal y =>
      cases next
      rw [ok.2.2]
      exact ⟨x,y,rfl,scalar,rfl⟩
    | _ => cases next
  | _ => cases step

def Views (b : Batch) (h : Memory) (e : Element) (xs : Column) :=
  ∀ le, ∃ log : History,
    TypedColumn.Built false h.extra.raw xs e .passthrough le log ∧
    Admits Update.word log ∧
    ∀ pick : Encoding, Admits pick log →
      let a := image false h.extra.raw e .passthrough le pick log
      a.record = receipt b e ∧ TypedCtorNew.Projected e a ∧ TypedCtorNew.Contents a xs ∧
      ∀ i x, atIndex xs i = some x → ∀ call : Calls Unit, ∀ heap : Heap Unit, ∀ fuel : Nat,
        TypedArrayIndex.fetch call a heap (Assign.indexKey i) target fuel =
          some (.normal (.primitive x),heap)

def valid (raw xs : Column) (e : Element) :=
  TypedColumn.ready false raw e && decide (normalize e raw = some xs)

theorem views {xs : Column} (ok : Supported b h e)
    (count : h.extra.raw.length = b.input.size) (checked : valid h.extra.raw xs e = true) :
    Views b h e xs := by
  rw [valid,Bool.and_eq_true,decide_eq_true_eq] at checked
  intro le
  obtain ⟨log,writes⟩ := TypedColumn.built checked.1 checked.2 (flags:=flags)
    (fun _ => rfl) (.head _) le
  refine ⟨log,writes,writes.admits,fun pick allowed => ?_⟩
  let a := image false h.extra.raw e .passthrough le pick log
  have record : a.record = receipt b e := by
    change ((Request.direct h.extra.raw.length).layout e .passthrough).record
      (.live ((Request.direct h.extra.raw.length).capacity e)) = _
    rw [count];rfl
  have len := writes.sizeOf pick
  refine ⟨record,TypedCtorNew.projected _ _ rfl,
    ⟨len,fun _ _ hit => writes.read allowed hit⟩,?_⟩
  intro i x atI call heap fuel
  have inside := TypedArrayIndex.in_range.mp ⟨x,atI⟩
  have width := writes.normalized.length.trans count
  have key := TypedSearch.key_proof
    (Nat.lt_of_lt_of_le inside (Nat.le_trans (Nat.le_of_eq width) ok.2.1))
  have index := key.valid a.record xs.length len inside
  have data := (TypedArrayIndex.present key.canonical index heap fuel).2.2
  rw [data,writes.read allowed atI]
end JsProof.Test262.TypedStaticValues
