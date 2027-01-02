import FlowTypedTransformMap
import FlowTypedTransformFilter
import FlowTypedTransformSpecies
import FlowLinearPair

/-! Schedule species selection and typed callbacks on a shared pair of
stores. Map allocates at the original length before visiting any cell.
Filter sizes the target from the retained column after all predicates. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTransformComposition
open TypedTransform
open GeneratorMeta (V flag)
open Values (Datum)
open TypedArrayStates (Layout target targetId callbackId)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes History)
open ByteConversions (Column)
open TypedSpeciesDefault (fresh)
open Flow.Linear (Code effect require require_iff ask ask_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {q : Trial} {b : TypedTransform.Body} {xs ys : Column}
  {e : Element} {le : Bool} {f : Factory} {mem : Bytes} {l : Layout} {n : Nat}
  {a : Snapshot} {x y : Datum} {v : V} {i : Nat} {s t : Objects.DataViews.History} {w : Witness}
  {mapped : Bool} {area : Area} {p : TypedTransform.Program}
open TypedTransform.Projection (before after Creates)
open Flow.Linear.Pair (Combined expand left right left_then right_then right_iff)
open TypedColumnPlans (writes writes_iff)
open TypedSetStoreComposition (assertResult assert_iff)
abbrev Journal := Objects.DataViews.History
abbrev Task := Combined TypedSpecies.Memory Journal Empty Empty
abbrev engine := Flow.plain (expand (S:=TypedSpecies.Memory) (W:=Journal) Flow.Linear.expansion)

def mapFirst (q : Trial) (a : Snapshot) (xs : Column) : Task Column :=
  (left (produce a.record xs.length)).bind fun _ =>
    right (map a q.body (fresh a.record.view.element xs.length) 0 xs)

def collect (a : Snapshot) (b : TypedTransform.Body) (xs : Column) : Code Journal Column :=
  ask (filter a b 0 xs) fun ys => .done ys

theorem collected : Trace (collect a b xs) s ys t ↔ Filtered a b 0 xs ys ∧ s = t := by
  rw [collect,Trace,Flow.VM.execution_iff,ask_iff]
  constructor
  · rintro ⟨_,ran,done⟩
    cases done
    exact ⟨filter_iff.mp ran,rfl⟩
  · rintro ⟨ran,rfl⟩
    exact ⟨_,filter_iff.mpr ran,.done⟩

def filterFirst (q : Trial) (a : Snapshot) (xs : Column) : Task Column :=
  (right (collect a q.body xs)).bind fun kept =>
    (left (produce a.record kept.length)).bind fun _ =>
      (right (assertResult (writes (fresh a.record.view.element kept.length)
        a.little 0 kept) kept)).bind fun _ => .done kept

def schedule (q : Trial) (a : Snapshot) (xs : Column) :=
  if q.mapped then mapFirst q a xs else filterFirst q a xs

def Ran (q : Trial) (a : Snapshot) (xs ys : Column) (t : Journal) :=
  Flow.VM.Trace engine.expand (Flow.VM.start (schedule q a xs) (before q.extra,[]))
    (Flow.VM.start (.done ys) (after q.extra,t))

theorem same_size (steps : Mapped a b w i xs ys s t) : ys.length = xs.length := by
  induction steps with
  | done => rfl
  | next _ _ _ ih => exact congrArg Nat.succ ih

theorem order_iff : Ran q a xs ys t ↔ TypedTransform.Order q a xs ys t := by
  rw [Ran,Flow.VM.execution_iff,schedule]
  constructor
  · intro run
    cases how : q.mapped <;> rw [how] at run
    · obtain ⟨kept,u,scan,later⟩ := right_then.mp run
      obtain ⟨⟨⟩,h,create,rest⟩ := left_then.mp later
      obtain ⟨⟨⟩,post,stored,last⟩ := right_then.mp rest
      obtain ⟨ok,same⟩ := collected.mp (Flow.VM.execution_iff.mpr scan)
      cases last
      cases same
      exact .filter how ok (produce_iff.mp (Flow.Linear.trace_iff.mpr create))
        (writes_iff.mp (assert_iff.mp (Flow.VM.execution_iff.mpr stored)))
    · obtain ⟨⟨⟩,h,create,rest⟩ := left_then.mp run
      obtain ⟨scan,rfl⟩ := right_iff.mp rest
      have walked := map_iff.mp (Flow.VM.execution_iff.mpr scan)
      have size := same_size walked
      refine .map how size (produce_iff.mp (Flow.Linear.trace_iff.mpr create)) ?_
      rw [size]; exact walked
  · intro old
    cases old with
    | map how size create steps =>
      rw [how,ite_eq_left rfl,mapFirst]
      rw [size] at steps
      exact left_then.mpr ⟨(),_,Flow.Linear.trace_iff.mp (produce_iff.mpr create),
        right_iff.mpr ⟨Flow.VM.execution_iff.mp (map_iff.mpr steps),rfl⟩⟩
    | filter how steps create store =>
      rw [how,ite_eq_right Bool.false_ne_true,filterFirst]
      exact right_then.mpr ⟨_,_,Flow.VM.execution_iff.mp (collected.mpr ⟨steps,rfl⟩),
        left_then.mpr ⟨(),_,Flow.Linear.trace_iff.mp (produce_iff.mpr create),
          right_then.mpr ⟨(),_,Flow.VM.execution_iff.mp
            (assert_iff.mpr (writes_iff.mpr store)),.done⟩⟩⟩

end JsProof.Test262.TypedTransformComposition
