import FlowTypedTransformOrder

/-! Optional own string and symbol properties are installed in order.
All trials then start from the common projected species heap, including
trials which install no extra properties. -/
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
open TypedTransform.Projection (foo bar start middle before after)
open TypedSetStoreComposition (assertResult assert_iff)
open TypedSpeciesComposition (fire)
open TypedProjectionComposition (Write write_iff)
open GeneratorMeta (num)
open Flow.Linear.Pair (left left_then)

def put (k : Objects.Key) (v : V) :=
  assertResult (Flow.OrdinaryAccess.set fire 0 k v (.object 0) 4) (.normal true)

def install (extra : Bool) : Code TypedSpecies.Memory Unit :=
  if extra then (put foo (num 42)).bind fun _ => put bar (num 1)
  else .done ()

theorem install_iff : Trace (install q.extra) Projection.start () (before q.extra) ↔ Tagged q := by
  have first : Write Projection.start foo (num 42) middle := TypedProjectionComposition.write_iff.mpr Projection.added.2.2.1
  rw [install,Tagged]
  cases q.extra
  · exact ⟨fun _ no => (by cases no),fun _ => .refl⟩
  · rw [ite_eq_left rfl,Trace,Flow.VM.execution_iff,Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,h,ran,last⟩ _
      have same := ran.deterministic (Flow.VM.execution_iff.mp (assert_iff.mpr first))
      cases same.2
      exact ⟨first,assert_iff.mp (Flow.VM.execution_iff.mpr last)⟩
    · intro ok
      exact ⟨(),middle,Flow.VM.execution_iff.mp (assert_iff.mpr (ok rfl).1),
        Flow.VM.execution_iff.mp (assert_iff.mpr (ok rfl).2)⟩

def task (a : Snapshot) (xs : Column) (q : Trial) : Task Column :=
  (left (install q.extra)).bind fun _ => schedule q a xs

theorem task_iff :
    Flow.VM.Trace engine.expand (Flow.VM.start (task a xs q) (Projection.start,[]))
      (Flow.VM.start (.done ys) (after q.extra,t)) ↔
    TypedTransform.Tagged q ∧ TypedTransform.Order q a xs ys t := by
  rw [task,Flow.VM.execution_iff]
  change Runs engine _ _ _ _ ↔ _
  rw [left_then,← tagged_iff,← order_iff,Ran,Flow.VM.execution_iff]
  constructor
  · rintro ⟨⟨⟩,now,setup,ran⟩
    have added : Tagged q := fun _ =>
      ⟨TypedProjectionComposition.write_iff.mpr Projection.added.2.2.1,TypedProjectionComposition.write_iff.mpr Projection.added.2.2.2⟩
    have exactSetup := Flow.Linear.trace_iff.mp (install_iff.mpr added)
    cases (Prod.mk.inj (Option.some.inj (setup.symm.trans exactSetup))).2
    exact ⟨added,ran⟩
  · rintro ⟨tag,ran⟩
    exact ⟨(),_,Flow.Linear.trace_iff.mp (install_iff.mpr tag),ran⟩

end JsProof.Test262.TypedTransformComposition
