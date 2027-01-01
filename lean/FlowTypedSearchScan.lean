import FlowDataViewEvents
import FlowClassSearchScan
import ObjectTypedSearchRun

/-!
Use the ordinary search scan with the typed receiver's HasProperty
and Get operations. The budget equals the captured window size. The
separate probe certificates are pointwise facts and are never appended
as speculative reads after the actual scan stops.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSearchComposition
open Objects Flow.Linear
open Objects.TypedArrays.Search (Input Backing SnapshotOf Invoked Faithful Matched observe)
open ArraySearch (Method Window Offset Query Trail)
open DataViewFlow (Trace)
variable {S A : Type} {q : Query A} {r : TypedArrays.Search.Read} {h t : Heap A}
  {log : Trail A} {p : Input S} {d : Backing S A} {s u : S} {i : Option Nat}


def methods (ops : ArraySearch.Ops A) : Flow.IndexSearch.Methods A Empty Empty where
  box v := Flow.ObjectEffect.lift fun h => ops.box h v
  get i k := Flow.ObjectEffect.lift fun h => ops.get h i k
  has i k := Flow.ObjectEffect.lift fun h => ops.has h i k
  convert v := Flow.ObjectEffect.lift fun h => ops.convert h v

theorem models (ops : ArraySearch.Ops A) :
    Flow.IndexSearch.Models machine (methods ops) ops :=
  ⟨fun _ => Flow.ObjectEffect.atomic _,fun _ _ => Flow.ObjectEffect.atomic _,
    fun _ _ => Flow.ObjectEffect.atomic _,fun _ => Flow.ObjectEffect.atomic _⟩

def point (q : Query A) (j : Nat) :=
  Flow.IndexSearch.probe (methods q.ops) q.method q.receiver (q.window.index j)

def Probes (q : Query A) (h : Heap A) (r : TypedArrays.Search.Read) : Prop :=
  ∀ j, j < q.window.count → Trace (point q j) h (.normal (observe q.method r (q.window.index j))) h

theorem probes_iff : Probes q h r ↔ SnapshotOf q h r := by
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  exact Flow.Effect.Implements.trace (Flow.IndexSearch.probe_iff (models q.ops)
    q.method q.receiver (q.window.index j))

def scan (q : Query A) := Flow.IndexSearch.scan (methods q.ops) q 0 q.window.count

theorem scan_iff :
    Trace (scan q) h log t ↔ ArraySearch.Visits q h 0 log ∧ log.heap = t := by
  rw [Trace,scan,Flow.Effect.Implements.trace
    (Flow.IndexSearch.scan_iff q (models q.ops) 0 q.window.count)]
  constructor
  · intro ok
    obtain ⟨tr,ran,eq⟩ := Assign.map_some ok
    cases eq
    exact ⟨(ArraySearch.scan_iff.mp ran).1,rfl⟩
  · rintro ⟨visited,rfl⟩
    rw [(ArraySearch.scan_iff (fuel := q.window.count)).mpr ⟨visited,visited.bound⟩]
    rfl

def Searched (q : Query A) (h : Heap A) (r : TypedArrays.Search.Read) (i : Option Nat) :=
  Probes q h r ∧ ∃ log, Trace (scan q) h log h ∧ log.result = .normal i

theorem searched_iff : Searched q h r i ↔ Matched q h r i := by
  constructor
  · rintro ⟨ps,log,ran,result⟩
    obtain ⟨steps,heap⟩ := scan_iff.mp ran
    exact ⟨probes_iff.mp ps,log,steps,result,heap⟩
  · rintro ⟨stable,log,steps,result,heap⟩
    exact ⟨probes_iff.mpr stable,log,scan_iff.mpr ⟨steps,heap⟩,result⟩

end JsProof.Test262.TypedSearchComposition
