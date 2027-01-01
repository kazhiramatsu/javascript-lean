import FlowClassSortOrder
import FlowClassRangeInterrupt

/-! Reject a known non-callable comparator before touching the receiver.
    toSorted allocates early and reads through holes, sort skips holes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.SortSchedule
open Objects
open Objects.ArraySort (Ops Request Entry Keyer)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : RangeSchedule.Methods S Q R} {ops : Ops S}

def allocate (m : RangeSchedule.Methods S Q R) (i n : Nat) (key : Keyer) :
    ArraySort.Method → Code S Q R Schedule
  | .sort => .done (.normal ⟨.sort,i,i,n,key⟩)
  | .toSorted => Coercion.transform (m.fresh n)
    (Outcome.map fun j => ⟨.toSorted,i,j,n,key⟩)

theorem allocate_iff (ok : RangeSchedule.Models sys m ops.range) (i n key method) :
    Implements sys (allocate m i n key method)
      (fun h => ArraySort.allocate ops h i n key method) := by
  cases method with
  | sort => exact Implements.done _
  | toSorted =>
    exact ObjectEffect.map (ok.fresh n) (Outcome.map fun j =>
      (⟨.toSorted,i,j,n,key⟩ : Schedule))

def prepare (m : RangeSchedule.Methods S Q R) (ops : Ops S) (r : Request) :
    Code S Q R Schedule :=
  .read fun h =>
    match ops.comparison h r.comparator with
    | none => .blocked "unsupported sort comparator"
    | some none => .done .typeError
    | some (some key) => next (IndexSearch.boxed m.edit.base r.receiver) fun i =>
      next (EditSchedule.measure m.edit i) fun len =>
        allocate m i (ArraySearch.toLength len) key r.method

theorem prepare_iff (ok : RangeSchedule.Models sys m ops.range) (r) :
    Implements sys (prepare m ops r) (fun h => ArraySort.prepare ops h r) := by
  intro h out t
  rw [prepare,Runs.read_iff]
  dsimp only [ArraySort.prepare]
  cases ops.comparison h r.comparator with
  | none => exact Implements.blocked _
  | some choice =>
    cases choice with
    | none => exact Implements.done _
    | some key =>
      exact chain (IndexSearch.boxed_iff ok.edit.base r.receiver) fun i =>
        chain (EditSchedule.measure_iff ok.edit i) fun n =>
          allocate_iff ok i (ArraySearch.toLength n) key r.method

def appendSlot (acc : List Objects.Value) : Option Objects.Value → List Objects.Value
  | none => acc
  | some value => acc ++ [value]

def advance (m : RangeSchedule.Methods S Q R) (p : Schedule) (k : Nat)
    (acc : List Objects.Value) : Code S Q R (List Objects.Value) :=
  match p.method with
  | .sort => Coercion.transform (IndexSearch.probe m.edit.base .indexOf p.source k)
    (Outcome.map (appendSlot acc))
  | .toSorted => Coercion.transform (m.edit.base.get p.source (Assign.indexKey k))
    (Outcome.map fun v => acc ++ [v])

theorem advance_iff (ok : RangeSchedule.Models sys m ops.range) (p k acc) :
    Implements sys (advance m p k acc) (fun h => ArraySort.advance ops p h k acc) := by
  intro h a t
  dsimp only [advance,ArraySort.advance]
  cases p.method with
  | sort =>
    exact ObjectEffect.map (IndexSearch.probe_iff ok.edit.base .indexOf p.source k)
      (Outcome.map (appendSlot acc))
  | toSorted =>
    exact ObjectEffect.map (ok.edit.base.get p.source (Assign.indexKey k))
      (Outcome.map fun v => acc ++ [v])

end JsProof.Flow.SortSchedule
