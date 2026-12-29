import Test262BufferMoveHeap

/-!
All dense output positions have a SameValue observation for each valid byte order.
The transfer result records both source and destination slots, with precise lengths
and the original source maximum retained even when transferToFixedLength drops it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferMove
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Objects.Buffers.Move


open BufferSlots (query Observes query_iff)

def byteMatch (x : HeapImage) (i : Nat) (expected : Datum) :=
  match peek 2 x.after true i with
  | .primitive d => Harness.same d expected
  | _ => false

theorem byteMatch_iff {x i expected} :
    byteMatch x i expected = true ↔
      ∀ le, peek 2 x.after le i = .primitive expected := by
  have same (le : Bool) : peek 2 x.after le i = peek 2 x.after true i := by
    rw [peek,peek,lane_read,lane_read]
  constructor
  · intro ok le
    rw [same]
    unfold byteMatch at ok
    cases v : peek 2 x.after true i with
    | primitive d =>
      rw [v] at ok
      exact congrArg Objects.Value.primitive ((Harness.same_iff _ _).mp ok)
    | _ => rw [v] at ok; cases ok
  · intro ok
    rw [byteMatch,ok true]
    exact (Harness.same_iff _ _).mpr rfl

def readBytes (x : HeapImage) : Nat → List Datum → Bool
  | _,[] => true
  | i,d::ds => byteMatch x i d && readBytes x (i+1) ds

inductive Seen (x : HeapImage) : Nat → List Datum → Prop
  | nil : Seen x i []
  | cons : (∀ le, peek 2 x.after le i = .primitive d) → Seen x (i+1) ds →
      Seen x i (d::ds)

theorem readBytes_iff {x i ds} : readBytes x i ds = true ↔ Seen x i ds := by
  induction ds generalizing i with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons d ds ih =>
    rw [readBytes,Bool.and_eq_true,byteMatch_iff,ih]
    constructor
    · rintro ⟨v,vs⟩; exact .cons v vs
    · intro ok; cases ok with | cons v vs => exact ⟨v,vs⟩

theorem Seen.at_offset {x i ds j d} (ok : Seen x i ds) (item : entry ds j = some d)
    (le : Bool) : peek 2 x.after le (i+j) = .primitive d := by
  induction ok generalizing j with
  | nil => change none = some d at item; cases item
  | cons here _ ih =>
    cases j with
    | zero =>
      have eq := Option.some.inj item
      rw [← eq]
      exact here le
    | succ j =>
      rw [Nat.add_succ,← Nat.succ_add]
      exact ih (j := j) item

/-- The selected slice call has no arguments. The branch at the detached
check throws before species selection, construction or copying. -/
def sliceDenied : Buffers.Slots → Bool
  | .detached _ => true
  | _ => false

def checks (p : Program) (x : HeapImage) :=
  query (.byteLength false) x.result.source (some p.sourceLength) &&
  (sliceDenied x.result.source &&
  (query .resizable x.result.dest p.resizable &&
  (query (.byteLength false) x.result.dest (some p.destLength) &&
  (query (.maxByteLength false) x.result.dest p.maximum &&
  (decide (x.target.length = some p.expected.length) && readBytes x 0 p.expected)))))

structure Checked (p : Program) (x : HeapImage) : Prop where
  original : Observes (.byteLength false) x.result.source (some p.sourceLength)
  refused : ∃ m, x.result.source = .detached m
  resizable : Observes .resizable x.result.dest p.resizable
  length : Observes (.byteLength false) x.result.dest (some p.destLength)
  maximum : Observes (.maxByteLength false) x.result.dest p.maximum
  complete : x.target.length = some p.expected.length
  seen : Seen x 0 p.expected

theorem sliceDenied_iff {b} : sliceDenied b = true ↔ ∃ m, b = .detached m := by
  constructor
  · cases b with
    | detached m => intro _; exact ⟨m,rfl⟩
    | _ => intro h; cases h
  · rintro ⟨m,rfl⟩; rfl

theorem checks_iff {p x} : checks p x = true ↔ Checked p x := by
  simp only [checks,Bool.and_eq_true,query_iff,sliceDenied_iff,decide_eq_true_eq,readBytes_iff]
  constructor
  · rintro ⟨a,b,c,d,e,f,g⟩; exact ⟨a,b,c,d,e,f,g⟩
  · rintro ⟨a,b,c,d,e,f,g⟩; exact ⟨a,b,c,d,e,f,g⟩

def run (_strict : Bool) (p : Program) : Option Move.Result :=
  match prepare p with
  | none => none
  | some x => if checks p x then some x.result else none

def Runs (_strict : Bool) (p : Program) (result : Move.Result) : Prop :=
  ∃ x, Formed p x ∧ Checked p x ∧ x.result = result

theorem run_iff {strict p r} : run strict p = some r ↔ Runs strict p r := by
  constructor
  · intro ok
    rw [run] at ok
    split at ok
    · cases ok
    next x hit =>
      split at ok
      next checked => exact ⟨x,prepare_iff.mp hit,checks_iff.mp checked,Option.some.inj ok⟩
      · cases ok
  · rintro ⟨x,h,c,rfl⟩
    simp only [run,prepare_iff.mpr h,checks_iff.mpr c,ite_true]

theorem Runs.extent {strict p r} (ok : Runs strict p r) :
    r.source = .detached p.limit ∧ r.dest = .array (p.length.getD p.size)
      (p.method.keep p.limit) ∧ p.expected.length = p.length.getD p.size := by
  obtain ⟨x,setup,checked,rfl⟩ := ok
  have view := checked.complete
  rw [HeapImage.target,live_length] at view
  have len := setup.sizes.2.1
  have cap := setup.sizes.2.2.1
  obtain ⟨m,gone⟩ := checked.refused
  have limit := setup.transfer.detached.2.1
  rw [gone,cap] at limit
  change m = p.limit at limit
  rw [gone,limit,setup.transfer.destination.1,len,cap]
  exact ⟨rfl,rfl,(Option.some.inj view).symm.trans setup.sizes.2.2.2.2.1⟩

end JsProof.Test262.BufferMove
