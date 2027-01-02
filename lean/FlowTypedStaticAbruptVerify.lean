import FlowTypedStaticAbruptPort
import FlowTypedStaticMapRead

/-! The exact callback trace and the last marker are independent of
the written prefix. Every admissible execution has one update and
leaves the other cells unchanged. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticAbruptComposition
open TypedStaticAbrupt
open TypedStaticValues (State Memory)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays (Element)
open Flow.Linear (Code machine effect require)
open DataViewFlow (Trace)
open TypedSequencePlans (Transfer transferred_iff)
open GeneratorMeta (V key)
open TypedArrayFactoryComposition (followed required)
open TypedCtorNewComposition (expect expect_iff)
variable {p : TypedStaticAbrupt.Program} {e : Element} {z : End State}
  {mapped : Bool} {h t : Memory} {v m : V}
open TypedStaticGate.Id (typed)
open TypedStaticMapComposition (readFields field_one)
open TypedStaticValuesComposition (Allocated allocated_iff signal_iff)
open Objects.DataViews (Encoding replay zeros)
open TypedArrayIndex (Snapshot)

def Resolved (p : TypedStaticAbrupt.Program) (m : V) :=
  let h := initial p m
  let method := p.action.source.method
  TypedIntrinsic.Read (call p) h typed (key method.name) h.nodes.length
    (.normal (.object method.id)) h

theorem resolved_iff : Resolved p m ↔ Lookup p m := TypedIntrinsic.trace_iff

def Marker (h : Memory) (v : V) := readFields h [(variableId,key "lastValue",v)]

theorem marker_iff : Marker h v ↔ ReadMarker h v := field_one

def result (p : TypedStaticAbrupt.Program) (mapped : Bool) (z : End State) : Code Unit Unit :=
  require (z.phase = .put) <| require (TypedStaticValues.Check p.batch z) <|
  require (Objects.Iteration.Indexed.read z.heap variableId (key "lastValue") =
    some p.action.expect) <|
  require (z.heap.extra.mapped = trace p mapped) <|
  require (z.heap.extra.raw = [p.action.firstValue]) <|
    expect (TypedStaticValues.signalled z true = true)

theorem result_iff : Trace (result p mapped z) () () () ↔
    Finished p mapped z ∧ TypedStaticValues.Signal z true := by
  rw [result,required,required,required,required,required,expect_iff,signal_iff]
  exact ⟨fun ⟨site,check,marker,calls,raw,caught⟩ => ⟨⟨site,check,marker,calls,raw⟩,caught⟩,
    fun ⟨⟨site,check,marker,calls,raw⟩,caught⟩ => ⟨site,check,marker,calls,raw,caught⟩⟩

def Trial (p : TypedStaticAbrupt.Program) (mapped : Bool) (m : V) (z : End State) (e : Element) :=
  Resolved p m ∧ Marker (initial p m) m ∧ Writes p mapped m z e ∧
  Trace (result p mapped z) () () () ∧ Marker z.heap p.action.expect ∧
  TypedStaticValues.Supported p.batch z.heap e ∧ Allocated p.batch z.heap e

theorem trial_iff : Trial p mapped m z e ↔ Verified p mapped m z e := by
  rw [Trial,resolved_iff,marker_iff,writes_iff,result_iff,marker_iff,allocated_iff]
  exact ⟨fun ⟨read,entry,⟨body,bytes⟩,⟨done,threw⟩,marker,ok,allocation⟩ =>
    ⟨read,entry,body,done,threw,marker,ok,allocation,bytes⟩,
    fun v => ⟨v.resolved,v.entry,⟨v.execution,v.bytes⟩,⟨v.finished,v.raised⟩,
      v.observed,v.support,v.allocated⟩⟩

theorem one_write (ok : Trial p mapped m z e) {ys log le}
    (ran : Transfer (port p) (p.context mapped) (ops p e) (initial p m)
      (TypedStaticValues.receipt p.batch e) le 3 z ys [] log) :
    log.length = 1 ∧ ∀ (pick : Encoding) j, 1 ≤ j →
      (Snapshot.mk (TypedStaticValues.receipt p.batch e) le (replay pick log)).value j =
      (Snapshot.mk (TypedStaticValues.receipt p.batch e) le zeros).value j := by
  have committed := ((transferred_iff (models p e)).mp ran).2
  have one := (trial_iff.mp ok).finished.2.2.2.2
  constructor
  · have written := committed.writes
    rw [one] at written
    cases written with
    | cons _ _ _ rest => cases rest; rfl
  · intro pick j later
    apply committed.unchanged pick j
    rw [one]
    exact later

end JsProof.Test262.TypedStaticAbruptComposition
