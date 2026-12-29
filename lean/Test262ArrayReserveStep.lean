import Test262ArrayReserveMachine
import Test262ArrayReserveSizes

/-!
The reported exception alone is insufficient. Check the complete sequence
through the guard or creation, counters and fresh error identity. Work on
all earlier heap effects is retained. Event logs are stored in reverse.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayReserve
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish nat)
open Assignments (ascii)
open Assign (lengthKey)
open ArraySearch (truncate toLength limit)
open ArraySpecies (ctorKey speciesKey)
open Reservation (Fault)
set_option exponentiation.threshold 4096

def Method.requested (m : Method) (n : Nat) :=
  match m with
  | .toSpliced true => n+1
  | _ => n

def prefixReads : Receiver → List Event
  | .proxy => [.trap,.length]
  | .accessor => [.getter,.length]
  | _ => [.length]

def actual (bad : Bool) (initial : Memory) : Fault :=
  if bad then .type else .thrown (.object initial.nodes.length)

def boundary (f : Receiver) (call : Call) (n : Number) : Prop :=
  if call.typeError then
    call.method = .toSpliced true ∧ measured n = limit
  else
    Arrays.maxLength < call.method.requested (measured n) ∧
      call.method.requested (measured n) ≤ limit ∧
      (call.method = .replace → 0 < measured n) ∧
      (f = .proxy → call.method = .map ∨ call.method = .slice ∨ call.method = .splice)

instance (f : Receiver) (call : Call) (n : Number) : Decidable (boundary f call n) := by
  unfold boundary
  split <;> exact inferInstance

def expected (f : Receiver) (call : Call) (n : Number) : List Event :=
  if call.typeError then prefixReads f
  else
    let size := call.method.requested (measured n)
    if f = .proxy then [.construct size,.species,.constructor,.trap,.length]
    else .fresh size :: prefixReads f

def freshRange (call : Call) (h t : Memory) :=
  if call.typeError then true
  else (t.node h.nodes.length).any fun o => decide (o.prototype = some rangeProto)

def step (n : Number) (call : Call) (h : Memory) : Option Memory := do
  let (bad,t) ← Reservation.early hooks h (request call.method)
  guard (decide (bad = actual call.typeError h))
  guard (decide (boundary h.extra.form call n))
  guard (freshRange call h t)
  guard (decide (t.extra.log = expected h.extra.form call n ++ h.extra.log))
  guard (decide (t.extra.counts = h.extra.counts))
  return t

def Performed (n : Number) (call : Call) (h t : Memory) :=
  let e := actual call.typeError h
  Reservation.Runs hooks h (e.as,t) (request call.method) ∧
  (∀ fuel, Reservation.invoke hooks h fuel (request call.method) = some (e.as,t)) ∧
  boundary h.extra.form call n ∧ freshRange call h t = true ∧
  t.extra.log = expected h.extra.form call n ++ h.extra.log ∧ t.extra.counts = h.extra.counts

theorem performed {n : Number} {call : Call} {h t : Memory} (ok : step n call h = some t) :
    Performed n call h t := by
  obtain ⟨⟨bad,u⟩,early,rest⟩ := unpack ok
  obtain ⟨_,fault,rest⟩ := unpack rest
  obtain ⟨_,whereAt,rest⟩ := unpack rest
  obtain ⟨_,freshly,rest⟩ := unpack rest
  obtain ⟨_,events,rest⟩ := unpack rest
  obtain ⟨_,counts,last⟩ := unpack rest
  cases last
  have same : bad = actual call.typeError h := of_decide_eq_true (guarded fault)
  subst bad
  exact ⟨Reservation.runs early,Reservation.every_budget early,
    of_decide_eq_true (guarded whereAt),guarded freshly,
    of_decide_eq_true (guarded events),of_decide_eq_true (guarded counts)⟩

theorem Performed.type_boundary {n : Number} {call : Call} {h t : Memory}
    (ran : Performed n call h t) (ty : call.typeError = true) :
    call.method = .toSpliced true ∧ measured n = limit ∧
    t.extra.log = prefixReads h.extra.form ++ h.extra.log := by
  obtain ⟨_,_,size,_,log,_⟩ := ran
  rw [boundary,ite_eq_left ty] at size
  rw [expected,ite_eq_left ty] at log
  exact ⟨size.1,size.2,log⟩

theorem Performed.range_boundary {n : Number} {call : Call} {h t : Memory}
    (ran : Performed n call h t) (ra : call.typeError = false) :
    Arrays.maxLength < call.method.requested (measured n) ∧
    call.method.requested (measured n) ≤ limit ∧
    (call.method = .replace → 0 < measured n) ∧
    (∃ o, t.node h.nodes.length = some o ∧ o.prototype = some rangeProto) := by
  obtain ⟨_,_,size,freshly,_,_⟩ := ran
  rw [boundary,ra,ite_eq_right Bool.false_ne_true] at size
  rw [freshRange,ra,ite_eq_right Bool.false_ne_true] at freshly
  refine ⟨size.1,size.2.1,size.2.2.1,?_⟩
  cases found : t.node h.nodes.length with
  | none => rw [found] at freshly;cases freshly
  | some o =>
    rw [found] at freshly
    exact ⟨o,rfl,of_decide_eq_true freshly⟩
end JsProof.Test262.ArrayReserve
