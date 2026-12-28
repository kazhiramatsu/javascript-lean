import Test262TemporalFieldOrderFailure

/-!
The program is accepted only when all field conversions succeed,
all required options are fetched in order and a distinct late check
raises RangeError. The string labels are compared last and play no
role in selecting the failing operation.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldOrder
open Objects Objects.Temporal
open Objects.Temporal.Observed
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open Objects.Temporal.Options (Field Step Group Measure ascii)
open Values (Number Text)

open Objects.Temporal.FieldOrder
open TemporalObserved (agrees agrees_iff)

def observation (p : Program) : Bool :=
  match collect p.bag (settings p.site.family) with
  | none => false
  | some ev => (failure p).isSome && agrees (ev.map Event.label) p.expected

def check (p : Program) : Bool :=
  p.site.target.admitted && p.origin.ok &&
    decide (p.labels.length ≤ Arrays.maxLength) &&
    TemporalTypes.admissible (permitted p) p.argument &&
    scan p.argument p.order && required p && observation p

structure Checked (p : Program) : Prop where
  listed : p.site.target.Listed
  ready : p.origin.ok = true
  size : p.labels.length ≤ Arrays.maxLength
  only : TemporalTypes.admissible (permitted p) p.argument = true
  fields : scan p.argument p.order = true
  complete : required p = true
  trace : ∃ events cause, Validated p.bag (settings p.site.family) events ∧
    Invalid p cause ∧ events.map Event.label = p.expected

variable {p : Program}

theorem checked (h : check p = true) : Checked p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨admitted,ready⟩,size⟩,only⟩,scan⟩,complete⟩,logged⟩ := h
  refine ⟨TemporalBuiltin.listed admitted,ready,size,only,scan,complete,?_⟩
  unfold observation at logged
  split at logged
  · cases logged
  · rename_i ev h
    rw [Bool.and_eq_true] at logged
    cases eq : failure p with
    | none => rw [eq] at logged; cases logged.1
    | some reason =>
      exact ⟨ev,reason,validated_iff.mp h,invalid_iff.mp eq,agrees_iff.mp logged.2⟩

theorem Checked.order (ok : Checked p) {events : List Event}
    (actual : Validated p.bag (settings p.site.family) events) :
    events.map Event.label = p.expected := by
  obtain ⟨_,_,got,_,matchLog⟩ := ok.trace
  rw [actual.unique got,matchLog]

end JsProof.Test262.TemporalFieldOrder
