import Test262TemporalAnchorRequiredRead

/-!
Each rejected call allocates its own options and RangeError. Keep the initialized receiver across the entire sequence with the same constructor, prototype and error intrinsics.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAnchorRequired
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalRelativeReject (Action Method)
open TemporalRelativeCalendar (Scope)
open TemporalRelativeType (point duration Context)
open TemporalRound (Held)
open TemporalPrecision (Pristine Bag Seen)
open AnchorRequired (Form Failure)
open GeneratorMeta (V key ascii)
open Options (Measure)
variable {S : Type} {w t z : World S} {i j fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {strict : Bool} {d : Duration} {x : Text} {q : AnchorRequired.Input}

/-- Only the method component selects intrinsics in Scope.
    Each option instead comes from the corresponding parsed request. -/
def realmKey : Action := ⟨.round,[],.string⟩

structure Attempt (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (d : Duration) (i : ObjectId) (q : Request) (w z : World S) : Prop where
  listed : Method.round.site.target.Listed
  saved : Held r w (point d) i
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn Method.round.site.target
  callable : r.calls r.fn = true
  lookup : TemporalRelativeReject.ReadMethod r .round i w
  caught : ∃ j t u, Argument r fn d i q w j t ∧ t.internal i = some (.duration d) ∧
    Walk t j q ∧ Failure d q u ∧ TemporalTypes.Caught r e t z .range

theorem attempt (strict : Bool) (h : Context r e fn realmKey d i w)
    (ok : AnchorRequired.reject d q = true) :
    ∃ z, Attempt strict r e fn d i q w z ∧ w.extendsHeap z := by
  have home := h.scope.initial.home
  obtain ⟨u,bad⟩ := (AnchorRequired.exact_guard d q).mp ok
  obtain ⟨j,t,entered,reads,wt⟩ := prepare home.clean h.held q
  have after := h.keep wt
  obtain ⟨z,caught,tz⟩ := TemporalTypes.caught after.scope.initial.errors .range
  have lookup : TemporalRelativeReject.ReadMethod r .round i w :=
    fun proto => TemporalInvalid.Ready.method h.receiver.first.ready home.live proto
  have registered : Method.round.site.target.admitted = true := by decide
  exact ⟨z,⟨TemporalBuiltin.listed registered,h.held,home.live.resolved strict,
    home.live.callable,lookup,j,t,u,entered,after.held.slot,reads,bad,caught⟩,World.append wt tz⟩

inductive Sequence (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (d : Duration) (i : ObjectId) : List Request → World S → World S → Prop where
  | nil {w : World S} : Sequence strict r e fn d i [] w w
  | cons {q qs} {w t z : World S} : Attempt strict r e fn d i q w t → Sequence strict r e fn d i qs t z →
      Sequence strict r e fn d i (q :: qs) w z

theorem sequence {qs : List Request} (strict : Bool) (h : Context r e fn realmKey d i w)
    (ok : qs.all (AnchorRequired.reject d) = true) :
    ∃ z, Sequence strict r e fn d i qs w z ∧ w.extendsHeap z := by
  induction qs generalizing w with
  | nil => exact ⟨_,.nil,World.unchanged _⟩
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨t,step,wt⟩ := attempt strict h ok.1
    obtain ⟨z,rest,tz⟩ := ih (h.keep wt) ok.2
    exact ⟨_,.cons step rest,World.append wt tz⟩

def Executed (strict : Bool) (p : Program) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (w z : World S) :=
  ∃ d i t, TemporalRound.Converted p.input (point d) ∧
    TemporalRelativeReject.Constructed strict r w p.input i t ∧
    Sequence strict r e fn d i p.rows t z ∧
    Held r z (point d) i ∧ w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  ∀ (S : Type) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (w : World S),
    Scope r e fn realmKey w → ∃ z, Executed strict p r e fn w z

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r e fn w h
  unfold check at ok
  cases arg : duration p.input with
  | none => rw [arg] at ok; cases ok
  | some d =>
    rw [arg] at ok
    obtain ⟨i,t,made,ready,wt⟩ := TemporalRelativeType.construct strict h arg
    obtain ⟨z,trace,tz⟩ := sequence (qs := p.rows) strict ready ok
    exact ⟨_,d,i,t,TemporalRound.converted (TemporalRelativeType.prepared arg),made,trace,
      ready.held.more tz,World.append wt tz⟩

end JsProof.Test262.TemporalAnchorRequired
