import Test262TemporalSubsecondShiftInvoke

/-!
Every success gets a fresh result with an observed epoch or helper fields. Every abnormal result is an actual limit failure followed by a caught RangeError.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubsecondShift
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.SubsecondShift
open TemporalInvalid (Realm Site Live)
open TemporalDurationString (Ambient Expect agree Observed Stored Make allocate make_duration)
open TemporalDurationTables (site)
open TemporalTypes (Bag Part Clean durationKeys)
open TemporalBuiltin (Resolved resolved ValueSlot PrototypeSlot)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k l : ObjectId} {f : Family}
  {sub strict : Bool} {x y : Payload} {d : Duration} {big : Nat} {a : Term} {e : Env} {q : Query} {p : Program}

inductive Finish (r : Realm) (s : Site) (x : Payload) (n : Int) (w : World S) :
    Option Expect → World S → Prop where
  | bad {last} : Outside n x → TemporalInvalid.Caught r w last → Finish r s x n w none last
  | success {result id last goal} : Arrives n x result →
      Make r w result id last → Observed r s last (.object result) (.object id) goal →
      Finish r s x n w (some goal) last

structure Run (strict : Bool) (e : Env) (f : Family) (sub : Bool) (big : Nat)
    (i : ObjectId) (x : Payload) (q : Query) (w t : World S) : Prop where
  step : ∃ u, Invoke strict e f sub i x q.term big w u ∧
    Finish e.base (site f sub) x (delta q.term big sub) u q.expected t

theorem finish (h : Context e f sub w) (fam : x.family = f) {n expected}
    (ok : agrees n x expected = true) :
    ∃ t, Finish e.base (site f sub) x n w expected t ∧ w.extendsHeap t := by
  cases expected with
  | none =>
    obtain ⟨t,caught,ext⟩ := TemporalInvalid.caught h.main.live
    exact ⟨_,.bad (outside ok) caught,ext⟩
  | some goal =>
    obtain ⟨y,arrival,hit⟩ := success ok
    obtain ⟨j,t,made,out,ext⟩ := allocate e.base w arrival.valid
    have seen := TemporalDurationString.observed (h.keep ext).main
      (.object out (arrival.family.trans fam)) hit
    exact ⟨_,.success arrival made seen,ext⟩

structure Enabled (e : Env) (f : Family) (sub : Bool) (big : Nat) (i : ObjectId)
    (x : Payload) (w : World S) : Prop where
  context : Context e f sub w
  which : allowed f = true
  precise : Resolution.Captured big big
  receiver : Stored e.base w i x
  family : x.family = f

theorem Enabled.more (h : Enabled e f sub big i x w) (ext : w.extendsHeap t) :
    Enabled e f sub big i x t :=
  ⟨h.context.keep ext,h.which,h.precise,h.receiver.keep ext,h.family⟩

theorem run (strict : Bool) (h : Enabled e f sub big i x w) (ok : accept big sub x q = true) :
    ∃ t, Run strict e f sub big i x q w t ∧ w.extendsHeap t := by
  rw [accept,Bool.and_eq_true] at ok
  obtain ⟨u,entered,ext⟩ := invoke strict h.context h.which h.precise h.receiver h.family (span ok.1)
  obtain ⟨t,done,more⟩ := finish (h.context.keep ext) h.family ok.2
  exact ⟨t,⟨_,entered,done⟩,World.append ext more⟩

inductive Trace (strict : Bool) (e : Env) (f : Family) (sub : Bool) (big : Nat)
    (i : ObjectId) (x : Payload) : World S → List Query → World S → Prop where
  | nil {last} : Trace strict e f sub big i x last [] last
  | more {start next last row rows} : Run strict e f sub big i x row start next →
      Trace strict e f sub big i x next rows last →
      Trace strict e f sub big i x start (row::rows) last

theorem trace (strict : Bool) {rows : List Query} (h : Enabled e f sub big i x w)
    (ok : rows.all (accept big sub x) = true) :
    ∃ t, Trace strict e f sub big i x w rows t ∧ w.extendsHeap t := by
  induction rows generalizing w with
  | nil => exact ⟨_,.nil,World.unchanged _⟩
  | cons row rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨u,first,ext⟩ := run strict h ok.1
    obtain ⟨t,later,more⟩ := ih (h.more ext) ok.2
    exact ⟨_,.more first later,World.append ext more⟩

end JsProof.Test262.TemporalSubsecondShift
