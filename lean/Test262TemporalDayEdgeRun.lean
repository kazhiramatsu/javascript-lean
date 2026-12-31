import Test262TemporalDayEdgeScope

/-!
Sequence complete rows without resetting the world or global receiver binding. Keep every previous allocation and every internal slot, including the receiver across a caught error.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDayEdge
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.DayEdge
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Bag)
open GeneratorMeta (key V)
open TemporalRoundGuard (config)
open TemporalInvalid (Realm Live Site Ready Caught)
open TemporalRound (Point Held Created)
open TemporalPrecision (Pristine Seen)
open RoundGuard (Settings Inspected decideBag)
variable {S : Type} {w u v t z : World S} {i j fn : ObjectId} {r : Realm}
  {p : Local} {x : Receiver} {b : Bag} {opts : Option Bag} {a : Action} {q : Row}
open IntrinsicOwn (HasSlot)
open TemporalBuiltin (ValueSlot)
open ISO.Bounds (zoneNS)
open TemporalRoundGuard (Trace trace Argument)
open TemporalInvalid (caught)
variable {e : Env} {strict : Bool}

structure Constructed (strict : Bool) (e : Env) (w : World S) (q : Row)
    (p : Local) (i : ObjectId) (t : World S) : Prop where
  path : TemporalBuiltin.Resolved strict w.heap e.base.root e.base.ctor (.ctor "ZonedDateTime")
  callable : e.base.calls e.base.ctor = true
  epoch : Evaluates q.ns q.receiver.epoch
  location : Located q.receiver p
  object : Created e.base w (point q.receiver p) i t

theorem construct (s : Bool) (h : Home e w) (ok : checkRow opts q = true) :
    ∃ p i t, Constructed s e w q p i t ∧ Held e.base t (point q.receiver p) i ∧
      w.extendsHeap t ∧ OutcomeOf q.receiver p opts q.action := by
  obtain ⟨value,p,whereAt,done⟩ := valid ok
  obtain ⟨i,t,made,held,ext⟩ := TemporalRound.create e.base w (pointValid whereAt)
  exact ⟨p,i,t,⟨TemporalBuiltin.resolved s (.ctor h.main.first),h.callable.1,value,
    whereAt,made⟩,held,ext,done⟩

structure Assertion (e : Env) (w : World S) (i j : ObjectId)
    (q : Row) (p : Local) (opts : Option Bag) (z : World S) : Prop where
  held : Held e.base w (point q.receiver p) i
  brand : Entered w i
  action : Finished e w i j q.receiver p opts q.action z
  preserved : Held e.base z (point q.receiver p) i

theorem runAssertion (h : Home e w) (live : HasOptions e w j opts)
    (held : Held e.base w (point q.receiver p) i)
    (ok : OutcomeOf q.receiver p opts q.action) :
    ∃ z, Assertion e w i j q p opts z ∧ w.extendsHeap z := by
  obtain ⟨z,done,grow⟩ := finish h live held ok
  exact ⟨z,⟨held,entered held.ready,done,held.more grow⟩,grow⟩

inductive Steps (s : Bool) (e : Env) (opts : Option Bag) (j : ObjectId) :
    Object → V → World S → List Row → World S → Prop where
  | stop {g prev state} : Steps s e opts j g prev state [] state
  | step {g prev row rest localTime id before receiver after last} :
      Constructed s e before row localTime id receiver →
      Written s g prev id →
      Assertion e receiver id j row localTime opts after →
      Steps s e opts j (update g prev).target (.object id) after rest last →
      Steps s e opts j g prev before (row::rest) last

theorem steps (s : Bool) (h : Home e w) (live : HasOptions e w j opts) {rows : List Row}
    (ok : rows.all (checkRow opts) = true) (g : Object) (prev : V) :
    ∃ z, Steps s e opts j g prev w rows z ∧ w.extendsHeap z := by
  induction rows generalizing g prev w with
  | nil => exact ⟨_,.stop,World.unchanged _⟩
  | cons row xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,i,t,built,held,inc,done⟩ := construct s h ok.1
    obtain ⟨u,passed,ext⟩ := runAssertion (h.more inc) (retain live inc) held done
    have grow := World.append inc ext
    obtain ⟨z,tail,more⟩ := ih (h.more grow) (retain live grow) ok.2
      (update g prev).target (.object i)
    exact ⟨z,.step built (written s g prev i) passed tail,World.append grow more⟩

end JsProof.Test262.TemporalDayEdge
