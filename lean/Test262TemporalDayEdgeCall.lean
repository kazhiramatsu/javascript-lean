import Test262TemporalDayEdgeRealm

/-!
Use the same options object for all rounds in a script. The checked failure leads to a fresh caught RangeError. A successful startOfDay allocates a distinct object whose instant, calendar and time-zone key are the original ones, then reads equals from that object's prototype.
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

def HasOptions (e : Env) (w : World S) (j : ObjectId) : Option Bag → Prop
  | none => True
  | some b => w.heap.node j = some (b.object e.base e.functionProto)

theorem retain (live : HasOptions e w j opts) (grow : w.extendsHeap t) :
    HasOptions e t j opts := by
  cases opts with
  | none => trivial
  | some b => exact (grow.2 j _ live).1

def Prepared (e : Env) (opts : Option Bag) (w : World S) (j : ObjectId) (t : World S) :=
  match opts with
  | none => w = t
  | some b => Argument e.base e.functionProto b w j t ∧ b.supplied = true

theorem prepare (h : Home e w) (ok : opts.all Bag.supplied = true) :
    ∃ j t, Prepared e opts w j t ∧ HasOptions e t j opts ∧ w.extendsHeap t := by
  cases opts with
  | none => exact ⟨0,w,rfl,True.intro,World.unchanged _⟩
  | some b =>
    obtain ⟨j,t,done,more⟩ := TemporalRoundGuard.argument h.plain b
    exact ⟨j,t,⟨done,ok⟩,(done.prepared ok).1,more⟩

def roundOrder : List Objects.Temporal.Options.Field :=
  [.roundingIncrement,.roundingMode,.smallestUnit]

inductive Finished (e : Env) (w : World S) (i j : ObjectId) (x : Receiver)
    (p : Local) (opts : Option Bag) : Action → World S → Prop
  | hours {out} : Hours e w i → FailedDay p → Caught e.base w out →
      Finished e w i j x p opts .hours out
  | start {out} : Reads w i "startOfDay" e.start → Outside p.start →
      Caught e.base w out → Finished e w i j x p opts (.start false) out
  | setTime {arg out} : Reads w i "withPlainTime" e.withTime → TimeFailure p arg →
      Caught e.base w out → Finished e w i j x p opts (.setTime arg) out
  | round {bag out} : Reads w i "round" e.base.fn → opts = some bag →
      Trace w j bag roundOrder → Rounded p bag → Caught e.base w out →
      Finished e w i j x p opts .round out
  | same {k out} : Reads w i "startOfDay" e.start → InRange p.start →
      p.start = x.epoch → Created e.base w (point x p) k out →
      Held e.base out (point x p) k → Reads out k "equals" e.equals → Entered out k →
      Held e.base out (point x p) i → k ≠ i → Finished e w i j x p opts (.start true) out

theorem finish (h : Home e w) (live : HasOptions e w j opts)
    (receiver : Held e.base w (point x p) i) (ok : OutcomeOf x p opts a) :
    ∃ t, Finished e w i j x p opts a t ∧ w.extendsHeap t := by
  have ready : Ready e.base w .zonedDateTime i := receiver.ready
  cases ok with
  | hours failure =>
    obtain ⟨t,thrown,ext⟩ := caught h.main
    exact ⟨_,.hours (getter ready h) failure thrown,ext⟩
  | start failure =>
    obtain ⟨t,thrown,ext⟩ := caught h.main
    exact ⟨_,.start (reads ready h.start) failure thrown,ext⟩
  | setTime failure =>
    obtain ⟨t,thrown,ext⟩ := caught h.main
    exact ⟨_,.setTime (reads ready h.withTime) failure thrown,ext⟩
  | round same failure =>
    subst opts
    obtain ⟨t,thrown,ext⟩ := caught h.main
    have method := TemporalInvalid.Ready.method (s := site) ready h.main rfl
    exact ⟨_,.round method rfl (trace (TemporalPrecision.visible h.plain live) _)
      failure thrown,ext⟩
  | same good same =>
    have valid : (point x p).payload.valid = true := by
      apply (instant_iff _).mpr
      rw [← same]
      exact good.ns
    obtain ⟨k,t,made,held,ext⟩ := TemporalRound.create e.base w valid
    have different : k ≠ i := by
      intro eq
      subst k
      obtain ⟨_,_,_,_,node⟩ := ready
      have empty := made.2.2.1
      rw [node] at empty
      cases empty
    exact ⟨t,.same (reads ready h.start) good same made held
      (reads held.ready (h.more ext).equals) (entered held.ready) (receiver.more ext) different,ext⟩

end JsProof.Test262.TemporalDayEdge
