import ObjectTemporalResolutionUnit
import Test262TemporalUnitOrderProgram

/-!
TemporalHelpers.checkPluralUnitsAccepted invokes the same callback
twice. Each invocation supplies a fresh options object and allocates
a new Duration. The comparison reads the same ten components from two
distinct branded objects in the final heap.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalResolution
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.Resolution (Side)
open TemporalPrecision (Source Built Bag Pristine Seen)
open TemporalDelta (Pair site)
open TemporalRound (Held Created)
open TemporalUnitOrder (Actors Both Install left right)
open GeneratorMeta (V key ascii)

variable {S : Type} {r : Realm} {fn i j k : ObjectId} {a b : Point}
  {w t z : World S} {side : Side} {name : Text} {since strict : Bool} {d : Duration}

def options (side : Side) (x : Text) : Bag :=
  .literal [(side.key,.primitive (.text x))]

def Reads (w : World S) (id : ObjectId) (side : Side) (name : Text) :=
  let opts := options side name
  Seen w id opts .largestUnit ∧ Seen w id opts .roundingIncrement ∧
    Seen w id opts .roundingMode ∧ Seen w id opts .smallestUnit ∧
    opts.lookup side.key = .primitive (.text name) ∧
    opts.lookup (if side = .largest then .smallestUnit else .largestUnit) = .undef ∧
    opts.lookup .roundingIncrement = .undef ∧ opts.lookup .roundingMode = .undef

theorem reads (clean : Pristine r fn w)
    (node : w.heap.node i = some ((options side name).object r fn)) :
    Reads w i side name := by
  have get := TemporalPrecision.visible clean node
  refine ⟨get _,get _,get _,get _,?_⟩
  cases side <;> exact ⟨rfl,rfl,rfl,rfl⟩

structure Call (strict : Bool) (r : Realm) (fn : ObjectId) (a b : Point)
    (i j : ObjectId) (since : Bool) (side : Side) (name : Text)
    (w : World S) (d : Duration) (k : ObjectId) (z : World S) : Prop where
  held : Pair r w a b i j
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn (site a since).target
  callable : r.calls r.fn = true
  lookup : TemporalInvalid.MemberLookup r (site a since) w i
  run : ∃ opt t u v,
    TemporalPrecision.Setup r fn (options side name) w b opt t u v ∧
    TemporalInvalid.Enters (site a since) t i [.object j,.object opt] ∧
    t.internal i = some a.payload ∧ t.internal j = some b.payload ∧
    Reads v opt side name ∧ Resolution.Difference since side name a.payload b.payload d ∧
    Created r v ⟨.duration d,0⟩ k z
  result : Held r z ⟨.duration d,0⟩ k

theorem call (strict : Bool) (live : Live r (site a since) w)
    (clean : Pristine r fn w) (pair : Pair r w a b i j)
    (valid : b.payload.valid = true)
    (diff : Resolution.Difference since side name a.payload b.payload d) :
    ∃ k z, Call strict r fn a b i j since side name w d k z ∧ w.extendsHeap z := by
  have member : (site a since).op.proto = true := by cases since <;> rfl
  have found := TemporalInvalid.Ready.method (s := site a since) pair.left.ready live member
  obtain ⟨id,t,u,v,setup⟩ := TemporalPrecision.prepare r fn (options side name) w valid
  have entry := pair.more setup.before
  have enter := TemporalInvalid.enters (s := site a since) entry.left.ready [.object j,.object id]
  have wv := World.append setup.before setup.after
  have seen := reads (clean.more wv) setup.options
  obtain ⟨k,z,made,held,vz⟩ := TemporalRound.create r v (p := ⟨.duration d,0⟩) diff.valid
  exact ⟨k,z,⟨pair,live.resolved strict,live.callable,found,⟨id,t,u,v,setup,enter,entry.left.slot,
    entry.right.slot,seen,diff,made⟩,held⟩,World.append wv vz⟩

theorem Call.fresh (c : Call strict r fn a b i j since side name w d k z)
    (prev : Held r w p l) : l ≠ k := by
  obtain ⟨_,_,_,_,setup,_,_,_,_,_,made⟩ := c.run
  obtain ⟨_,_,_,_,live⟩ := (prev.more (World.append setup.before setup.after)).ready
  intro eq
  subst l
  rw [made.2.2.1] at live
  cases live

structure Comparison (strict : Bool) (r : Realm) (fn : ObjectId) (a b : Point)
    (i j : ObjectId) (since : Bool) (side : Side) (name : Text)
    (w z : World S) : Prop where
  singular : ∃ u, name = Resolution.singular u
  two : ∃ t d x y, Call strict r fn a b i j since side name w d x t ∧
    Call strict r fn a b i j since side (name ++ [115]) t d y z ∧ x ≠ y ∧
    Held r z ⟨.duration d,0⟩ y ∧ Held r z ⟨.duration d,0⟩ x

theorem compare (strict : Bool) (live : Live r (site a since) w)
    (clean : Pristine r fn w) (pair : Pair r w a b i j)
    (valid : b.payload.valid = true)
    (ok : (Resolution.run since side name a.payload b.payload).isSome = true) :
    ∃ z, Comparison strict r fn a b i j since side name w z ∧ w.extendsHeap z := by
  cases h : Resolution.run since side name a.payload b.payload with
  | none => rw [h] at ok; cases ok
  | some d =>
    have agree := Resolution.agreement h
    obtain ⟨x,t,first,wt⟩ := call strict live clean pair valid agree.singularValue
    obtain ⟨y,z,second,tz⟩ := call strict (live.preserved wt) (clean.more wt) (pair.more wt)
      valid agree.pluralValue
    exact ⟨_,⟨agree.unit,_,_,_,_,first,second,second.fresh first.result,second.result,
      first.result.more tz⟩,World.append wt tz⟩

end JsProof.Test262.TemporalResolution
