import Test262TemporalHalfPointMeasure

/-!
The default comparison precedes the rounded calls. All three parts
extend the same heap and keep both of the original operands alive.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalHalfPoint
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Options (Measure Step Field)
open Objects.Temporal.Rounding (Civil Mode)
open TemporalRound (Point Held Created)
open TemporalInvalid (Live Realm Site)
open TemporalPrecision (Pristine Bag Bound get Env)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open TemporalSpanSeries (Source)
open GeneratorMeta (V key ascii unpack guarded)
variable {S : Type} {w t v z : World S} {i j k l fn g : ObjectId} {r : Realm}
  {a b : Point} {q : Nat} {u : Measure} {d : Duration} {strict since : Bool}
open TemporalShiftSeries (Host Api)
variable {h : Host} {f : Family} {x : Trial} {ref : Reference}

def Trial.Runs (x : Trial) (strict : Bool) (h : Host) (fn g : ObjectId) (a b : Point)
    (i j : ObjectId) (w z : World S) :=
  (x.modes.length = 9 ∧ ∀ m : Mode, m ∈ x.modes) ∧
  ∃ d k t y v, DefaultCall strict h.base fn a b i j w t d k ∧
    MeasureCall strict (durationRealm h g) fn x.unit x.q x.ref a b i d k t y ∧
    x.first.Runs strict x.since x.unit (h.atOp x.since) a b i j y v ∧
    x.second.Runs strict x.since x.unit (h.atOp x.since) a b i j v z

theorem trial (strict : Bool) (dom : domain a.payload.family = true)
    (home : Home h a.payload.family fn g w) (pair : TemporalDelta.Pair h.base w a b i j)
    (ok : x.check a b = true) :
    ∃ z, x.Runs strict h fn g a b i j w z ∧ w.extendsHeap z := by
  simp only [Trial.check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨modes,first⟩,one⟩,two⟩ := ok
  obtain ⟨d,good⟩ := total first
  obtain ⟨t,k,call,held,wt⟩ := unrounded strict dom home pair good
  obtain ⟨y,measured,ty⟩ := measure strict (home.keep wt) (pair.left.more wt) held good
  have wy := World.append wt ty
  let r := h.atOp x.since
  have both : TemporalDelta.Pair r w a b i j :=
    ⟨⟨pair.left.ready,pair.left.slot⟩,⟨pair.right.ready,pair.right.slot⟩,pair.same,pair.global⟩
  have live : Live r (TemporalDelta.site a x.since) w := home.method x.since
  have clean : TemporalOptions.Clean r w := home.clean.root
  obtain ⟨v,done,yv⟩ := iterate strict (live.preserved wy) (clean.preserved wy)
    (both.more wy) one
  have wv := World.append wy yv
  obtain ⟨z,last,vz⟩ := iterate strict (live.preserved wv) (clean.preserved wv)
    (both.more wv) two
  exact ⟨z,⟨covered modes,d,k,t,y,v,call,measured,done,last⟩,World.append wv vz⟩

end JsProof.Test262.TemporalHalfPoint
