import Test262TemporalCoercionAnswer

/-!
A failed roundingIncrement conversion stops before the final two
options are read. Getters can allocate a callable. Read any later
fields against the heap left by that conversion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCoercion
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
open TemporalTypes (Fault TypeErrorInfo)
open Objects.Temporal.NumberHook (Log Hook)
open Precision (Settings Fields)

variable {S : Type} {r : Realm} {s : Site} {w u v t z : World S} {fn i j : ObjectId}
  {a b : Point} {err : TypeErrorInfo} {strict since : Bool}

def options (x : V) : Bag := .literal [(.roundingIncrement,x)]

def First (w : World S) (id : ObjectId) (x : V) :=
  Seen w id (options x) .largestUnit ∧ (options x).lookup .largestUnit = .undef ∧
    Seen w id (options x) .roundingIncrement ∧ (options x).lookup .roundingIncrement = x

def Rest (w : World S) (id : ObjectId) (x : V) :=
  Seen w id (options x) .roundingMode ∧ (options x).lookup .roundingMode = .undef ∧
    Seen w id (options x) .smallestUnit ∧ (options x).lookup .smallestUnit = .undef

inductive Finish (r : Realm) (err : TypeErrorInfo) (w : World S) (id : ObjectId) (x : V) :
    Except Fault Duration → World S → Prop where
  | stop {z : World S} : TemporalTypes.Caught r err w z f → Finish r err w id x (.error f) z
  | ok {z : World S} : Rest w id x → Created r w ⟨.duration d,0⟩ k z → Held r z ⟨.duration d,0⟩ k →
      Finish r err w id x (.ok d) z

variable {answers : Answers} {c : InputCase} {out : Except Fault Duration} {id : ObjectId} {x : V}

theorem finish (h : Context r err (site a since) fn w)
    (pre : w.heap.node id = some ((options x).object r fn))
    (response : Reply since a b answers c out) :
    ∃ z, Finish r err w id x out z ∧ w.extendsHeap z := by
  cases response with
  | @error f _ _ =>
    obtain ⟨z,caught,wz⟩ := TemporalTypes.caught h.global f
    exact ⟨_,.stop caught,wz⟩
  | @value _ _ d _ _ value =>
    have seen := TemporalPrecision.visible h.clean pre
    obtain ⟨_,_,made,held,wz⟩ := TemporalRound.create r w (p := ⟨.duration d,0⟩) value.valid
    exact ⟨_,.ok ⟨seen _,rfl,seen _,rfl⟩ made held,wz⟩

structure Call (strict : Bool) (r : Realm) (err : TypeErrorInfo) (fn : ObjectId)
    (a b : Point) (i j : ObjectId) (since : Bool) (answers : Answers) (c : InputCase)
    (w z : World S) : Prop where
  pair : Pair r w a b i j
  plan : ∃ g, Options.readOrder .difference a.payload.family = some (Options.diff g)
  step : ∃ x start opt t u v y out, Provided r w c x start ∧
    TemporalBuiltin.Resolved strict start.heap r.root r.fn (site a since).target ∧
    r.calls r.fn = true ∧ TemporalInvalid.MemberLookup r (site a since) start i ∧
    TemporalPrecision.Setup r fn (options x) start b opt t u v ∧
    TemporalInvalid.Enters (site a since) t i [.object j,.object opt] ∧
    t.internal i = some a.payload ∧ t.internal j = some b.payload ∧
    First v opt x ∧ Numeric r v x c.number y c.events ∧
    Reply since a b answers c out ∧ Finish r err y opt x out z

theorem call (strict : Bool) (h : Context r err (site a since) fn w)
    (pair : Pair r w a b i j) (valid : b.payload.valid = true)
    (order : ∃ g, Options.readOrder .difference a.payload.family = some (Options.diff g))
    (ok : replies since a b answers = true) (c : InputCase) :
    ∃ z, Call strict r err fn a b i j since answers c w z ∧ w.extendsHeap z := by
  obtain ⟨x,start,supplied,ws⟩ := provide h c
  have ctx := h.more ws
  have proto : (site a since).op.proto = true := by cases since <;> rfl
  have lookup := (pair.more ws).left.ready.method ctx.global.site proto
  obtain ⟨opt,t,u,v,setup⟩ := TemporalPrecision.prepare r fn (options x) start valid
  have entry := (pair.more ws).more setup.before
  have entered := TemporalInvalid.enters (s := site a since) entry.left.ready [.object j,.object opt]
  have sv := World.append setup.before setup.after
  have seen := TemporalPrecision.visible (ctx.clean.more sv) setup.options
  obtain ⟨y,converted,vy⟩ := convert h supplied sv
  obtain ⟨out,result⟩ := reply ok c
  have wy := World.append ws (World.append sv vy)
  obtain ⟨z,done,yz⟩ := finish (h.more wy) (vy.2 _ _ setup.options).1 result
  exact ⟨_,⟨pair,order,_,_,_,_,_,_,_,_,supplied,ctx.global.site.resolved strict,
    ctx.global.site.callable,lookup,setup,entered,entry.left.slot,entry.right.slot,
    ⟨seen _,rfl,seen _,rfl⟩,converted,result,done⟩,World.append wy yz⟩

end JsProof.Test262.TemporalCoercion
