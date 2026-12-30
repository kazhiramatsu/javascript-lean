import Test262TemporalShiftErrorStorage

/-!
Look up the receiver method before constructing the argument. Both brands and the overflow read are witnessed in the resulting heap. The arithmetic failure uses only the stored slots, followed by a fresh RangeError and the compareArray check.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftError
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.ShiftError
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live)
open TemporalLex (take Reader word string Tokens)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open GeneratorMeta (key V)
open TemporalObserved (Handles Installed install critical critical_get)
variable {S : Type} {r : Realm} {f : Family} {w u t z : World S} {strict reject sub : Bool}
variable {a i j k h : ObjectId} {x y : Input} {b : Bag} {p : Program} {trial : Trial}
variable {v : Payload} {d : Duration} {es : List Event} {s : Text}
open TemporalBuiltin.Example (box owner)
open TemporalStringPrecision (Bound bound)
variable {e : Env} {q : World S} {n m : ObjectId}

structure Invocation (strict : Bool) (e : Env) (p : Program) (x : Input) (trial : Trial)
    (reject : Bool) (a h i j k : ObjectId) (w u t : World S) : Prop where
  lookup : TemporalInvalid.MemberLookup (e.here trial.sub) (site x.family trial.sub) w j
  ctor : TemporalBuiltin.Resolved strict w.heap e.base.root e.duration (.ctor "Duration")
  constants : ∀ v, v ∈ trial.args → v = Scalar.safe →
    IntrinsicOwn.Reads w.heap e.number safeKey v.literal.value
  argument : TemporalInvalid.New e.base w trial.input k u
  enter : TemporalInvalid.Enters (site x.family trial.sub) u j [.object k,.object i]
  duration : u.slots k .duration = true
  options : Reads u p reject h i
  arithmetic : ∃ v d, u.internal j = some v ∧ u.internal k = some (.duration d) ∧
    v.valid = true ∧ d.valid = true ∧ Fails trial.sub reject d v
  caught : TemporalInvalid.Caught (e.here trial.sub) u t
  source : Held e x t j
  operand : Held e trial.input t k
  retained : Handles p.bag p.labels t a h i
  same : (events reject).map Event.label = p.expected
  ext : w.extendsHeap t

theorem invoke (strict : Bool) (ctx : Context e x.family w)
    (handles : Handles p.bag p.labels w a h i) (receiver : Held e x w j)
    (options : Policy p reject) (ok : Condition x trial reject) :
    ∃ k u t, Invocation strict e p x trial reject a h i j k w u t := by
  obtain ⟨v,d,found,arg,fail⟩ := ok.inputs
  obtain ⟨k,u,built,held,wu⟩ := make e w arg
  have current := receiver.keep wu
  have method : Ready (e.here trial.sub) w (site x.family trial.sub).family j := receiver.ready
  have member : (site x.family trial.sub).op.proto = true := by cases trial.sub <;> rfl
  obtain ⟨t,caught,ut⟩ := TemporalInvalid.caught ((ctx.keep wu).lookup trial.sub)
  have wt := World.append wu ut
  exact ⟨k,u,t,method.method (ctx.lookup trial.sub) member,ctx.operand strict,
    ctx.values _,built,TemporalInvalid.enters current.ready _,held.ready.branded,
    reads options (handles.later wu),⟨v,d,current.stored _ found,held.stored _ arg,
      (TemporalConstruct.valid found).2.2.2,(TemporalConstruct.valid arg).2.2.2,fail⟩,
    caught,current.keep ut,held.keep ut,handles.later wt,options.same,wt⟩

end JsProof.Test262.TemporalShiftError
