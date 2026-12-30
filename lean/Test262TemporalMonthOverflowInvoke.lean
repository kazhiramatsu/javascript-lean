import Test262TemporalMonthOverflowDuration
import ObjectTemporalConstrainOptions

/-!
Copy the supplied duration and apply the subtraction sign before creating the default options object. Look up overflow on that fresh object, then catch the realm's RangeError.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthOverflow
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.MonthOverflow (Fails fails failed)
open TemporalTypes (negateDuration CreatedDuration createDuration)
open TemporalInvalid (Realm Site Ready New)
open TemporalShiftError (Env Context Held Defined make site admitted)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
variable {S : Type} {r : Realm} {w u t z m : World S} {e : Env}
  {f : Family} {i j k h fn : ObjectId} {strict sub : Bool}
  {x y : Input} {v : Payload} {d : Duration}
variable {p : Program} {n : String}

def Lookup (e : Env) (x : Input) (sub : Bool) (w : World S) (i : ObjectId) :=
  TemporalInvalid.MemberLookup (e.here sub) (site x.family sub) w i

theorem lookup (live : Context e x.family w) (held : Held e x w i) (sub : Bool) :
    Lookup e x sub w i := by
  have member : (site x.family sub).op.proto = true := by cases sub <;> rfl
  have ready : Ready (e.here sub) w (site x.family sub).family i := held.ready
  exact ready.method (live.lookup sub) member

structure Defaults (w t : World S) : Prop where
  omitted : Options.parameter .optional .undef = .normal .empty
  reads : ∃ i, w.heap.node i = none ∧ t = w.push {} none ∧ t.internal i = none ∧
    ∀ call, Get call t.heap i (Constrain.key .overflow) (.object i) 2 (.normal .undef,t.heap)
  value : Constrain.overflow .undef = some (ascii "constrain")

theorem omitted (w : World S) : ∃ t, Defaults w t ∧ w.extendsHeap t := by
  obtain ⟨fresh,node,slot,ext⟩ := World.push_state w {} none
  exact ⟨_,⟨rfl,⟨_,fresh,rfl,slot,fun _ =>
    ⟨_,Search.missing node rfl rfl,Objects.Read.absent⟩⟩,rfl⟩,ext⟩

structure Invocation (strict : Bool) (e : Env) (x : Input) (sub : Bool) (d : Duration)
    (i j : ObjectId) (w z : World S) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap e.base.root (e.here sub).fn
    (site x.family sub).target
  entered : TemporalInvalid.Enters (site x.family sub) w i [.object j]
  actual : Stored e.base w j d
  source : ∃ v, x.evaluate = some v ∧ w.internal i = some v ∧
    ∃ k u t m, CreatedDuration e.base w d k u ∧
      TemporalDefault.Signed e.base u d sub t ∧ (signed sub d).valid = true ∧
      Defaults t m ∧ Fails (signed sub d) v ∧
      TemporalInvalid.Caught (e.here sub) m z
  kept : Held e x z i
  operand : Stored e.base z j d
  ext : w.extendsHeap z

theorem invoke (strict : Bool) (ctx : Context e x.family w) (held : Held e x w i)
    (amount : Stored e.base w j d) (ok : Trial sub x d) :
    ∃ z, Invocation strict e x sub d i j w z := by
  obtain ⟨v,hit,invalid⟩ := ok.failure
  obtain ⟨k,u,copy,wu⟩ := createDuration e.base w amount.valid
  have neg : sub = true → (negateDuration d).valid = true := by
    intro set
    subst sub
    exact ok.valid
  obtain ⟨t,prep,ut⟩ := TemporalDefault.make_signed e.base u neg
  obtain ⟨m,policy,tm⟩ := omitted t
  have wm := World.append wu (World.append ut tm)
  obtain ⟨z,caught,mz⟩ := TemporalInvalid.caught ((ctx.keep wm).lookup sub)
  have wz := World.append wm mz
  exact ⟨_,((ctx.lookup sub).resolved strict),TemporalInvalid.enters held.ready _,amount,
    ⟨v,hit,held.stored _ hit,k,u,t,m,copy,prep,ok.valid,policy,invalid,caught⟩,
    held.keep wz,amount.keep wz,wz⟩

theorem define (strict : Bool) (n : String) (ctx : Context e x.family w)
    (ok : Trial sub x d) : ∃ j t, Defined strict e n x w j t := by
  obtain ⟨_,hit,_⟩ := ok.failure
  obtain ⟨j,t,made,held,ext⟩ := make e w hit
  exact ⟨_,_,ctx.receiver strict,made,held,bound strict _ _,ext⟩

end JsProof.Test262.TemporalMonthOverflow
