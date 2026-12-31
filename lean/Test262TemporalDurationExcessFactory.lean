import Test262TemporalDurationExcessRealm

/-!
Evaluate each duration-like argument as a fresh ordinary object. Account for all missing fields, the exact value of the present property after rounding and the fresh duration returned by the static method.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationExcess
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects Objects.Temporal
open Values (Number Text)
open Objects.Temporal.DurationExcess
open TemporalInvalid (Realm Site Live MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalDurationTables (site)
open TemporalTypes (Bag Part Clean durationKeys negateDuration Available)
open TemporalBuiltin (Resolved resolved ValueSlot PrototypeSlot)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k l : ObjectId}
  {sub strict : Bool} {a b d : Duration} {x y : Term} {stage : Stage} {r : Realm} {e : Env}

def ScaleKey : Scale → Part
  | .days => .days
  | .seconds => .seconds
  | .milli => .milliseconds
  | .micro => .microseconds
  | .nano => .nanoseconds

def record (x : Term) (n : Int) : Bag := [(ScaleKey x.scale,.int n)]

theorem recordSlot (x : Term) (n : Int) :
    TemporalTypes.duration (record x n) = x.scale.slot n := by
  cases x with | mk k => cases k <;> rfl

structure Read (w : World S) (j : ObjectId) (x : Term) (n : Int) (a : Duration) : Prop where
  gets : ∀ k, k ∈ durationKeys → TemporalTypes.Seen w j k (TemporalTypes.lookup k (record x n))
  found : TemporalTypes.Seen w j (ScaleKey x.scale) (some (.int n))
  number : Resolution.Captured x.coefficient n
  content : TemporalTypes.duration (record x n) = a

structure Factory (strict : Bool) (e : Env) (w : World S) (x : Term) (a : Duration)
    (i : ObjectId) (t : World S) : Prop where
  resolves : Resolved strict w.heap e.base.root e.fromFn (.method "Duration" false "from")
  callable : e.base.calls e.fromFn = true
  input : Operand x a
  conversion : ∃ n j u, TemporalTypes.Made e.base w (record x n) j u ∧
    Read u j x n a ∧ Make e.base u (.duration a) i t
  output : Stored e.base t i (.duration a)

theorem factory (strict : Bool) (ctx : Context e sub w) (ok : Operand x a) :
    ∃ i t, Factory strict e w x a i t ∧ w.extendsHeap t := by
  obtain ⟨n,num,_,eq⟩ := ok.rounded
  obtain ⟨j,u,create,stored,ext⟩ := TemporalTypes.made e.base w (record x n)
  have reads := stored.read (ctx.keep ext).clean
  have found := reads (ScaleKey x.scale)
  rw [record,TemporalTypes.lookup,ite_eq_left rfl] at found
  obtain ⟨i,t,made,out,more⟩ := make_duration e.base u ok.saved.output
  exact ⟨_,_,⟨resolved _ (.method ctx.main.first ctx.factory),ctx.calls.1,ok,
    ⟨_,_,_,create,⟨fun k _ => reads k,found,num,(recordSlot x n).trans eq.symm⟩,made⟩,out⟩,
      World.append ext more⟩

end JsProof.Test262.TemporalDurationExcess
