import Test262TemporalFactoryOptionEntry

/-!
Preserve the original source through seven distinct failing calls.
The success case allocates a fresh branded result, then checks the
last assertion and the observer trace in the same order.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFactoryOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalOverflow (Item Held Made Backed factoryOK)
open TemporalTypes (Global TypeErrorInfo)
open TemporalStringOption (Expected Clear V)
open Values (Text Number)

variable {S : Type} {w t u z : World S} {r : Realm} {e : TypeErrorInfo}
  {f : Family} {q : Trial} {x : Item} {s : Sample} {y : V} {v : Payload} {strict : Bool}

open TemporalStringOption (exception diagnostic expected)

inductive Errors (strict : Bool) (r : Realm) (e : TypeErrorInfo) (f : Family) (q : Trial)
    (x : Item) (y : V) : List Sample → World S → World S → Prop where
  | nil {w : _} : Errors strict r e f q x y [] w w
  | more {w s u t ss z : _} : Entry strict r f q x y s w u →
      CoerceOption.Failed (q.plan f) q.bag q.reply s →
      TemporalTypes.Caught r e u t (exception (fault s)) →
      Errors strict r e f q x y ss t z → Errors strict r e f q x y (s::ss) w z

theorem failures (strict : Bool) (ctx : Context r e f w) (held : Held r w x y)
    (valid : ValidTrial f q) (ok : Checked f q x v) (samples : List Sample)
    (all : ∀ s, s ∈ samples → s ∈ negatives) :
    ∃ t, Errors strict r e f q x y samples w t ∧ w.extendsHeap t := by
  induction samples generalizing w with
  | nil => exact ⟨w,.nil,World.unchanged _⟩
  | cons s ss ih =>
    obtain ⟨u,call,wu⟩ := enter strict ctx held ok s
    have rejection := CoerceOption.failed valid.order (all _ (.head ss))
    obtain ⟨t,caught,ut⟩ := TemporalTypes.caught (ctx.later wu).global (exception (fault s))
    have wt := World.append wu ut
    obtain ⟨z,rest,tz⟩ := ih (ctx.later wt) (held.later wt) (fun _ m => all _ (.tail _ m))
    exact ⟨_,.more call rejection caught rest,World.append wt tz⟩

structure Run (strict : Bool) (r : Realm) (e : TypeErrorInfo) (f : Family) (q : Trial)
    (x : Item) (y : V) (w t : World S) : Prop where
  source : Held r w x y
  body : ∃ u z v j, Errors strict r e f q x y q.errors w u ∧
    Entry strict r f q x y .observer u z ∧
    CoerceOption.Accepted (q.plan f) q.bag q.reply ∧
    Checked f q x v ∧ TemporalRound.Created r z ⟨v,0⟩ j t ∧ t.internal j = some v
  trace : Sample.observer.trace.map (diagnostic q.field) = expected q.field

theorem run (strict : Bool) (ctx : Context r e f w) (held : Held r w x y)
    (valid : ValidTrial f q) (ok : test f q x = true) :
    ∃ t, Run strict r e f q x y w t ∧ w.extendsHeap t := by
  obtain ⟨v,result⟩ := checked ok
  obtain ⟨u,bad,wu⟩ := failures strict ctx held valid result q.errors q.rejected
  obtain ⟨z,last,uz⟩ := enter strict (ctx.later wu) (held.later wu) result .observer
  obtain ⟨j,t,made,value,zt⟩ := TemporalRound.create (p := ⟨v,0⟩) r z result.valid
  exact ⟨t,⟨held,⟨u,z,v,j,bad,last,CoerceOption.accepted valid.order,result,made,value.slot⟩,rfl⟩,
    World.append wu (World.append uz zt)⟩

end JsProof.Test262.TemporalFactoryOption
