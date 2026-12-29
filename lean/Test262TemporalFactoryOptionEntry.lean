import Test262TemporalFactoryOptionCheck

/-!
Look up the static method in the calling realm. Every invocation receives
the selected source object or string and a newly allocated option bag.
Complete the source conversions before touching the observed option.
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

open TemporalStringOption (Supplied Visible config supply suppliedValue)

structure Context (r : Realm) (e : TypeErrorInfo) (f : Family) (w : World S) : Prop where
  global : Global r e (site f) w
  clear : Clear r w

theorem Context.later (ctx : Context r e f w) (ext : w.extendsHeap t) : Context r e f t :=
  ⟨ctx.global.preserved ext,ctx.clear.preserved ext⟩

structure Entry (strict : Bool) (r : Realm) (f : Family) (q : Trial)
    (x : Item) (y : V) (s : Sample) (w z : World S) : Prop where
  run : ∃ a t j u,
    Supplied r w s a t ∧ Held r t x y ∧
    TemporalBuiltin.Resolved strict t.heap r.root r.fn (site f).target ∧ r.calls r.fn = true ∧
    j = t.heap.nodes.length ∧ t.heap.node j = none ∧
    u = t.push (config r q.bag a) none ∧ u.internal j = none ∧
    TemporalOverflow.Converted r (site f) u x y z ∧
    Visible z j q.bag a ∧
    (∀ call, Get call z.heap j (key q.field) (.object j) 2 (.normal a,z.heap))

theorem enter (strict : Bool) (ctx : Context r e f w) (held : Held r w x y)
    (ok : Checked f q x v) (s : Sample) :
    ∃ z, Entry strict r f q x y s w z ∧ w.extendsHeap z := by
  obtain ⟨a,t,arg,wt⟩ := supply r w s
  have env := ctx.later wt
  obtain ⟨fresh,node,slot,tu⟩ := World.push_state t (config r q.bag a) none
  have wu := World.append wt tu
  have yes : TemporalOverflow.suitable (site f) x = true := ok.supported
  obtain ⟨z,made,uz⟩ := TemporalOverflow.convert (held.later wu)
    (ctx.later wu).clear.fields yes
  have wz := World.append wu uz
  have reads := TemporalStringOption.visible (ctx.later wz).clear.options (uz.2 _ _ node).1
  have live := env.global.site
  exact ⟨z,⟨a,t,_,_,arg,held.later wt,live.resolved strict,live.callable,rfl,fresh,rfl,slot,
    made,reads,suppliedValue reads⟩,wz⟩

end JsProof.Test262.TemporalFactoryOption
