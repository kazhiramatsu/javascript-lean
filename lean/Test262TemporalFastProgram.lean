import Test262TemporalFastInvoke

/-!
Each callback receives its own freshly instrumented argument. The external
comparison operands live for the whole Script. The execution is valid for
every admitted heap and has a concrete witness in either mode.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFast
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Fast
open TemporalInvalid (Site Realm Live Ready)
open TemporalText (Expect)
open GeneratorMeta (key V ascii)

open TemporalInfinity (Along Sequence sequenceAt)
variable {S : Type} {s : Site} {r : Realm} {w u t z : World S}
  {xs : Scope} {e : Env} {i : ObjectId} {c : Trial} {v : Gift}
  {peer : Option Payload} {out : ISO.Result} {task : Task}

def Executed (strict : Bool) (r : Realm) (p : Program) (w t : World S) :=
  ∃ e u, Initialize r w p.outside e u ∧
    Sequence (Invoke strict r p.site p.outside e) p.calls u t

structure Verified (strict : Bool) (p : Program) : Prop where
  nonempty : (!p.calls.isEmpty) = true
  runs : ∀ {S : Type} {r : Realm} {w : World S}, Live r p.site w →
    ∃ t, Executed strict r p w t ∧ w.extendsHeap t

variable {p : Program} {strict : Bool}

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨front,tests⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨valid,enough⟩ := Bool.and_eq_true_iff.mp front
  refine ⟨enough,?_⟩
  intro S r w live
  obtain ⟨e,u,init,ctx,wu⟩ := establish r w valid
  have each : Along (Invoke strict r p.site p.outside e) p.calls u := by
    intro c mem z uz
    exact invoke strict (live.preserved (World.append wu uz)) (ctx.more uz) (Leap.every tests _ mem)
  obtain ⟨_,steps,ut⟩ := sequenceAt each 0
  exact ⟨_,⟨_,_,init,steps⟩,World.append wu ut⟩

theorem realized (h : Verified strict p) :
    ∃ r, ∃ w t : World Unit, Live r p.site w ∧ Executed strict r p w t ∧ w.extendsHeap t := by
  have pre := TemporalInvalid.Example.live p.site
  obtain ⟨_,run,ext⟩ := h.runs pre
  exact ⟨_,_,_,pre,run,ext⟩

end JsProof.Test262.TemporalFast
