import Test262TemporalCalendarInputSpread

/-!
Construct a complete execution in each Script mode for every live
realm and supported calendar set, and a witness in a concrete heap.
The same receiver and realm serve every loop iteration.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarInput
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open TemporalCalendar (Cell Row Sample)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalFuture (calendarIndex literals)
open Objects.Temporal.CalendarInput (usesISO rejected)

variable {S : Type} {r : Realm} {q : Route} {i j : ObjectId} {w u t : World S}
  {a : Intrinsics} {x y : Text} {v : Payload} {strict : Bool} {f : Fault} {env : CalendarId.Host}

def Run (strict : Bool) (env : CalendarId.Host) (r : Realm) (a : Intrinsics)
    (q : Route) (i : ObjectId) (w t : World S) : Script → Prop
  | .once x => Success strict env r a q i x w t
  | .again x y => Reassigned strict x y ∧
      ∃ u, Success strict env r a q i x w u ∧ Throws strict env r a q i .range (text y) u t
  | .bad kind rows => Rejections strict env r a q i kind rows w t
  | .values xs => Results strict env r a q i xs w t
  | .spread => Both strict r a i w t q

theorem run (strict : Bool) (env : CalendarId.Host) (h : Context r a q i w) {b : Script}
    (ok : legal q b = true) : ∃ t, Run strict env r a q i w t b ∧ w.extendsHeap t := by
  cases b with
  | once x => exact success strict env h ok
  | again x y =>
    rw [legal,Bool.and_eq_true] at ok
    obtain ⟨u,yes,wu⟩ := success strict env h ok.1
    obtain ⟨t,no,ut⟩ := throws strict (h.more wu) (.unavailable (CalendarInput.denied ok.2 env))
    exact ⟨_,⟨reassigned _ _ _,_,yes,no⟩,World.append wu ut⟩
  | bad kind rows => exact rejections strict env h ok
  | values xs => exact results strict env h ok
  | spread => exact repeated strict h ok

def Executed (strict : Bool) (env : CalendarId.Host) (r : Realm) (a : Intrinsics) (p : Program)
    (w t : World S) :=
  ∃ i u, TemporalFuture.Setup r w p.route.site.binding i u ∧ Context r a p.route i u ∧
    Run strict env r a p.route i u t p.script ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  Checked p ∧ ∀ (S : Type) (env : CalendarId.Host) (r : Realm) (a : Intrinsics)
    (w : World S), Live r a p.route w → ∃ t, Executed strict env r a p w t

variable {p : Program}

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  have good := checked ok
  refine ⟨good,?_⟩
  intro S env r a w h
  obtain ⟨i,u,start,ready,wu⟩ := TemporalFuture.setup h.fn good.site
  have ctx : Context r a p.route i u := ⟨h.more wu,ready,good.site⟩
  obtain ⟨t,finish,ut⟩ := run strict env ctx good.legal
  exact ⟨_,_,_,start,ctx,finish,World.append wu ut⟩

theorem realized (ok : Verified strict p) (env : CalendarId.Host) :
    ∃ t, Executed strict env Example.realm Example.extra p (Example.world p.route) t :=
  ok.2 _ _ _ _ _ (Example.live p.route)

end JsProof.Test262.TemporalCalendarInput
