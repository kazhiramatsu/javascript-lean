import Test262TemporalCalendarClockRealm

/-!
Construct the input array before calling the static method. Read its
length in the resulting heap and preserve access through every later
allocation. The callback always receives the string at the current index.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarClock
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open TemporalCalendarInput (Route Intrinsics Context)
open TemporalTypes (Bag Clean order scan)
open TemporalFactoryOption (FromFields fields)
open Objects.Temporal.CalendarInput (usesISO)

variable {S : Type} {r : Realm} {w z u t : World S} {a : Intrinsics}
  {fn i j : ObjectId} {strict : Bool} {p : Program} {v : Payload}

open TemporalInfinity (Along Series elements element)
open TemporalCalendarInput (Success success)

def Executed (strict : Bool) (env : CalendarId.Host) (r : Realm) (a : Intrinsics)
    (fn : ObjectId) (p : Program) (w t : World S) :=
  ∃ j z i u, TemporalTypes.Literal r w (p.tests.map text) j z ∧
    Factory strict r fn p z i u ∧ Context r a (route p) i u ∧
    TemporalCalendar.Length u j p.tests.length ∧
    Series (Success strict env r a (route p) i) (element text j p.tests.length) u 0 p.tests t ∧
    w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  Checked p ∧ ∀ (S : Type) (env : CalendarId.Host) (r : Realm) (a : Intrinsics)
    (fn : ObjectId) (w : World S), Live r a fn p w → ∃ t, Executed strict env r a fn p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  have good := checked ok
  refine ⟨good,?_⟩
  intro S env r a fn w live
  have small : (p.tests.map text).length ≤ Arrays.maxLength := by
    rw [List.length_map]; exact good.small
  obtain ⟨j,z,arr,avail,wz⟩ := TemporalTypes.literal r w small
  obtain ⟨i,u,factory,ctx,zu⟩ := instanceValue strict (live.more wz) good
  have each : Along (Success strict env r a (route p) i) p.tests u :=
    fun s mem _ more => success strict env (ctx.more more) (good.all s mem)
  rw [List.length_map] at avail
  obtain ⟨t,steps,ut⟩ := elements (view := text) each (avail.later zu)
  exact ⟨_,_,_,_,_,arr,factory,ctx,(avail.2 u zu).1,steps,World.append wz (World.append zu ut)⟩

theorem realized (h : Verified strict p) (env : CalendarId.Host) :
    ∃ t, Executed strict env Example.realm TemporalCalendarInput.Example.extra
      11 p (Example.world p) t :=
  h.2 _ _ _ _ _ _ (Example.live p)

end JsProof.Test262.TemporalCalendarClock
