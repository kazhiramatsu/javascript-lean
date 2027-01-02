import JModelGeneratorRelease

/-!
The two next calls each add a request before subscribing the awaiting
client. The second call leaves a pending request and takes its snapshot
before the release promise settles.
-/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.GeneratorRelease
open Test262 AsyncDelivery GeneratorResource
open Flow.Linear (Code effect fetch)
open ModuleResource (Mode)

def start (m : Mode) (b : Bool) : Code Actor Unit :=
  let fresh : Actor := {fr:=initial m.symbol b}
  .write fresh <|
  AsyncDelivery.proceed fresh.alloc.alloc.mark fun s =>
  AsyncDelivery.proceed s.issue fun t =>
  fetch (capture m.kind t.fr) fun acquired =>
  .write {t with fr:=acquired} <|
  fetch (suspend .suspendAwait acquired) fun saved =>
  AsyncDelivery.proceed (({t.alloc with fr:=saved} : Actor).settle t.fresh undefined) fun u =>
  AsyncDelivery.proceed (u.listen t.fresh .yielded) fun v =>
  AsyncDelivery.proceed (v.listen s.fresh (.first s.fresh)) fun w =>
  commit (w.alloc.listen mainId (.report w.fresh))

theorem launch (m : Mode) (b : Bool) (seed : Actor) :
    effect (start m b) seed = (GeneratorResource.begin m b).map (Prod.mk ()) := by
  rw [start,effect,GeneratorResource.begin]
  repeat' (first | rw [through] | rw [Flow.Linear.lookup] | rw [effect] | apply chain; intro)
  exact committed _ _

def second : Code Actor Unit :=
  .read fun s =>
  AsyncDelivery.proceed s.mark fun h =>
  AsyncDelivery.proceed h.issue fun t =>
  fetch (suspend .suspendAwait t.fr) fun saved =>
  AsyncDelivery.proceed (({t with fr:=saved} : Actor).listen releaseId .released) fun u =>
  AsyncDelivery.proceed u.mark fun v =>
  AsyncDelivery.proceed (v.settle releaseId undefined) fun w =>
  commit (w.listen h.fresh (.last h.fresh))

theorem second_eq (s : Actor) :
    effect second s = (beginSecond s).map (Prod.mk ()) := by
  rw [second,effect,beginSecond]
  repeat' (first | rw [through] | rw [Flow.Linear.lookup] | apply chain; intro)
  exact committed _ _

end JsProof.JSCert.Registered.GeneratorRelease
