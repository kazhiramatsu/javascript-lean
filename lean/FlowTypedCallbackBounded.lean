import FlowTypedCallbackTrace

/-! Only the optional bridge to the shared array-index scanner needs a
32-bit index bound. Every position is represented by a canonical key. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Callback.Typed
open Profile (Store)
open Objects.ArrayCallback (Event Progress Control Trail Transition nextStep)
open Objects.TypedArrays.Callback (Traversal)
open Observation (exit record)
variable {S F : Type}

variable {body : Entry.Body S F} {fn : F} {q : Method S} {read : Read S}
  {h t : Store S} {p : Progress} {pos : Nat} {out : Trail S}
  {v : Val} {result : Objects.Completion Control}

theorem tick (bound : q.length ≤ Objects.Arrays.maxLength) (active : pos < q.length)
    (get : q.hooks.get h (q.index pos) = some v)
    (applied : q.loop.present h p (q.index pos) v = some (result,t)) :
    q.loop.tick h p pos = some ⟨q.event p (q.index pos) v,result,t⟩ := by
  apply Objects.ArrayCallback.tick_iff.mpr
  refine ⟨(.normal (some v),h),?_,applied,rfl⟩
  change q.loop.probe h (q.index pos) = _
  rw [Objects.TypedArrays.Callback.direct (q := q)
    (Nat.lt_of_lt_of_le (Objects.TypedArrays.Callback.in_bounds active) bound),get]
  rfl

theorem scans (bound : q.length ≤ Objects.Arrays.maxLength)
    (ran : Traversal q h p pos out) : Objects.ArrayCallback.Visits q.loop h p pos out := by
  induction ran with
  | done past => exact .done past
  | stop active get applied e => exact .stop active (tick bound active get applied) e
  | more active get applied e _ ih => exact .more active (tick bound active get applied) e ih

theorem run_iff (ok : Supports body fn read q) (bound : q.length ≤ Objects.Arrays.maxLength) :
    Trace body fn read q h out ↔ q.run h = some out := by
  rw [trace_iff ok]
  exact ⟨fun ran => (scans bound ran).full,
    fun ran => (Objects.TypedArrays.Callback.checked bound ran).1⟩

end JsProof.Flow.Callback.Typed
