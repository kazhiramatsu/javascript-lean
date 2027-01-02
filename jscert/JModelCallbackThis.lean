import JModelCallbackPost
import JModelCallbackEvent
import Test262ArrayThis

/-!
The callback is dispatched exactly once. Relate the receiver binding
to the heap returned by the indexed probe at that very occurrence.
A function directive can override the caller's script mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CallbackThis
open Test262 CallbackSegment Test262.ArrayThis
open GeneratorMeta (key)
open IteratorCells (Memory)
open IteratorCells.Id (global source)
variable {p : ArrayThis.Program} {strict : Bool} {z : Memory}

def Seen (p : ArrayThis.Program) (strict : Bool) (z : Memory) :=
  ∃ h tr, p.setup = some h ∧
    Objects.Iteration.Indexed.read h source (key (methodName p.method)) = some (.object methodId) ∧
    Followed (ops p strict) h p.request 1 (accept p) tr z ∧
    ∃ ev fn, ev.call = some fn ∧
      ∃ site : Site (ops p strict) h p.request tr [] ev [],
      ∃ x before result finish,
        site.loop.probe site.live ev.index = some (.normal (some x),before) ∧
        site.loop.callFor site.state ev.index x = some fn ∧
        Bound p strict before fn (result,finish) ∧
        (fn.thisArg = .undef →
          runBody p before (if p.mode strict then .undef else .object global) = some (result,finish))

theorem seen_iff : Seen p strict z ↔ Complete p strict z := by
  constructor
  · rintro ⟨h,tr,ready,read,run,_⟩
    obtain ⟨calls,done⟩ := follow_iff.mp run
    exact ⟨h,tr,ready,⟨read,bounded_iff.mp calls⟩,ArrayThis.accepted_iff.mp done⟩
  · rintro ⟨h,tr,ready,⟨read,called⟩,done⟩
    have run := bounded_iff.mpr called
    obtain ⟨ev,fn,only,sent⟩ := done.called
    obtain ⟨site⟩ := run.whole.at_event (xs := []) (ys := []) (ev := ev) only
    obtain ⟨x,before,result,finish,probe,args,body,_⟩ := site.invoked sent
    have bound := (bound_iff (p := p) (strict := strict) (h := before) (fn := fn)
      (out := (result,finish))).mp body
    exact ⟨h,tr,ready,read,follow_iff.mpr ⟨run,ArrayThis.accepted_iff.mpr done⟩,ev,fn,sent,
      site,x,before,result,finish,probe,args,bound,fun empty => no_receiver empty bound⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode : Option Bool} {src : String} :
    Pass mode strict src ↔ (mode = none ∨ mode = some strict) ∧
      Registered.Accepted sys s lexAll parse strict src (fun p => mode = p.form.mode ∧
        ∀ m, mode = none ∨ mode = some m → ∃ z, Seen p m z) := by
  rw [Registered.accepted_iff]
  exact and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun _ => forall_congr' fun _ => exists_congr fun _ => seen_iff.symm

end JsProof.JSCert.Registered.CallbackThis
