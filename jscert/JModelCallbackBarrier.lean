import JModelCallbackEvent
import Test262ArrayBarrier

/-!
A failed indexed read is terminal. It leaves no callback or later
probe, but keeps the effects that occurred while obtaining the slot.
Compare a sloppy assignment and a strict control from a shared setup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CallbackSegment
open Objects.ArrayCallback
variable {S : Type} {ops : Ops S} {h : Objects.Heap S} {r : Request}
  {out : Trail S} {ev : Event} {xs ys : List Event}

theorem Site.probe_error (hit : Site ops h r out xs ev ys) (failed : ev.slot = .typeError) :
    out.result = .typeError ∧ ev.call = none ∧ ys = [] ∧
      hit.loop.probe hit.live ev.index = some (.typeError,out.heap) := by
  obtain ⟨⟨slot,t⟩,probe,used,seen⟩ := tick_iff.mp hit.ran
  have fields := hit.observed.symm.trans seen
  have error : slot = .typeError := (congrArg Event.slot fields).symm.trans failed
  cases error
  have pair : (.typeError,t) = (hit.turn.result,hit.turn.heap) := Option.some.inj used
  have done : nextStep hit.turn.result = .finish .typeError := by
    rw [← show Objects.Completion.typeError = hit.turn.result from congrArg Prod.fst pair]
    rfl
  obtain ⟨stopped,heap,empty⟩ := hit.last done
  refine ⟨stopped,?_,empty,?_⟩
  · rw [fields]; rfl
  · rw [show ev.index = hit.loop.window.index xs.length from congrArg Event.index fields,heap,← show t = hit.turn.heap from congrArg Prod.snd pair]
    exact probe

theorem occurrence (mem : ev ∈ xs) : ∃ pre post, xs = pre ++ ev :: post := by
  induction mem with
  | head => exact ⟨[],_,rfl⟩
  | tail a _ ih =>
    obtain ⟨pre,post,rfl⟩ := ih
    exact ⟨a::pre,post,rfl⟩

end JsProof.JSCert.Registered.CallbackSegment

namespace JsProof.JSCert.Registered.CallbackBarrier
open Test262 CallbackSegment Test262.ArrayBarrier
open GeneratorMeta (key num)
open Objects.ArrayCallback (Trail)
open IteratorCells.Id (source control)
open ArrayThis (methodName methodId)
variable {p : ArrayBarrier.Program} {a b : Trail Phase}

def Paired (p : ArrayBarrier.Program) (a b : Trail Phase) :=
  ∃ h, p.setup = some h ∧
    Objects.Get (ArrayBarrier.call p.defs false) h source (key (methodName p.method))
      (.object source) h.nodes.length (.normal (.object methodId),h) ∧
    Whole (ops p false) h (request p) a ∧ Seen p a ∧
    Whole (ops p true) h (request p) b ∧ Stopped p.defs b ∧
    ∃ pre ev, ev.index = p.defs.trigger ∧ ev.slot = .typeError ∧ ev.call = none ∧
      ∃ last : Site (ops p true) h (request p) b pre ev [],
        last.loop.probe last.live ev.index = some (.typeError,b.heap)

theorem paired_iff : Paired p a b ↔ Complete p a b := by
  constructor
  · rintro ⟨h,ready,read,normal,observed,strict,failed,_⟩
    exact ⟨h,ready,read,whole_iff.mp normal,observed,whole_iff.mp strict,failed⟩
  · rintro ⟨h,ready,read,normal,observed,strict,failed⟩
    have run := whole_iff.mpr strict
    refine ⟨h,ready,read,whole_iff.mpr normal,observed,run,failed,?_⟩
    obtain ⟨_,_,_,_,ev,mem,index,error,_⟩ := failed
    obtain ⟨pre,post,order⟩ := occurrence mem
    obtain ⟨last⟩ := run.at_event order
    obtain ⟨_,uncalled,done,probe⟩ := last.probe_error error
    cases done
    exact ⟨pre,ev,index,error,uncalled,last,probe⟩

theorem retained (ok : Paired p a b) :
    ∃ (s : Snapshot) (o : Objects.Object), a.heap.extra = .consumed s ∧
      s.n = p.defs.requested ∧ s.after.node source = some o ∧
      Objects.Arrays.lengthOf o = some (p.defs.fixed+1,true) ∧
      o.own (Objects.Assign.indexKey p.defs.fixed) = some (.accessor (some control) none true false) ∧
      (∀ m : Objects.Arrays.SetLength.Methods Unit,
        Objects.Arrays.SetLength.Invoked m source (.assign false (num s.n)) s.before
          (.normal (num s.n),s.after) ∧
        Objects.Arrays.SetLength.Invoked m source (.assign true (num s.n)) s.before
          (.typeError,s.after)) ∧ b.result = .typeError := by
  obtain ⟨s,o,phase,n,node,len,keep,assign,error,_⟩ := partial_effect (paired_iff.mp ok)
  exact ⟨s,o,phase,n,node,len,keep,assign,error⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode : Option Bool}
    {strict : Bool} {src : String} :
    Pass mode strict src ↔ mode = some strict ∧ strict = false ∧
      Accepted sys s lexAll parse strict src (fun p => mode = some false ∧ ∃ a b, Paired p a b) := by
  rw [accepted_iff]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ =>
        exists_congr fun _ => paired_iff.symm

end JsProof.JSCert.Registered.CallbackBarrier
