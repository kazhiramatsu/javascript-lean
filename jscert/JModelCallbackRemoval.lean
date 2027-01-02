import JModelCallbackPost
import Test262ArrayDelete
import Test262ArrayHolder

/-!
A deletion can happen inside a callback or after the traversal has
finished. Observe those separately. The holder case distinguishes an
identifier resolved to the original argument from an outer binding and
uses the actual call-site heap when checking the untouched object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CallbackRemoval
open Test262 CallbackSegment
open Objects.ArrayCallback (Trail)
open IteratorCells (Memory)
open IteratorCells.Id (source arrayProto)
open GeneratorMeta (key unpack)
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {helper mode : Bool} {src : String} {tr : Trail IteratorCells.State} {z : Memory}

namespace Delete
open Test262.ArrayDelete

def Seen (p : ArrayDelete.Program) (tr : Trail IteratorCells.State) (z : Memory) :=
  ∃ h, p.setup = some h ∧ ArrayPrepare.available p.method h source = true ∧
    Followed (ops p) h (request p) p.input.size (fun tr => cleanup tr.heap p.prototypeSlot) tr z ∧
    (∀ i v, p.prototypeSlot = some (i,v) →
      Objects.Deletion.Removed tr.heap arrayProto (Objects.Assign.indexKey i) (.normal true,z)) ∧
    observed p tr z = true ∧
    (p.goal = .noSeed → tr.result = .typeError ∧ ∀ ev ∈ tr.events, ev.call = none)

theorem seen_iff {p} : Seen p tr z ↔ Complete p (tr,z) := by
  constructor
  · rintro ⟨h,setup,available,run,_,yes,seed⟩
    obtain ⟨traced,clean⟩ := follow_iff.mp run
    obtain ⟨exec,cap⟩ := bounded_iff.mp traced
    exact ⟨h,setup,available,exec,cap,clean,yes,seed⟩
  · rintro ⟨h,setup,available,exec,cap,clean,yes,seed⟩
    refine ⟨h,setup,available,follow_iff.mpr ⟨bounded_iff.mpr ⟨exec,cap⟩,clean⟩,?_,yes,seed⟩
    intro i v slot
    rw [slot] at clean
    exact (erased clean).2

theorem site {p} {xs ev ys fn} (ok : Seen p tr z)
    (atEvent : tr.events = xs ++ ev :: ys) (sent : ev.call = some fn) :
    ∃ h, p.setup = some h ∧ ∃ hit : Site (ops p) h (request p) tr xs ev ys,
    ∃ x prior t out,
      hit.loop.probe hit.live ev.index = some (.normal (some x),prior) ∧
      ((enabled prior p.body.action = some true ∧ Removed prior p.body.keys t) ∨
       (enabled prior p.body.action = some false ∧ t = prior)) ∧
      answer t fn.args p.body.action = some out ∧ invoke p.body prior fn = some out := by
  obtain ⟨h,setup,_,run,_⟩ := ok
  obtain ⟨hit⟩ := (follow_iff.mp run).1.whole.at_event atEvent
  obtain ⟨x,before,result,finish,probe,_,body,_⟩ := hit.invoked sent
  obtain ⟨_,t,actions,done⟩ := invoke_order (cb := p.body) body
  exact ⟨h,setup,hit,x,before,t,_,probe,actions,done,body⟩

theorem file : Pass helper mode src ↔ Accepted sys s lexAll parse mode src
    (fun p => helper = false ∧ ∃ tr z, Seen p tr z) := by
  rw [accepted_iff]
  refine exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨_,_⟩,ok⟩; exact ⟨_,_,seen_iff.mpr ok⟩
  · rintro ⟨_,_,ok⟩; exact ⟨_,seen_iff.mp ok⟩

end Delete

namespace Holder
open Test262.ArrayHolder

def Seen (p : ArrayHolder.Program) (tr : Trail IteratorCells.State) (z : Memory) :=
  ∃ h, p.setup = some h ∧ resolve p h = some source ∧
    Objects.Get IteratorCells.invoke h holder (key p.home.property) (.object holder)
      h.nodes.length (.normal (.object source),h) ∧
    Followed (ops p source) h (request p source) p.home.items.length (observe p) tr z ∧
    ∀ ev ∈ tr.events, ∀ fn, ev.call = some fn → Deleted p.body source fn

theorem seen_iff {p} : Seen p tr z ↔ Complete p (tr,z) := by
  constructor
  · rintro ⟨h,setup,found,_,run,calls⟩
    obtain ⟨traced,goal⟩ := follow_iff.mp run
    obtain ⟨exec,cap⟩ := bounded_iff.mp traced
    exact ⟨h,setup,found,exec,cap,goal,calls⟩
  · rintro ⟨h,setup,found,exec,cap,goal,calls⟩
    exact ⟨h,setup,found,(resolved found).2.1,
      follow_iff.mpr ⟨bounded_iff.mpr ⟨exec,cap⟩,goal⟩,calls⟩

theorem site {p} {xs ev ys fn} (ok : Seen p tr z)
    (atEvent : tr.events = xs ++ ev :: ys) (sent : ev.call = some fn) :
    ∃ h, p.setup = some h ∧ ∃ hit : Site (ops p source) h (request p source) tr xs ev ys,
    ∃ x prior t out, hit.loop.probe hit.live ev.index = some (.normal (some x),prior) ∧
      Objects.Deletion.Removed prior (p.body.receiver source) (key p.body.property) (.normal true,t) ∧
      (∀ i, i ≠ p.body.receiver source → t.node i = prior.node i) ∧
      answer p.body.response t fn.args = some out ∧ invoke p.body source prior fn = some out := by
  obtain ⟨h,setup,_,_,run,_⟩ := ok
  obtain ⟨hit⟩ := (follow_iff.mp run).1.whole.at_event atEvent
  obtain ⟨x,before,result,finish,probe,_,body,_⟩ := hit.invoked sent
  change invoke p.body source before fn = some (result,finish) at body
  obtain ⟨_,_,rest⟩ := unpack body
  obtain ⟨⟨status,t⟩,removed,last⟩ := unpack rest
  have del : Objects.Deletion.Removed before (p.body.receiver source)
      (key p.body.property) (.normal true,t) := by
    obtain ⟨⟨c,_⟩,_,done⟩ := unpack removed
    cases c with
    | normal b => cases b <;> cases done; exact IteratorMutate.erased removed
    | _ => cases done
  exact ⟨h,setup,hit,x,before,t,_,probe,del,fun _ diff => (del.frame diff).1,last,body⟩

theorem file : Pass helper mode src ↔ Accepted sys s lexAll parse mode src
    (fun p => helper = false ∧ ∃ tr z, Seen p tr z) := by
  rw [accepted_iff]
  refine exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨_,_⟩,ok⟩; exact ⟨_,_,seen_iff.mpr ok⟩
  · rintro ⟨_,_,ok⟩; exact ⟨_,seen_iff.mp ok⟩

end Holder
end JsProof.JSCert.Registered.CallbackRemoval
