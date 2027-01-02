import JModelCallbackPost
import Test262ArrayCreated
import Test262ArrayLive

/-!
Distinguish checks of the returned collection from mutations of the
receiver while scanning. Reads, descriptor inspection and writes in
the postlude share the heap delivered by the callback VM.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CallbackResult
open Test262 CallbackSegment
open Objects.ArrayCallback (Trail)
open IteratorCells (Memory)
open IteratorCells.Id (source global root)
open Objects.Assign (indexKey)
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {helper mode : Bool} {src : String} {tr : Trail IteratorCells.State} {z : Memory}

namespace Created
open Test262.ArrayCreated

def Seen (p : ArrayCreated.Program) (tr : Trail IteratorCells.State) (z : Memory) :=
  ArrayCreated.start p = true ∧
  Followed (ops p) p.initial (request p) p.input.size (ArrayCreated.finish p) tr z

theorem seen_iff {p} : Seen p tr z ↔ Complete p (tr,z) := by
  constructor
  · rintro ⟨ready,run⟩
    obtain ⟨first,last⟩ := follow_iff.mp run
    obtain ⟨exec,cap⟩ := bounded_iff.mp first
    exact ⟨ready,exec,cap,finish_iff.mp last⟩
  · rintro ⟨ready,exec,cap,goal⟩
    exact ⟨ready,follow_iff.mpr ⟨bounded_iff.mpr ⟨exec,cap⟩,finish_iff.mpr goal⟩⟩

theorem returned {p} (ok : Seen p tr z) :
    ∃ i, tr.result = .normal (.object i) ∧ tr.heap.extra.bad = false ∧
      p.goal.run tr.heap i = some z :=
  finish_iff.mp (follow_iff.mp ok.2).2

theorem descriptor {p n k f} (ok : Seen p tr z) (goal : p.goal = .descriptor n k f) :
    ∃ i o d j, tr.result = .normal (.object i) ∧ tr.heap.node i = some o ∧
      o.own (indexKey k) = some d ∧ j ≠ i ∧ IntrinsicOwn.Fresh tr.heap z root j d ∧
      f.check z j = true := by
  obtain ⟨i,returned,_,ran⟩ := returned ok
  rw [goal] at ran
  obtain ⟨_,o,d,j,_,_,node,field,fresh,built,checked⟩ := described ran
  exact ⟨i,o,d,j,returned,node,field,fresh,built,checked⟩

theorem deletion {p k} (ok : Seen p tr z) (goal : p.goal = .remove k) :
    ∃ i v, tr.result = .normal (.object i) ∧
      Objects.Get IteratorCells.invoke tr.heap i (indexKey k) (.object i)
        tr.heap.nodes.length (.normal v,tr.heap) ∧ Properties.same v .undef = false ∧
      Objects.Deletion.Removed tr.heap i (indexKey k) (.normal true,z) ∧
      Objects.Get IteratorCells.invoke z i (indexKey k) (.object i) z.nodes.length (.normal .undef,z) := by
  obtain ⟨i,returned,_,ran⟩ := returned ok
  rw [goal] at ran
  obtain ⟨v,seen⟩ := removed ran
  exact ⟨i,v,returned,seen⟩

theorem file : Pass helper mode src ↔ Accepted sys s lexAll parse mode src
    (fun p => helper = false ∧ ∃ tr z, Seen p tr z) := by
  rw [accepted_iff]
  refine exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨_,_⟩,ok⟩; exact ⟨_,_,seen_iff.mpr ok⟩
  · rintro ⟨_,_,ok⟩; exact ⟨_,seen_iff.mp ok⟩

end Created

namespace Live
open Test262.ArrayLive

def Seen (p : ArrayLive.Program) (tr : Trail IteratorCells.State) (z : Memory) :=
  ∃ h, p.setup = some h ∧ ArrayPrepare.available p.method h source = true ∧
    Followed (ops p) h (request p) p.items.length (ArrayLive.finish p) tr z ∧
    ∀ ev ∈ tr.events, ∀ fn, ev.call = some fn → Objects.ArrayCallback.LastArgument fn source ∧
      ∃ prior result, invoke p.action prior fn = some result

theorem seen_iff {p} : Seen p tr z ↔ Complete p (tr,z) := by
  constructor
  · rintro ⟨h,setup,found,run,calls⟩
    obtain ⟨first,last⟩ := follow_iff.mp run
    obtain ⟨exec,cap⟩ := bounded_iff.mp first
    exact ⟨h,setup,found,exec,cap,last,calls⟩
  · rintro ⟨h,setup,found,exec,cap,last,calls⟩
    exact ⟨h,setup,found,follow_iff.mpr ⟨bounded_iff.mpr ⟨exec,cap⟩,last⟩,calls⟩

theorem returned {p} (ok : Seen p tr z) :
    ∃ v, tr.result = .normal v ∧ tr.heap.extra.bad = false ∧
      saveResult p.action tr.heap v = some z ∧ p.goal.check z v = true := by
  obtain ⟨_,_,_,run,_⟩ := ok
  have ran := (follow_iff.mp run).2
  cases hit : tr.result <;> rw [ArrayLive.finish,hit] at ran
  · obtain ⟨_,good,rest⟩ := GeneratorMeta.unpack ran
    obtain ⟨_,wrote,next⟩ := GeneratorMeta.unpack rest
    obtain ⟨_,seen,done⟩ := GeneratorMeta.unpack next
    cases done
    exact ⟨_,rfl,(by simpa only [Bool.not_eq_true'] using GeneratorMeta.guarded good),wrote,GeneratorMeta.guarded seen⟩
  all_goals cases ran

theorem saved_value {p c} (ok : Seen p tr z) (mark : p.action = .mark c)
    (writes : c.answer.isSome = true) :
    ∃ v, tr.result = .normal v ∧ Objects.Set IteratorCells.invoke tr.heap global valKey v
      (.object global) tr.heap.nodes.length (.normal true,z) ∧ p.goal.check z v = true := by
  obtain ⟨v,normal,_,put,read⟩ := returned ok
  rw [mark] at put
  exact ⟨v,normal,saved put writes,read⟩

theorem file : Pass helper mode src ↔ Accepted sys s lexAll parse mode src
    (fun p => helper = false ∧ ∃ tr z, Seen p tr z) := by
  rw [accepted_iff]
  refine exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨_,_⟩,ok⟩; exact ⟨_,_,seen_iff.mpr ok⟩
  · rintro ⟨_,_,ok⟩; exact ⟨_,seen_iff.mp ok⟩

end Live
end JsProof.JSCert.Registered.CallbackResult
