import FlowTypedCallbackLengthRun
import Test262TypedCallbackCount

/-! Count actual calls on a zero-initialized image. Map writes use a
separate counter in the shared typed callback engine. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackCountComposition
open TypedCallbackCount
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Callback.Count (Counter Job)
open TypedArrayFamily (Family Factory Features Visits visits_iff)
open TypedArrayIndex (Prepared)
open Flow.Callback.Typed (Trace trace_iff)
variable {fam : Family} {k : Element} {f : Factory} {le : Bool} {t : Trial}
  {mem : Objects.DataViews.Bytes}

def increment : Flow.Callback.Entry.Body Counter Job := fun job _ => .read fun h =>
  .write {h with extra := {h.extra with calls := h.extra.calls + 1}} (.done (.normal job.answer))

def cell (fam : Family) (n : Nat) (k : Element) (f : Factory) (le : Bool)
    (mem : Objects.DataViews.Bytes) : Flow.Callback.Typed.Read Counter :=
  fun _ i => some (((source fam n).snapshot k f le mem).value i)

theorem supported (ready : Prepared (source fam t.size) k f le mem) :
    Flow.Callback.Typed.Supports increment (t.job fam) (cell fam t.size k f le mem)
      (t.job fam).plan := by
  refine ⟨?_,fun _ _ => rfl⟩
  intro h i inside
  change i < t.size at inside
  change some (((source fam t.size).snapshot k f le mem).value i) =
    (if i < t.size then some (t.job fam).cell else none)
  rw [physical ready inside,ite_eq_left inside]; rfl

def Completed (fam : Family) (t : Trial) (k : Element) (f : Factory) (le : Bool) :=
  let j := t.job fam
  ∃ mem, TypedFill.Initialized (source fam t.size) k f le mem ∧
    (t.map = true → j.answer = .primitive (TypedCallback.FamilyZero fam) ∧
      TypedCallback.Realized k le (zeros fam t.size)) ∧
    Trace increment j (cell fam t.size k f le mem) j.plan (j.state 0) (j.done 0 t.size) ∧
    (j.done 0 t.size).heap.extra.calls = t.expected

theorem done_iff : Completed fam t k f le ↔ Done fam t k f le := by
  constructor
  · rintro ⟨bytes,init,mapped,run,observed⟩
    have ready := TypedFill.initialized_iff.mp init
    refine ⟨TypedCallbackLength.installation _ _ _,⟨bytes,ready,
      ready.length.trans (congrArg some (length fam t.size)),TypedCallback.lookup _ _,
      fun yes => ⟨TypedCallback.identity _ _,mapped yes⟩,?_⟩,
      (trace_iff (supported ready)).mp run,⟨observed,rfl⟩,?_⟩
    · intro event hit
      obtain ⟨inside,eq⟩ := seen hit
      refine ⟨eq,?_⟩
      rw [physical ready inside,eq]; rfl
    · have small := TypedCallbackLengthComposition.bounded
        (task := ⟨fam,zeros fam t.size,[]⟩) ready
      change (zeros fam t.size).length ≤ Objects.Arrays.maxLength at small
      rw [length] at small
      dsimp only
      intro n
      exact TypedCallbackLength.untouched (fun _ hit => Nat.lt_of_lt_of_le (seen hit).1 small) n
  · intro done
    obtain ⟨bytes,ready,_,_,mapped,_⟩ := done.allocated
    exact ⟨bytes,TypedFill.initialized_iff.mpr ready,fun yes => (mapped yes).2,
      (trace_iff (supported ready)).mpr done.visits,done.count.1⟩

end JsProof.Test262.TypedCallbackCountComposition
