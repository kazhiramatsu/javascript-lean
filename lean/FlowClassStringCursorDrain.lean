import FlowSeries
import ObjectStringIterator

/-! Drain an ECMAScript string iterator into a sequence of commands,
    sharing their effects. Each yield consumes at least one UTF-16 code
    unit, so one extra iteration suffices to observe done. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.StringCursor
open Objects.Strings.Iteration (Cursor resume Drains resume_iff)
open Values (Text)
variable {S Q R : Type} {m : System S Q R} {s t : S}
  {item : Text → Plan S Q R Unit} {c : Cursor} {n : Nat}

def walk (item : Text → Plan S Q R Unit) : Cursor → Nat → Plan S Q R Unit
  | _,0 => .blocked "iterator budget exhausted"
  | c,n+1 => .read fun _ =>
    match resume c with
    | ⟨none,_⟩ => .done ()
    | ⟨some x,after⟩ => (item x).bind fun _ => walk item after n

theorem walked (ran : Runs m (walk item c n) s () t) :
    ∃ xs, Drains c xs ∧ Runs m (Series.compile item xs) s () t := by
  induction n generalizing c s with
  | zero => cases ran
  | succ n ih =>
    rw [walk,Runs.read_iff] at ran
    cases step : resume c with
    | mk value after =>
      rw [step] at ran
      cases value with
      | none =>
        have advance := resume_iff.mp step
        have done := (advance.stable rfl).1
        exact ⟨[],.empty (done ▸ advance),ran⟩
      | some x =>
        obtain ⟨_,_,first,last⟩ := Runs.bind_iff.mp ran
        obtain ⟨xs,drain,more⟩ := ih last
        exact ⟨x::xs,.step (resume_iff.mp step) drain,Series.cons.mpr ⟨_,first,more⟩⟩

theorem enough (fit : c.remaining.length < n)
    (drained : Drains c xs) (ran : Runs m (Series.compile item xs) s () t) :
    Runs m (walk item c n) s () t := by
  induction drained generalizing s n with
  | empty done =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ fit).elim
    | succ =>
      rw [walk,Runs.read_iff,resume_iff.mpr done]
      exact ran
  | step first _ ih =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ fit).elim
    | succ =>
      rw [walk,Runs.read_iff,resume_iff.mpr first]
      obtain ⟨_,head,tail⟩ := Series.cons.mp ran
      exact .bind head (ih (Nat.lt_of_lt_of_le (first.shorter rfl) (Nat.le_of_lt_succ fit)) tail)

theorem walk_iff (fit : c.remaining.length < n) :
    Runs m (walk item c n) s () t ↔
      ∃ xs, Drains c xs ∧ Runs m (Series.compile item xs) s () t :=
  ⟨walked,fun ⟨_,drain,body⟩ => enough fit drain body⟩

end JsProof.Flow.StringCursor
