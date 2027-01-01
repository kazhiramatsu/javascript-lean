import FlowTypedCallbackPosition

/-! The remaining count is the exact suffix of the initial typed-array
length. An abrupt callback, a failing write or a short circuit returns
its current heap without sending a later request. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Callback.Typed
open Profile (Store)
open Objects.ArrayCallback (Event Progress Control Trail Transition nextStep)
open Objects.TypedArrays.Callback (Traversal)
open Observation (exit record)
variable {S F : Type}

def walk (fn : F) (read : Read S) (q : Method S) (p : Progress) (pos : Nat) :
    Nat → Entry.Code S F (Objects.Completion Val)
  | 0 => .done (q.loop.finish p)
  | n+1 => (position fn read q p pos).bind fun result =>
    match nextStep result with
    | .finish answer => .done answer
    | .advance p' => walk fn read q p' (pos+1) n

variable {body : Entry.Body S F} {fn : F} {q : Method S} {read : Read S}
  {p : Progress} {h : Store S} {t : Profile.State S} {pos n : Nat}
  {log : List Event} {answer : Objects.Completion Val}

theorem walk_sound (ok : Supports body fn read q) (window : pos + n = q.length)
    (run : Runs (Entry.machine body) (walk fn read q p pos n) ⟨h,log⟩ answer t) :
    ∃ out, Traversal q h p pos out ∧ out.result = answer ∧
      t = ⟨out.heap,out.events.reverse ++ log⟩ := by
  induction n generalizing pos h log p with
  | zero =>
    rw [walk] at run
    cases run
    exact ⟨_,.done (Nat.not_lt_of_ge (Nat.le_of_eq window.symm)),rfl,rfl⟩
  | succ n ih =>
    have inside : pos < q.length := by
      rw [← window]
      exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    rw [walk,Runs.bind_iff] at run
    obtain ⟨result,u,first,last⟩ := run
    obtain ⟨v,z,seen,called,rfl⟩ := (position_iff ok inside).mp first
    cases e : nextStep result with
    | finish out =>
      rw [e] at last
      cases last
      exact ⟨_,.stop inside seen called e,rfl,rfl⟩
    | advance p' =>
      rw [e] at last
      have rest : pos+1+n = q.length := by rw [Nat.succ_add]; exact window
      obtain ⟨out,ran,same,post⟩ := ih rest last
      refine ⟨_,.more inside seen called e ran,same,?_⟩
      rw [post]
      dsimp only [Trail.prepend]
      rw [List.reverse_cons,List.append_assoc]; rfl

theorem walk_complete (ok : Supports body fn read q) (window : pos + n = q.length)
    {out : Trail S} (run : Traversal q h p pos out) :
    Runs (Entry.machine body) (walk fn read q p pos n) ⟨h,log⟩ out.result
      ⟨out.heap,out.events.reverse ++ log⟩ := by
  induction run generalizing n log with
  | done past =>
    cases n with
    | zero => exact .done
    | succ _ =>
      rw [← window] at past
      exact False.elim (past (Nat.lt_succ_of_le (Nat.le_add_right _ _)))
  | stop inside got called halt =>
    cases n with
    | zero => exact False.elim ((Nat.ne_of_lt inside) window)
    | succ n =>
      rw [walk,Runs.bind_iff]
      refine ⟨_,_,(position_iff ok inside).mpr ⟨_,_,got,called,rfl⟩,?_⟩
      rw [halt]; exact .done
  | more inside got called advance _ ih =>
    cases n with
    | zero => exact False.elim ((Nat.ne_of_lt inside) window)
    | succ n =>
      rw [walk,Runs.bind_iff]
      refine ⟨_,_,(position_iff ok inside).mpr ⟨_,_,got,called,rfl⟩,?_⟩
      rw [advance]
      dsimp only [Trail.prepend]
      rw [List.reverse_cons,List.append_assoc]
      exact ih (by rw [Nat.succ_add]; exact window)

end JsProof.Flow.Callback.Typed
