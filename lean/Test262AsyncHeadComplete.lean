import Test262AsyncHeadPull

/-!
The induction ranges over all remaining elements, including an empty
array. No bound on array length occurs in the semantic argument. The
source parser separately restricts actual arrays and numeric literals.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncHead
open AsyncEdge (Drains Total)

theorem drain (p : Program) (todo : List Nat) {past : List Nat} {s : Tasks} {id : Nat}
    (split : p.values = past ++ todo) (h : Armed s id todo.head?) :
    Drains p.driver (waiting s id past todo) (todo.length * 2 + 4) (final p) := by
  induction todo generalizing past s id with
  | nil =>
    rw [List.append_nil] at split
    subst past
    have watch : Watching (resumeQueue s id none) := h.resuming
    apply Drains.next h.queue (unwrap_job p p.values [] h)
    apply Drains.next (js := []) rfl (end_job p watch)
    exact finish p watch
  | cons a xs ih =>
    let q := clear (resumeQueue s id (some a))
    have watch : Watching (resumeQueue s id (some a)) := h.resuming
    have armed : Armed (arm q xs.head?) q.fresh xs.head? :=
      arm_fresh watch.clear rfl xs.head?
    have rest : p.values = (past ++ [a]) ++ xs := by
      rw [List.append_assoc]
      exact split
    rw [List.length_cons,Nat.succ_mul]
    apply Drains.next h.queue (unwrap_job p past (a :: xs) h)
    apply Drains.next (js := []) rfl (advance_job p past a xs)
    exact ih rest armed

theorem total (p : Program) : Total p.driver p.budget (final p) :=
  ⟨_,launched p,drain p p.values (past := []) rfl (initial_armed _)⟩

theorem complete {p : Program} (safe : p.SafeInput) :
    (p.driver.Passes ↔ p.values.getLast? = p.expected) ∧
    (p.check = true ↔ p.values.getLast? = p.expected) :=
  ⟨(total p).passes_iff.trans (acceptance_iff safe),
    (total p).check_iff.trans (acceptance_iff safe)⟩

theorem from_last {src header body : String} {tokens : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok tokens) (parsed : parse tokens = some p)
    (correct : p.values.getLast? = p.expected) (strict : Bool) :
    Pass strict (script strict src) :=
  pass bind comment tokenized parsed ((complete (parse_safe parsed)).2.mpr correct) strict

end JsProof.Test262.AsyncHead
