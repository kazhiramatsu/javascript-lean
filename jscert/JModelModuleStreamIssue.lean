import FlowDynamicActiveRequest
import Test262DynamicStreams

/-!
Issuing a literal advances the promise table and appends a host request.
This phase precedes array iteration. Keep duplicate paths with separate
capabilities and allow a prefix to be followed by another import list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.StreamIssue
open Test262 Test262.DynamicStreams
open DynamicActive (Batch)
open DynamicActiveComposition (Code capability capability_eq)
open Flow (Runs)
open Flow.Linear (machine effect)

variable {W : Type} {p : Paths} {s t : Batch} {x y : W} {xs ys : List Source}

def emit (p : Paths) : List Source → Code W Unit
  | [] => .done ()
  | a :: rest =>
    (capability (.literal (a.path p)) false).bind fun _ => emit p rest

theorem emit_eq : effect (emit p xs) (x,s) =
    (issue p s xs).map (fun u => ((),x,u)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [emit,Flow.Linear.sequence,capability_eq,issue,(submitted (a.path p) s).1]
    exact ih (s := (DynamicActive.submit (.literal (a.path p)) s).2)

theorem issued_iff : Runs machine (emit p xs) (x,s) () (y,t) ↔
    x = y ∧ issue p s xs = some t := by
  rw [Flow.Linear.runs_iff,emit_eq]
  cases issue p s xs with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h.2⟩
  | some u =>
    exact ⟨fun h => by cases h; exact ⟨rfl,rfl⟩,
      fun ⟨eq,h⟩ => by cases eq; cases h; rfl⟩

theorem append : Runs machine (emit p (xs ++ ys)) (x,s) () (y,t) ↔
    ∃ u, Runs machine (emit p xs) (x,s) () (x,u) ∧
      Runs machine (emit p ys) (x,u) () (y,t) := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro h; exact ⟨s,.done,h⟩
    · rintro ⟨u,first,rest⟩
      have eq := (issued_iff.mp first).2
      cases eq
      exact rest
  | cons a xs ih =>
    have head {s t : Batch} {z : W} {l : List Source} :
        Runs machine (emit p (a::l)) (x,s) () (z,t) ↔
          Runs machine (emit p l) (x,(DynamicActive.submit (.literal (a.path p)) s).2) () (z,t) := by
      rw [Flow.Linear.runs_iff,emit,Flow.Linear.sequence,capability_eq,Flow.Linear.runs_iff]
      rfl
    rw [List.cons_append,head,ih]
    exact exists_congr fun _ => and_congr head.symm Iff.rfl

theorem size (ran : Runs machine (emit p xs) (x,s) () (y,t)) :
    t.tasks.fresh = s.tasks.fresh + xs.length ∧
      t.requests.length = s.requests.length + xs.length := by
  induction xs generalizing s with
  | nil =>
    have eq := (issued_iff.mp ran).2
    cases eq
    exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    rw [Flow.Linear.runs_iff,emit,Flow.Linear.sequence,capability_eq] at ran
    let u := (DynamicActive.submit (.literal (a.path p)) s).2
    have step := ih (s := u) (Flow.Linear.runs_iff.mpr ran)
    rw [step.1,step.2,List.length_cons]
    have n : u.tasks.fresh = s.tasks.fresh + 1 := rfl
    have m : u.requests.length = s.requests.length + 1 := by
      change (s.requests ++ [_]).length = _
      rw [List.length_append]
      rfl
    rw [n,m,Nat.add_assoc,Nat.add_assoc,Nat.add_comm 1 xs.length]
    exact ⟨rfl,rfl⟩

end JsProof.JSCert.Registered.StreamIssue
