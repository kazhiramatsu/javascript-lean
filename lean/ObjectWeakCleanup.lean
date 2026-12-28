import ObjectWeakSimulation

/-!
A later cleanup job is optional. Even if enqueued, each step is
implementation selected and removes the chosen cell before calling
the callback. The host call relation may update memory or throw.
This relation is separate from the synchronous Replay relation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Weak
open Values

abbrev HostCall := ObjectId → Value → List Value → Memory → Reply → Memory → Prop

inductive Choice (id : ObjectId) (s : Memory) : ObjectId → Value → Memory → Prop
  | selected {f v token before after}
      (slot : s.lookup id = some (.registry f (before ++ ⟨none,v,token⟩::after))) :
      Choice id s f v (put s id (.registry f (before ++ after)))

inductive Cleanup (call : HostCall) (id : ObjectId) : Memory → Reply → Memory → Prop
  | stop {s} : Cleanup call id s (.normal .undef) s
  | more {s t u z f v r value} : Choice id s f v t →
      call f .undef [v] t (.normal value) u → Cleanup call id u r z →
      Cleanup call id s r z
  | abrupt {s t u f v r} : Choice id s f v t → call f .undef [v] t r u →
      (∀ value, r ≠ .normal value) → Cleanup call id s r u

variable {s t u : Memory} {id f : ObjectId} {v : Value} {call : HostCall} {r : Reply}

theorem removed_first (ok : Choice id s f v t) :
    ∃ token a b, s.lookup id = some (.registry f (a ++ ⟨none,v,token⟩::b)) ∧
      t.lookup id = some (.registry f (a ++ b)) := by
  cases ok with
  | selected found => exact ⟨_,_,_,found,put_here _ _ _⟩

theorem no_choice (empty : ∀ f v t, ¬Choice id s f v t)
    (done : Cleanup call id s r u) : r = .normal .undef ∧ u = s := by
  cases done with
  | stop => exact ⟨rfl,rfl⟩
  | more selected _ _ | abrupt selected _ _ => exact False.elim (empty _ _ _ selected)

theorem empty_registry (slot : s.lookup id = some (.registry f []))
    (done : Cleanup call id s r u) : r = .normal .undef ∧ u = s := by
  refine no_choice (fun _ _ _ found => ?_) done
  obtain ⟨_,a,_,hit,_⟩ := removed_first found
  rw [slot] at hit
  cases a <;> cases hit

theorem later_deref (reg : Keyed.Registered) (dead : Mask)
    (slot : s.lookup id = some (.ref (some v))) (gone : dead v = true) :
    let next := clearKept s
    run next (.call reg .deref (.object id) []) = (.normal v,keep next v) ∧
    run (sweep dead next) (.call reg .deref (.object id) []) =
      (.normal .undef,sweep dead next) := by
  refine ⟨?_,after_clear (unkept slot gone).2⟩
  have target : (clearKept s).lookup id = some (.ref (some v)) := slot
  rw [run,target]
  rfl

end JsProof.Objects.Weak
