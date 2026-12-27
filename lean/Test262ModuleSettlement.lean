import Test262AsyncPromise

/-!
Settlement of a chain of acyclic Module Records. The leaf is the only
one with a top-level await. Every parent has one pending dependency,
a synchronous empty body and its own top-level capability. No sibling
ordering, cycles or concurrent rejection sources are assumed here.

ECMA-262 §16.2.1.6.1.3.4–5. The 16th edition recurses into parents
before calling Reject. The 17th edition moves Reject before recursion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleOrder
open Values

open Async

inductive Edition where
  | es2025 | es2026
  deriving DecidableEq, Repr

inductive Completion where
  | normal
  | abrupt (reason : Async.Value)
  deriving DecidableEq, Repr

def Completion.result : Completion → Outcome
  | .normal => .fulfilled (.scalar .undef)
  | .abrupt e => .rejected e

theorem Completion.supported (c : Completion) : c.result.supported = true := by
  cases c <;> rfl

variable {α : Type}

-- The input path starts at the suspended leaf. On success the parent
-- executes its empty body when the sole dependency has completed.
def calls (ed : Edition) (c : Completion) : List α → List α
  | [] => []
  | dep :: parents =>
    match ed,c with
    | .es2025,.abrupt _ => calls ed c parents ++ [dep]
    | .es2026,_ | .es2025,.normal => dep :: calls ed c parents

theorem fulfilled (ed : Edition) (path : List α) :
    calls ed .normal path = path := by
  induction path with
  | nil => rfl
  | cons a rest ih => cases ed <;> rw [calls,ih]

theorem rejected_16 (e : Async.Value) (path : List α) :
    calls .es2025 (.abrupt e) path = path.reverse := by
  induction path with
  | nil => rfl
  | cons a rest ih => rw [calls,ih,List.reverse_cons]

theorem rejected_17 (e : Async.Value) (path : List α) :
    calls .es2026 (.abrupt e) path = path := by
  induction path with
  | nil => rfl
  | cons a rest ih => rw [calls,ih]

-- Each owner has one waiting import continuation. Other capabilities
-- and jobs can coexist. No reactions run during synchronous propagation.
def deliver (slot : α → Nat) (c : Completion) : List α → State α → Option (State α)
  | [],s => some s
  | x :: xs,s => do deliver slot c xs (← s.settle (slot x) c.result)

structure Waiting (slot : α → Nat) (xs : List α) (s : State α) : Prop where
  unique : (xs.map slot).Nodup
  listening : ∀ x, x ∈ xs → s.lookup (slot x) = some (.pending [x])

structure Delivered (slot : α → Nat) (xs : List α) (c : Completion) (s t : State α) : Prop where
  ran : deliver slot c xs s = some t
  fifo : t.queue = s.queue ++ jobs xs c.result
  handled : t.unhandled = s.unhandled
  settled : ∀ x, x ∈ xs → t.lookup (slot x) = some (.settled c.result)
  untouched : ∀ n, n ∉ xs.map slot → t.lookup n = s.lookup n

theorem mapped {x : α} {xs : List α} (slot : α → Nat) (h : x ∈ xs) :
    slot x ∈ xs.map slot := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem snoc {x : Nat} {xs : List Nat} (fresh : x ∉ xs) (ok : xs.Nodup) :
    (xs ++ [x]).Nodup := by
  induction xs with
  | nil => exact List.nodup_cons.mpr ⟨(by intro h; cases h),.nil⟩
  | cons y ys ih =>
    obtain ⟨left,rest⟩ := List.nodup_cons.mp ok
    refine List.nodup_cons.mpr ⟨?_,ih (fun h => fresh (.tail _ h)) rest⟩
    intro mem
    rcases List.mem_append.mp mem with h | h
    · exact left h
    · have eq := List.mem_singleton.mp h
      exact fresh (List.mem_cons.mpr (.inl eq.symm))

theorem reverse_unique {xs : List Nat} (ok : xs.Nodup) : xs.reverse.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp ok
    rw [List.reverse_cons]
    exact snoc (fun h => fresh (List.mem_reverse.mp h)) (ih rest)

theorem Waiting.deliver_all {slot : α → Nat} {xs : List α} {s : State α}
    (h : Waiting slot xs s) (c : Completion) : ∃ t, Delivered slot xs c s t := by
  induction xs generalizing s with
  | nil =>
    exact ⟨s,rfl,(List.append_nil _).symm,rfl,(by intro x e; cases e),fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨apart,unique⟩ := List.nodup_cons.mp h.unique
    let u := s.notify (slot x) [x] c.result
    have first : s.settle (slot x) c.result = some u :=
      State.settle_pending (h.listening x (.head _)) _ c.supported
    have pending : Waiting slot xs u := by
      refine ⟨unique,?_⟩
      intro y mem
      have ne : slot x ≠ slot y := fun eq => apart (eq.symm ▸ mapped slot mem)
      exact (s.notify_preserves _ _ _ _ ne).trans (h.listening y (.tail _ mem))
    obtain ⟨t,rest⟩ := ih pending
    refine ⟨t,?_,?_,?_,?_,?_⟩
    · rw [deliver,first]
      exact rest.ran
    · rw [rest.fifo]
      change s.queue ++ [(x,c.result)] ++ jobs xs c.result = _
      rw [List.append_assoc]
      rfl
    · rw [rest.handled]
      cases c <;> rfl
    · intro y mem
      cases mem with
      | head =>
        rw [rest.untouched (slot x) apart]
        exact s.put_here _ _
      | tail _ h' => exact rest.settled y h'
    · intro n h'
      have outside : n ∉ xs.map slot := fun mem => h' (.tail _ mem)
      have ne : slot x ≠ n := fun eq => h' (List.mem_cons.mpr (.inl eq.symm))
      exact (rest.untouched n outside).trans (s.notify_preserves _ _ _ _ ne)

theorem Waiting.reversed {slot : α → Nat} {xs : List α} {s : State α}
    (h : Waiting slot xs s) : Waiting slot xs.reverse s := by
  constructor
  · rw [List.map_reverse]
    exact reverse_unique h.unique
  · intro x mem
    exact h.listening x (List.mem_reverse.mp mem)

theorem Waiting.completes {slot : α → Nat} {xs : List α} {s : State α}
    (h : Waiting slot xs s) (ed : Edition) (c : Completion) :
    ∃ t, Delivered slot (calls ed c xs) c s t := by
  cases c with
  | normal => rw [fulfilled]; exact h.deliver_all _
  | abrupt e =>
    cases ed with
    | es2025 => rw [rejected_16]; exact h.reversed.deliver_all _
    | es2026 => rw [rejected_17]; exact h.deliver_all _

-- Two distinct top-level import reactions can observe the edition change
-- even if older jobs are already waiting on this agent's FIFO.
theorem rejection_observable {slot : α → Nat} {a b : α} {s : State α}
    (h : Waiting slot [b,a] s) (e : Async.Value) :
    ∃ t u, Delivered slot [a,b] (.abrupt e) s t ∧
      Delivered slot [b,a] (.abrupt e) s u ∧ t.queue ≠ u.queue := by
  obtain ⟨t,old⟩ := h.completes .es2025 (.abrupt e)
  obtain ⟨u,current⟩ := h.completes .es2026 (.abrupt e)
  rw [rejected_16] at old
  rw [rejected_17] at current
  refine ⟨t,u,old,current,?_⟩
  intro eq
  rw [old.fifo,current.fifo] at eq
  have rows := List.append_cancel_left eq
  change [(a,Outcome.rejected e),(b,.rejected e)] =
    [(b,Outcome.rejected e),(a,.rejected e)] at rows
  have hab := congrArg Prod.fst (List.cons.inj rows).1
  change a = b at hab
  exact (List.nodup_cons.mp h.unique).1 (List.mem_cons.mpr (.inl (congrArg slot hab.symm)))

end JsProof.Test262.ModuleOrder
