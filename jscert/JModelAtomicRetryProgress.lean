import JModelAtomicRetryPair

/-!
Successful delivery and termination have different hypotheses. Every
finite prefix admits a completion, and a fair progression must finish.
An arbitrary number of missed notifications can also precede completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicRetryProgress
open Test262 Test262.AtomicRetry
open AtomicRetryPool (path_iff)
open Flow.Linear (machine)
variable {m : Mode} {cs : List AtomicRetry.Command} {p : Pool}
    {checks : List Claim} {atTime : Nat → Pool}

def Advances (m : Mode) (atTime : Nat → Pool) :=
  ∀ i, (atTime i).live = true →
    ∃ j cs, i < j ∧ AtomicRetryPool.Path m (atTime i) cs (atTime j) ∧ 0 < progress cs

theorem advances_iff : Advances m atTime ↔ Fair m atTime := by
  constructor
  · intro ok i active
    obtain ⟨j,xs,lt,path,prog⟩ := ok i active
    exact ⟨j,xs,lt,path_iff.mp path,prog⟩
  · intro ok i active
    obtain ⟨j,xs,lt,path,prog⟩ := ok i active
    exact ⟨j,xs,lt,path_iff.mpr path,prog⟩

theorem finishes (h : Advances m atTime) (i : Nat) :
    ∃ j x, i ≤ j ∧ atTime j = .done x :=
  (advances_iff.mp h).finishes i

theorem not_automatic (m : Mode) :
    (∀ n, AtomicRetryPool.Path m .empty (List.replicate n .miss) .empty ∧
      progress (List.replicate n .miss) = 0 ∧
      ∃ t, Flow.Runs machine (AtomicRetryQueue.execute m 0 (List.replicate n .miss)) fresh () t ∧
        AtomicRetry.Frame fresh m .empty t) ∧
    ¬Advances m (fun _ => .empty) := by
  refine ⟨?_,fun bad => can_stall m (advances_iff.mp bad)⟩
  intro n
  obtain ⟨path,zero⟩ := starved m n
  obtain ⟨t,called,frame⟩ := infinite_misses m n
  exact ⟨path_iff.mpr path,zero,t,AtomicRetryQueue.execute_iff.mpr called,frame⟩

theorem extend (all : AtomicRetryPair.Pair m checks)
    (path : AtomicRetryPool.Path m .empty cs p) :
    ∃ rest first, AtomicRetryPool.Path m p rest (.done first) ∧
      AtomicRetryPair.Complete m (cs ++ rest) first checks := by
  obtain ⟨rest,first,tail⟩ := all.2.1 cs p path
  exact ⟨rest,first,tail,all.1 _ _ (AtomicRetryPool.append.mpr ⟨p,path,tail⟩)⟩

theorem unbounded (all : AtomicRetryPair.Pair m checks) (i j : Nat) :
    AtomicRetryPool.Path m .empty (stagger .b i j) (.done .b) ∧
    AtomicRetryPair.Complete m (stagger .b i j) .b checks := by
  have path := path_iff.mpr (staggered (m := m) (x := .b) (.inr rfl) i j)
  exact ⟨path,all.1 _ _ path⟩

end JsProof.JSCert.Registered.AtomicRetryProgress
