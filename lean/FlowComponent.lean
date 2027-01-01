import FlowRun
import FlowMachine

/-!
Composing machines. The included component sees a projection of the
shared state. Its writes must leave the rest intact. Requests and replies
may share a larger alphabet, with a checked round trip for each reply.
The surrounding machine may have other operations and policies of its own.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

structure Component (S Q R W I O : Type) where
  view : W → S
  put : W → S → W
  read_put : ∀ w s, view (put w s) = s
  put_read : ∀ w, put w (view w) = w
  last : ∀ w s t, put (put w s) t = put w t
  send : Q → I
  pack : R → O
  unpack : O → Option R
  roundtrip : ∀ r, unpack (pack r) = some r

namespace Component
variable {S Q R W I O A B : Type}

def lift (l : Component S Q R W I O) (f : A → B) :
    Plan S Q R A → Plan W I O B
  | .done a => .done (f a)
  | .blocked why => .blocked why
  | .read k => .read fun w => l.lift f (k (l.view w))
  | .write s x => .read fun w => .write (l.put w s) (l.lift f x)
  | .request q k => .request (l.send q) fun r =>
    match l.unpack r with
    | none => .blocked "unexpected component reply"
    | some a => l.lift f (k a)

structure Fits (l : Component S Q R W I O) (small : System S Q R)
    (big : System W I O) : Prop where
  expansion : ∀ q, big.expand (l.send q) = l.lift l.pack (small.expand q)
  permission : ∀ q w, big.permit (l.send q) w ↔ small.permit q (l.view w)

variable {l : Component S Q R W I O} {small : System S Q R} {big : System W I O}
  {x : Plan S Q R A} {s t : S} {a : A} {w z : W} {b : B}

theorem Fits.forward (fit : l.Fits small big) (f : A → B) (ran : Runs small x s a t)
    (start : l.view w = s) :
    Runs big (l.lift f x) w (f a) (l.put w t) := by
  induction ran generalizing B w with
  | done =>
    rw [lift,← start,l.put_read]
    exact .done
  | read _ ih =>
    rw [lift,Runs.read_iff,start]
    exact ih f start
  | write u p =>
    rw [lift,Runs.read_iff,Runs.write_iff]
    have ok := p f (l.read_put w _)
    rw [l.last] at ok
    exact ok
  | request allowed _ _ head tail =>
    rw [lift]
    have step := head l.pack start
    rw [← fit.expansion] at step
    refine .request ((fit.permission _ _).mpr (start.symm ▸ allowed)) step ?_
    rw [l.roundtrip]
    have cont := tail f (l.read_put w _)
    rw [l.last] at cont
    exact cont

private theorem byFuel {motive : Nat → Prop} (n : Nat)
    (ind : ∀ k, (∀ j, j < k → motive j) → motive k) : motive n := by
  have below : ∀ k j, j < k → motive j := by
    intro k
    induction k with
    | zero => exact fun j h => False.elim (Nat.not_lt_zero j h)
    | succ k ih =>
      intro j h
      exact ind j fun i lt => ih i (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ h))
  exact ind n (below n)

/-- Reflect a finite run at any injected result type. The executable
budget is only an induction measure. Both permission checks and the
actual final host state are preserved. -/
theorem Fits.reflectBounded (fit : l.Fits small big) (f : A → B)
    (ran : Runs big (l.lift f x) w b z) {n : Nat}
    (bound : run big.expand n (l.lift f x) w = .done b z) :
    ∃ a t, Runs small x (l.view w) a t ∧ f a = b ∧ l.put w t = z := by
  induction n using byFuel generalizing A B w z x b with
  | ind n ih =>
    cases n with
    | zero => cases bound
    | succ n =>
      cases x with
      | blocked => cases ran
      | done a =>
        rw [lift,Runs.done_iff] at ran
        exact ⟨a,_,.done,ran.1,(l.put_read w).trans ran.2⟩
      | read k =>
        rw [lift,Runs.read_iff] at ran
        rw [lift,run] at bound
        obtain ⟨a,t,ok,rfl,same⟩ := ih n (Nat.lt_succ_self n) f ran bound
        exact ⟨a,t,.read ok,rfl,same⟩
      | write u p =>
        rw [lift,Runs.read_iff,Runs.write_iff] at ran
        rw [lift,run] at bound
        cases n with
        | zero => cases bound
        | succ n =>
          rw [run] at bound
          obtain ⟨a,t,ok,rfl,same⟩ := ih n (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) f ran bound
          rw [l.read_put] at ok
          rw [l.last] at same
          exact ⟨a,t,.write ok,rfl,same⟩
      | request q k =>
        rw [lift,Runs.request_iff] at ran
        obtain ⟨valid,r,u,first,last⟩ := ran
        rw [lift,run] at bound
        cases call : run big.expand n (big.expand (l.send q)) w with
        | blocked | exhausted => rw [call] at bound; cases bound
        | done result v =>
          obtain ⟨rfl,rfl⟩ := first.erase.deterministic (run_sound (m := big) call)
          rw [call] at bound
          rw [fit.expansion] at call first
          obtain ⟨y,t,head,rfl,rfl⟩ := ih n (Nat.lt_succ_self _) l.pack first call
          simp only [l.roundtrip] at last bound
          obtain ⟨a,t',tail,rfl,same⟩ := ih n (Nat.lt_succ_self _) f last bound
          rw [l.read_put] at tail
          rw [l.last] at same
          exact ⟨_,_,.request ((fit.permission _ _).mp valid) head tail,rfl,same⟩

theorem Fits.iff (fit : l.Fits small big) (f : A → B) :
    Runs big (l.lift f x) w b z ↔
      ∃ a t, Runs small x (l.view w) a t ∧ f a = b ∧ l.put w t = z := by
  constructor
  · intro h
    obtain ⟨n,finish⟩ := h.complete
    exact fit.reflectBounded f h (finish n (Nat.le_refl _))
  · rintro ⟨a,t,run,rfl,rfl⟩
    exact fit.forward f run rfl

theorem Fits.runs_iff (fit : l.Fits small big) :
    Runs big (l.lift id x) w a z ↔ Runs small x (l.view w) a (l.view z) ∧
      l.put w (l.view z) = z := by
  rw [fit.iff]
  constructor
  · rintro ⟨a,t,ok,rfl,rfl⟩
    rw [l.read_put]
    exact ⟨ok,rfl⟩
  · rintro ⟨ok,same⟩
    exact ⟨_,_,ok,rfl,same⟩

theorem Fits.trace_iff {e : Expansion S Q R} {d : Expansion W I O}
    (fit : l.Fits (plain e) (plain d)) :
    VM.Trace d (VM.start (l.lift id x) w) (VM.start (.done a) z) ↔
      VM.Trace e (VM.start x (l.view w)) (VM.start (.done a) (l.view z)) ∧
        l.put w (l.view z) = z := by
  rw [VM.execution_iff,VM.execution_iff,fit.runs_iff]

end Component
end JsProof.Flow
