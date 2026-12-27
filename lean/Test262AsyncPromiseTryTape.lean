import Test262AsyncPromiseTryHandler

/-!
A finite interpreter also retaining each removed head. Its evidence is exactly the shared FIFO history with length within the given budget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseTry
open Reactions (Engine Runs)
open Async (bind_some)

variable {S J : Type} {e : Engine S J} {s t : S} {history : List J} {n : Nat}

def tape (e : Engine S J) (s : S) : Nat → Option (List J × S)
  | 0 => if (e.queue s).isEmpty then some ([],s) else none
  | n+1 => do
    let some j := (e.queue s).head? | return ([],s)
    let u ← e.handle (e.pop s) j
    let (more,last) ← tape e u n
    return (j::more,last)

theorem tape_idle (q : e.queue s = []) (n : Nat) : tape e s n = some ([],s) := by
  cases n <;> rw [tape,q] <;> rfl

theorem tape_iff : tape e s n = some (history,t) ↔ Runs e s history t ∧ history.length ≤ n := by
  constructor
  · intro ok
    induction n generalizing s history with
    | zero =>
      cases q : e.queue s with
      | nil => rw [tape_idle q] at ok; cases ok; exact ⟨.idle q,Nat.le_refl _⟩
      | cons => rw [tape,q] at ok; cases ok
    | succ n ih =>
      cases q : e.queue s with
      | nil => rw [tape_idle q] at ok; cases ok; exact ⟨.idle q,Nat.zero_le _⟩
      | cons j js =>
        rw [tape,q] at ok
        obtain ⟨u,job,ok⟩ := bind_some ok
        obtain ⟨⟨more,_⟩,rest,ok⟩ := bind_some ok
        cases ok
        obtain ⟨trace,size⟩ := ih rest
        exact ⟨.next q job trace,Nat.succ_le_succ size⟩
  · rintro ⟨run,size⟩
    induction run generalizing n with
    | idle q => exact tape_idle q _
    | @next s u v j js more q job _ ih =>
      cases n with
      | zero => cases size
      | succ n =>
        rw [tape,q]
        change (e.handle (e.pop s) j >>= _) = _
        rw [job]
        change (tape e u n >>= _) = _
        rw [ih (Nat.le_of_succ_le_succ size)]
        rfl

end JsProof.Test262.AsyncPromiseTry
