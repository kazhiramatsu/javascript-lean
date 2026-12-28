import Test262JumpCatchStep

/-!
The trace theorem is independent of any exploration depth. For every natural budget, the concrete function call succeeds exactly at or above that trace length. Missing fuel produces no completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpCatch
open TryLoop (Trace)
open GeneratorMeta (V num)
variable {p : Program} {s : State}

/-- After n intercepted throws and the final uncaught return. -/
def finalState (p : Program) : Nat → State → State
  | 0,s => bump s
  | n+1,s => finalState p n (caught p s)

theorem run_continue (n : Nat) (small : p.limit ≤ 2^53) (count : s.x+1+n = p.limit)
    (next : p.continuing = true) :
    Trace (machine p ["FOR"]) (n+1) true .undef s (.returned .undef,finalState p n s) := by
  induction n generalizing s with
  | zero => exact one_return small count
  | succ n ih =>
    have early : s.x+1 < p.limit := by
      rw [← count]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    refine .more (one_continue small early next) (ih ?_)
    change s.x+1+1+n = p.limit
    rw [Nat.add_assoc,Nat.add_comm 1 n]
    exact count

theorem state_eq (p : Program) (n : Nat) (s : State) :
    (finalState p n s).x = s.x+1+n ∧ (finalState p n s).y = s.y ∧
      (finalState p n s).caught.length = s.caught.length+n ∧
      (∀ x, x ∈ (finalState p n s).caught → x = num p.payload ∨ x ∈ s.caught) := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,fun _ old => .inr old⟩
  | succ n ih =>
    obtain ⟨x,y,size,each⟩ := ih (caught p s)
    rw [finalState]
    refine ⟨?_,y,?_,?_⟩
    · rw [x]
      change s.x+1+1+n = _
      rw [Nat.add_assoc,Nat.add_comm 1 n]
    · rw [size]
      change s.caught.length+1+n = _
      rw [Nat.add_assoc,Nat.add_comm 1 n]
    · intro v hit
      rcases each v hit with yes | prev
      · exact .inl yes
      · exact List.mem_cons.mp prev

def attempt (p : Program) (fuel : Nat) : TryFlow.LabelledAction State V :=
  fun labels => (machine p labels).run fuel true .undef

def invoke (p : Program) (fuel : Nat) (s : State) : Option (Except V V × State) := do
  let (exit,t) ← TryFlow.withLabel "FOR" (attempt p fuel) [] s
  pure (← TryFlow.discharge .undef exit,t)

def Call (p : Program) (n : Nat) (s t : State) : Prop :=
  ∃ exit finalExit, Trace (machine p ["FOR"]) n true .undef s (exit,t) ∧
    TryFlow.ClosedLabel "FOR" exit finalExit ∧ TryFlow.Discharged .undef finalExit (.ok .undef)

theorem Call.exact {n t} (run : Call p n s t) (fuel : Nat) :
    invoke p fuel s = if n ≤ fuel then some (.ok .undef,t) else none := by
  obtain ⟨exit,finalExit,trace,close,discharge⟩ := run
  have eq : attempt p fuel ([] ++ ["FOR"]) s =
      if n ≤ fuel then some (exit,t) else none := trace.exact fuel
  by_cases enough : n ≤ fuel
  · rw [ite_eq_left enough] at eq ⊢
    have completed := TryFlow.labelled_iff.mpr ⟨_,eq,close⟩
    rw [invoke,completed]
    exact GeneratorMeta.repack rfl
      (GeneratorMeta.repack (TryFlow.discharge_iff.mpr discharge) rfl)
  · rw [ite_eq_right enough] at eq ⊢
    rw [invoke,TryFlow.withLabel,eq]
    rfl

end JsProof.Test262.JumpCatch
