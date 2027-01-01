import FlowClassEscapePublish

/-! The loop enters a fresh activation on every iteration. Only the
    comparison can escape it. A zero-fuel success requires a false test. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ArgumentEscape.EscapeFlow
open Objects DescriptorScripts
open Values (Text)
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open ArgumentScripts.MapFlow (Code)

def iteration (strict : Bool) (xs : List V) (i : Nat) : Code Unit :=
  (isolate ArgumentProbes.initial
    ((ArgumentProbes.ProbeFlow.activate strict xs).bind fun _ =>
      ArgumentProbes.ProbeFlow.get ArgumentProbes.arg (Assign.indexKey i))).bind fun r =>
    match r.1 with
    | .normal v => insist (strictEq v (num (i+1))) (.done ())
    | _ => .blocked "indexed Get failed"

theorem within {xs : List V} {i : Nat} (bound : i < xs.length) :
    ∃ v, Arguments.atIndex xs i = some v := by
  induction xs generalizing i with
  | nil => cases bound
  | cons v xs ih =>
    cases i with
    | zero => exact ⟨v,rfl⟩
    | succ i => exact ih (Nat.lt_of_succ_lt_succ bound)

theorem iteration_iff {strict i h t} {xs : List V}
    (small : xs.length ≤ Arrays.maxLength) (bound : i < xs.length) :
    Runs machine (iteration strict xs i) h () t ↔ ReadAt strict xs i ∧ h = t := by
  obtain ⟨x,hit⟩ := within bound
  have read := read_index small (Nat.lt_of_lt_of_le bound small) hit strict
  rw [iteration,Flow.Linear.runs_iff,sequence,Flow.Linear.isolate_eq,sequence,
    ArgumentProbes.ProbeFlow.activated]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ArgumentProbes.ProbeFlow.get_effect,read]
  change effect (insist (strictEq x (num (i+1))) (.done ())) h = some ((),t) ↔ _
  rw [← Flow.Linear.runs_iff,Flow.Linear.insisting]
  constructor
  · rintro ⟨same,done⟩
    cases done
    exact ⟨⟨x,hit,same,read⟩,rfl⟩
  · rintro ⟨⟨v,also,same,_⟩,rfl⟩
    cases Option.some.inj (hit.symm.trans also)
    exact ⟨same,.done⟩

def iterateBounded (strict : Bool) (xs : List V) (stop : Nat) : Nat → Nat → Code Unit
  | i,0 => insist (decide (stop ≤ i)) (.done ())
  | i,n+1 =>
    insist (decide (i < stop)) <|
    (iteration strict xs i).bind fun _ =>
    iterateBounded strict xs stop (i+1) n

theorem iterated {strict stop i n h t} {xs : List V}
    (bound : stop ≤ xs.length) (small : xs.length ≤ Arrays.maxLength) :
    Runs machine (iterateBounded strict xs stop i n) h () t ↔ Iterates strict xs stop i n ∧ h = t := by
  induction n generalizing i with
  | zero =>
    rw [iterateBounded,Flow.Linear.insisting,decide_eq_true_eq]
    constructor
    · rintro ⟨ok,done⟩; cases done; exact ⟨.done ok,rfl⟩
    · rintro ⟨loop,rfl⟩; cases loop with | done ok => exact ⟨ok,.done⟩
  | succ n ih =>
    rw [iterateBounded,Flow.Linear.insisting,decide_eq_true_eq,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨lt,⟨⟩,u,step,tail⟩
      obtain ⟨seen,rfl⟩ := (iteration_iff small (Nat.lt_of_lt_of_le lt bound)).mp step
      obtain ⟨later,state⟩ := ih.mp tail
      exact ⟨.step lt seen later,state⟩
    · rintro ⟨loop,state⟩
      cases loop with
      | step lt hit later =>
        exact ⟨lt,(),_,(iteration_iff small (Nat.lt_of_lt_of_le lt bound)).mpr ⟨hit,rfl⟩,
          ih.mpr ⟨later,state⟩⟩

end JsProof.Test262.ArgumentEscape.EscapeFlow
