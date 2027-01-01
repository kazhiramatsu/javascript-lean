import FlowClassSpeciesFlatten

/-! Locate the terminating probe or mapper. The input and output
    cursors at that point may differ because of holes and nested arrays. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SpeciesScripts.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)

variable {p : Accept} {src pos i n : Nat} {h t : Realm} {out : Objects.Completion Nat}

theorem one_more (p src pos i n h) :
    effect (walk p src pos i (n+1)) h = (effect (walk p src pos i 1) h).bind fun r =>
      Outcome.bind r fun j s => effect (walk p src j (i+1) n) s := by
  rw [walk,walk,Flow.ObjectEffect.next,Flow.ObjectEffect.next,sequence,sequence]
  cases effect (probe src i) h with
  | none => rfl
  | some r =>
    obtain ⟨status,s⟩ := r
    cases status with
    | normal slot =>
      cases slot with
      | none => rfl
      | some x =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,Flow.ObjectEffect.continueWith]
        rw [Flow.ObjectEffect.next,Flow.ObjectEffect.next,sequence,sequence]
        cases effect (p pos i x) s with
        | none => rfl
        | some pair => obtain ⟨a,u⟩ := pair; cases a <;> rfl
    | _ => rfl

theorem advance {j u}
    (first : Runs machine (walk p src pos i 1) h (.normal j) u) :
    Runs machine (walk p src pos i (n+1)) h out t ↔
      Runs machine (walk p src j (i+1) n) u out t := by
  rw [Flow.Linear.runs_iff,one_more,Flow.Linear.runs_iff.mp first,Flow.Linear.runs_iff]
  rfl

theorem interrupted (bad : ∀ j, out ≠ .normal j)
    (ran : Runs machine (walk p src pos i n) h out t) :
    ∃ k j s, k < n ∧ Runs machine (walk p src pos i k) h (.normal j) s ∧
      Runs machine (walk p src j (i+k) 1) s out t ∧
      ∀ extra, Runs machine (walk p src pos i (k+1+extra)) h out t := by
  induction n generalizing pos i h with
  | zero =>
    rw [walk,Runs.done_iff] at ran
    exact False.elim (bad pos ran.1.symm)
  | succ n ih =>
    rw [Flow.Linear.runs_iff,one_more] at ran
    cases first : effect (walk p src pos i 1) h with
    | none => rw [first] at ran; cases ran
    | some r =>
      obtain ⟨a,u⟩ := r
      rw [first] at ran
      cases a with
      | normal next =>
        have step := Flow.Linear.runs_iff.mpr first
        obtain ⟨k,j,s,lt,early,last,all⟩ := ih (pos := next) (i := i+1) (h := u)
          (Flow.Linear.runs_iff.mpr ran)
        refine ⟨k+1,j,s,Nat.succ_lt_succ lt,(advance step).mpr early,?_,?_⟩
        · rw [show i+(k+1) = i+1+k by rw [Nat.add_comm k 1,Nat.add_assoc]]
          exact last
        intro extra
        rw [show k+1+1+extra = (k+1+extra)+1 from Nat.succ_add _ _]
        exact (advance step).mpr (all extra)
      | typeError | throwValue =>
        cases ran
        refine ⟨0,pos,h,Nat.zero_lt_succ n,?_,Flow.Linear.runs_iff.mpr first,?_⟩
        · exact .done
        intro extra
        rw [show 0+1+extra = extra+1 from Nat.add_comm 1 extra,Flow.Linear.runs_iff,one_more,first]
        rfl

end JsProof.Test262.SpeciesScripts.SpeciesFlow
