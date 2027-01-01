import FlowClassYieldMachine

/-! A resumed index runs its complete assertion before the next pause.
    Extra or missing yields cannot produce a completed driver trace. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.YieldFlow
open Values Objects YieldKeys
open WithComputed (State Stage Item Assertion Subject)
open ComputedFlow (Queue ScriptStep)
open Flow (Runs)

def scan (finish : Task Outputs) : List Assertion → List Nat → Task Outputs
  | [],[] => finish
  | a :: xs,n :: ns => offer n
    (if usesIndex a then
       (lifted (ComputedFlow.assertion a)).bind fun _ => scan finish xs ns
     else .blocked "expected a yield in the index")
  | _,_ => .blocked "yield and assertion counts differ"

abbrev testing := scan stop

variable {s t : State} {out : Outputs} {xs checks : List Assertion} {ns : List Nat}
  {subject : Subject}

theorem testing_iff :
    Runs machine (testing xs ns) s out t ↔ out = replies ns ∧
      Driver subject checks (.testing s xs) (replies ns) t := by
  unfold testing
  induction xs generalizing s out ns with
  | nil =>
    cases ns with
    | nil =>
      rw [scan,stop_iff]
      constructor
      · rintro ⟨eq,rfl⟩; exact ⟨eq,.done⟩
      · rintro ⟨eq,ok⟩; cases ok; exact ⟨eq,rfl⟩
    | cons =>
      constructor
      · intro bad; cases bad
      · rintro ⟨_,bad⟩; cases bad
  | cons a xs ih =>
    cases ns with
    | nil =>
      constructor
      · intro bad; cases bad
      · rintro ⟨_,bad⟩; cases bad
    | cons n ns =>
      rw [scan,offer_iff]
      constructor
      · rintro ⟨tail,step,rfl⟩
        split at step
        · rename_i valid
          obtain ⟨⟨⟩,_,first,rest⟩ := lifted_bind.mp step
          obtain ⟨_,hit,accepted⟩ := ComputedFlow.assertion_iff.mp first
          obtain ⟨rfl,driver⟩ := ih.mp rest
          exact ⟨rfl,.testing valid hit accepted driver⟩
        · cases step
      · rintro ⟨rfl,ok⟩
        generalize eq : replies (n::ns) = results at ok
        cases ok with
        | testing valid hit accepted driver =>
          have tail := (List.cons.inj eq).2
          rw [← tail] at driver
          rw [ite_eq_left valid]
          exact ⟨replies ns,lifted_bind.mpr ⟨(),_,ComputedFlow.assertion_iff.mpr
            ⟨_,hit,accepted⟩,ih.mpr ⟨rfl,driver⟩⟩,eq.symm⟩

theorem resume_tests (run : Driver subject checks (.testing s xs) out t) :
    Runs ComputedFlow.machine (ComputedFlow.sequence xs) s () t := by
  induction xs generalizing s out with
  | nil => cases run; exact .done
  | cons a xs ih =>
    cases run with
    | testing _ hit accepted driver =>
      rw [ComputedFlow.sequence,Flow.Series.cons]
      exact ⟨_,ComputedFlow.assertion_iff.mpr ⟨_,hit,accepted⟩,ih driver⟩

end JsProof.Test262.Classes.YieldFlow
