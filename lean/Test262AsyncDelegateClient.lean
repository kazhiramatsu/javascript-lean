import Test262AsyncDelegateObserve

set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncDelegate

def Expected.error : Expected → Fault
  | .typeError => .typeError
  | .reason => .reason

def CountMatches (expected : Option Nat) (actual : Nat) : Prop :=
  match expected with
  | none => True
  | some n => (Assertion.counter actual n).holds = true

theorem rejection_iff (kind : Expected) (expected : Option Nat) (e : Fault) (n : Nat) :
    (rejection kind expected e n).all Assertion.holds = true ↔
      e = kind.error ∧ CountMatches expected n := by
  cases kind <;> cases e <;> cases expected
  all_goals first
    | exact ⟨fun _ => ⟨rfl,True.intro⟩,fun _ => rfl⟩
    | constructor
      · intro h
        refine ⟨rfl,?_⟩
        exact (Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _ |>.mp h).2)).1
      · intro h
        exact (Bool.and_eq_true _ _).mpr ⟨rfl,(Bool.and_eq_true _ _).mpr ⟨h.2,rfl⟩⟩
    | constructor
      · intro h; cases h
      · intro h; cases h.1

theorem fulfillment_iff (n : Values.Number) (m : Nat) :
    (fulfillment ⟨false,.scalar (.number n)⟩ m).all Assertion.holds = true ↔
      n = Values.Number.ofNat m := by
  let check := Assertion.number (.scalar (.number n)) m
  have same : check.holds = true ↔ n = Values.Number.ofNat m := by
    change (Async.Value.scalar (.number n)).same (.scalar (.number (Values.Number.ofNat m))) = true ↔ _
    rw [Async.Value.same_iff]
    exact ⟨fun h => Values.Datum.number.inj (Async.Value.scalar.inj h),fun h => by rw [h]⟩
  rw [← same]
  change (if check.holds then [check,.done false false] else [check]).all Assertion.holds = true ↔ _
  cases result : check.holds
  · rw [ite_eq_right (by decide),List.all_cons,result]
    exact ⟨fun h => h,fun h => h⟩
  · rw [ite_eq_left rfl,List.all_cons,result]
    exact ⟨fun _ => rfl,fun _ => rfl⟩

def decision (which : Observer) (t : Process) : Client :=
  match which,t.answer with
  | .yieldValue _,.failed e => ⟨[],[],.propagated e⟩
  | .reject _ _,.yielded _ => ⟨[],[],.caught⟩
  | .reject kind calls,.failed e =>
    let first := rejection kind calls e t.final.extra.calls
    if first.all Assertion.holds then ⟨first,secondChecks completeCell,.retry⟩
    else ⟨first,[],.caught⟩
  | .yieldValue m,.yielded n =>
    let first := fulfillment ⟨false,.scalar (.number n)⟩ m
    ⟨first,[],if first.all Assertion.holds then .success else .failed⟩

theorem client_result (p : Program) (o : Origin) (t : Process) :
    client p o t = some (decision p.observer t) := by
  unfold client decision
  cases obs : p.observer <;> cases eq : t.answer <;> try rfl
  rename_i kind calls e
  rw [observeRequest]
  dsimp only
  cases result : (rejection kind calls e t.final.extra.calls).all Assertion.holds with
  | false => rfl
  | true =>
    rw [second_unchanged (o := o) eq]
    rfl

theorem decision_iff (which : Observer) (t : Process) :
    Good (decision which t) ↔ Matches which t := by
  unfold Matches decision
  cases which <;> cases t.answer
  · dsimp only
    split
    · rename_i h; exact ⟨fun _ => h,fun _ => .inr rfl⟩
    · rename_i h
      constructor
      · rintro (bad|bad) <;> cases bad
      · exact fun bad => False.elim (h bad)
  · constructor
    · rintro (bad|bad) <;> cases bad
    · exact False.elim
  · constructor
    · rintro (bad|bad) <;> cases bad
    · exact False.elim
  · dsimp only
    split
    · rename_i h; exact ⟨fun _ => h,fun _ => .inl rfl⟩
    · rename_i h
      constructor
      · rintro (bad|bad) <;> cases bad
      · exact fun bad => False.elim (h bad)

theorem client_accepts {p : Program} {o : Origin} {t : Process} {c : Client}
    (seen : client p o t = some c) :
    c.route.notification = Async.undef ↔ Matches p.observer t := by
  rw [client_result] at seen
  cases seen
  exact (only_success _).trans (decision_iff _ _)

end JsProof.Test262.AsyncDelegate
