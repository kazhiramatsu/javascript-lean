import Test262ForOfResultRun

/-!
A complete arbitrary-value run with two calls and one getter read.
The new getter would throw if a second lookup were attempted. A true
done trap and a non-object next result both preclude a value read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.ResultAccess
theorem retrieval (s : State) (m : Method) :
    load {s with slot := .getter m} =
      (.ok m,{s.log (.fetchNext .getter) with slot := .getter m,loads := s.loads+1}) :=
  rfl

theorem cached_run (n : Nat) (replacement : Fault) (prior : Scalar) :
    let v := Completions.Scalar.num n
    let command := Command.compare n (some replacement)
    let p := Trial.mk (.getter (.conditional v)) final command (.cache 1 1)
    ∃ r, p.run prior = some r ∧ valid p r = true ∧
      r.state.x = v ∧ r.state.loads = 1 ∧ r.state.i = 1 ∧
      (load r.state).1 = .error replacement ∧
      r.state.trace = [.fetchNext .getter,.callNext,.done .direct,.value .direct,
        .assign v,.redefine,.callNext,.done .direct] := by
  intro v command p
  let m := Method.conditional v
  let start : State := {p.start prior with loads := 1,trace := [.fetchNext .getter]}
  let first : State := {start with
    trace := [.fetchNext .getter,.callNext,.done .direct,.value .direct]}
  let updated : State := {
    first with
    slot := .trap replacement, x := v, i := 1, values := [v]
    trace := first.trace ++ [.assign v,.redefine] }
  let result : State := {updated with trace := updated.trace ++ [.callNext,.done .direct]}
  have loaded : load (p.start prior) = (.ok m,start) := rfl
  have next : (engine m command).pull start = (.item v,first) := rfl
  have same : Harness.same v.datum (Completions.Scalar.num n).datum = true :=
    (Harness.same_iff _ _).mpr rfl
  have observed : (engine m command).body v first =
      (.normal (some (.num 0)),updated) := by
    change body (.compare n (some replacement)) v first = _
    dsimp only [body]
    rw [same]
    rfl
  have finalStep : (engine m command).pull updated = (.done,result) := rfl
  let answer : Final State := ⟨.exhausted,.normal (some (.num 0)),result⟩
  refine ⟨answer,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · rw [Trial.run,loaded]
    have run : Execution (engine m command) [] 2 .undef start answer :=
      .more (continued .undef next observed rfl)
        (.halt (no_close_done [] (.num 0) finalStep))
    exact run.replay (Nat.le_refl _)
  · have self : sameNat 1 1 = true := (Harness.same_iff _ _).mpr rfl
    change (sameNat 1 1 && sameNat 1 1) = true
    rw [self]
    rfl

theorem proxy_does_not_read_value (prior value : Scalar) (fallback : Fault) :
    let p := Trial.mk (.own .shift) (.proxy true value fallback) (.fail fallback) .noChecks
    ∃ r, p.run prior = some r ∧ valid p r = true ∧ r.state.x = prior ∧
      r.state.trace = [.fetchNext .direct,.callNext,.done .trap] :=
  ⟨⟨.exhausted,.normal (some .undef),
    {slot := .own .shift,next := final,x := prior,trace := [.fetchNext .direct,.callNext,.done .trap]}⟩,rfl,rfl,rfl,rfl⟩

theorem no_result_access (prior : Scalar) (x : Primitive) :
    let p := Trial.mk (.own .shift) (.primitive x) .empty .throws
    ∃ r, p.run prior = some r ∧ valid p r = true ∧ r.state.x = prior ∧
      r.state.trace = [.fetchNext .direct,.callNext] ∧ r.exit = .raised .typeError :=
  ⟨⟨.protocol .typeError,.raised .typeError,
    {slot := .own .shift,next := final,x := prior,trace := [.fetchNext .direct,.callNext]}⟩,
    rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.ForOf.ResultAccess
