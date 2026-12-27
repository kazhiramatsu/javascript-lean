import Test262ComputedParse
import Test262ComputedObserve

/-!
Closed proof profile for computed property names. A successful script
evaluates all names, creates the objects and checks every SameValue call.
A failed lookup, unsupported operation or abrupt completion can never
stand in for a successful assertion.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.WithComputed
open Values Objects

inductive Completes : State → List Assertion → State → Prop
  | done : Completes s [] s
  | step : sample s a = some (value,next) →
      Harness.Returns (some true) value a.expected.datum →
      Completes next rest final → Completes s (a :: rest) final

def steps (s : State) : List Assertion → Option State
  | [] => some s
  | a :: rest => do
    let (v,next) ← sample s a
    if Harness.accepts (some true) v a.expected.datum then steps next rest else none

theorem steps_iff {s xs final} : steps s xs = some final ↔ Completes s xs final := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro ok; cases ok; exact .done
    · intro ok; cases ok; rfl
  | cons a rest ih =>
    constructor
    · intro ok
      cases seen : sample s a with
      | none => rw [steps,seen] at ok; cases ok
      | some pair =>
        obtain ⟨v,next⟩ := pair
        simp only [steps,seen,Option.bind_eq_bind,Option.bind_some] at ok
        cases accepted : Harness.accepts (some true) v a.expected.datum with
        | false => rw [accepted] at ok; cases ok
        | true =>
          rw [accepted] at ok
          exact .step seen ((Harness.accepts_iff _ _ _).mp accepted) (ih.mp ok)
    · intro ok
      cases ok with
      | step seen accepted tail =>
        have pass := (Harness.accepts_iff _ _ _).mpr accepted
        simp only [steps,seen,Option.bind_eq_bind,Option.bind_some,pass,ite_true]
        exact ih.mpr tail

/-- A proof exposes the observed value in the actual post-state of
    every assertion. A later matching assertion cannot hide a mismatch. -/
theorem Completes.first {s a rest final} (ok : Completes s (a :: rest) final) :
    ∃ next, sample s a = some (a.expected.datum,next) ∧ Completes next rest final := by
  cases ok with
  | step seen accepted tail =>
    cases accepted with
    | sameValue same =>
      cases (Harness.same_iff _ _).mp same
      exact ⟨_,seen,tail⟩

theorem Completes.append {s xs ys final} (ok : Completes s (xs ++ ys) final) :
    ∃ middle, Completes s xs middle ∧ Completes middle ys final := by
  induction xs generalizing s with
  | nil => exact ⟨s,.done,ok⟩
  | cons a xs ih =>
    rw [List.cons_append] at ok
    cases ok with
    | step seen accepted tail =>
      obtain ⟨middle,pre,post⟩ := ih tail
      exact ⟨middle,.step seen accepted pre,post⟩

theorem Completes.at_assertion {s xs a ys final}
    (ok : Completes s (xs ++ a :: ys) final) :
    ∃ before after, Completes s xs before ∧ sample before a = some (a.expected.datum,after)
      ∧ Completes after ys final := by
  obtain ⟨before,pre,tail⟩ := ok.append
  obtain ⟨after,seen,post⟩ := tail.first
  exact ⟨before,after,pre,seen,post⟩

private theorem start_global {g subject initial} (ok : start g subject = some initial) :
    initial.global = g := by
  cases subject with
  | object => cases ok; rfl
  | classType =>
    rw [start] at ok
    cases link : links Classes.empty none with
    | none => rw [link] at ok; cases ok
    | some pair =>
      obtain ⟨l,next⟩ := pair
      rw [link] at ok
      cases ok
      rfl

def Prepared (p : Program) (state : State) : Prop :=
  ∃ initial stage keys,
    start p.global p.subject = some initial ∧ collect initial p.items = some stage ∧
    NameTrace p.global p.items keys state.global ∧ state.global = stage.global ∧
    stage.finish p.subject = some state.heap

theorem prepared_iff {p state} : Program.prepare p = some state ↔ Prepared p state := by
  constructor
  · intro h
    unfold Program.prepare at h
    cases beginStage : start p.global p.subject with
    | none => rw [beginStage] at h; cases h
    | some initial =>
      simp only [beginStage,Option.bind_eq_bind,Option.bind_some] at h
      cases evaluated : collect initial p.items with
      | none => rw [evaluated] at h; cases h
      | some stage =>
        simp only [evaluated,Option.bind_some] at h
        cases finished : stage.finish p.subject with
        | none => rw [finished] at h; cases h
        | some heap =>
          rw [finished] at h
          cases h
          obtain ⟨keys,trace⟩ := source_order evaluated
          rw [start_global beginStage] at trace
          exact ⟨initial,stage,keys,beginStage,evaluated,trace,rfl,finished⟩
  · rintro ⟨initial,stage,_,a,b,_,g,c⟩
    rw [Program.prepare,a]
    change ((collect initial p.items).bind fun plan =>
      (plan.finish p.subject).bind fun h => some (State.mk plan.global h)) = _
    rw [b]
    change (stage.finish p.subject).bind (fun h => some (State.mk stage.global h)) = _
    rw [c]
    exact congrArg (fun x => some (State.mk x state.heap)) g.symm

def Program.run (p : Program) : Option State := do
  let first ← p.prepare
  steps first p.statements

def Program.check (p : Program) : Bool := p.run.isSome

def Program.success (p : Program) : Prop :=
  ∃ first final, Prepared p first ∧ Completes first p.statements final

theorem Program.check_iff (p : Program) : p.check = true ↔ p.success := by
  constructor
  · intro ok
    unfold check run at ok
    cases start : p.prepare with
    | none => rw [start] at ok; cases ok
    | some first =>
      simp only [start,Option.bind_eq_bind,Option.bind_some] at ok
      cases finish : steps first p.statements with
      | none => rw [finish] at ok; cases ok
      | some final => exact ⟨first,final,prepared_iff.mp start,steps_iff.mp finish⟩
  · rintro ⟨first,final,a,b⟩
    have prep := prepared_iff.mpr a
    have done := steps_iff.mpr b
    simp only [check,run,prep,Option.bind_eq_bind,Option.bind_some,done]
    rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.statements ≠ [] ∧ p.success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (nonempty : p.statements ≠ []) (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,parsed,nonempty,p.check_iff.mp ok⟩

end JsProof.Test262.Classes.WithComputed
