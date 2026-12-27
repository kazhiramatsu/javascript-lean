import Test262CallInspect
import Test262AsyncParamsTotal

/-! An ordinary function enters the body immediately. A generator call
saves the argument list until the first request. The bodies in this
fragment cannot yield. A request therefore ends the generator, even
when an assertion fails. Async requests report through the job queue. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentCalls
open AsyncParams (Native Listener checkQueue queue_iff)

inductive Status where
  | ready (values : List V)
  | suspended (values : List V)
  | completed

def start : Kind → List V → Status
  | .function,xs => .ready xs
  | .generator,xs | .asyncGenerator,xs => .suspended xs

def enter : Status → Bool → Option (List V × Status)
  | .ready xs,false | .suspended xs,true => some (xs,.completed)
  | _,_ => none

inductive Enters (xs : List V) : Kind → Bool → List V → Prop where
  | direct : Enters xs .function false xs
  | next : Enters xs .generator true xs
  | request : Enters xs .asyncGenerator true xs

theorem enter_iff {xs ys : List V} {mode : Kind} {next : Bool} :
    enter (start mode xs) next = some (ys,.completed) ↔ Enters xs mode next ys := by
  constructor
  · intro ok
    cases mode <;> cases next <;> cases ok <;> constructor
  · intro steps
    cases steps <;> rfl

theorem Enters.forwarded {xs ys : List V} {mode : Kind} {next : Bool}
    (steps : Enters xs mode next ys) : ys = xs := by
  cases steps <;> rfl

theorem Enters.requested {xs ys : List V} {mode : Kind} {next : Bool}
    (steps : Enters xs mode next ys) : next = true ↔ mode ≠ .function := by
  cases steps
  · exact ⟨fun eq => (by cases eq),fun no => (no rfl).elim⟩
  · exact ⟨fun _ eq => (by cases eq),fun _ => rfl⟩
  · exact ⟨fun _ eq => (by cases eq),fun _ => rfl⟩

theorem no_reentry (again : Bool) : enter .completed again = none := by
  cases again <;> rfl

def result (ok : Bool) : Native :=
  if ok then .success true else .rejection .test

def report (asyncFlag ok count : Bool) : Bool :=
  if asyncFlag then checkQueue (result ok) .success count else ok && count

theorem report_iff (asyncFlag ok count : Bool) :
    report asyncFlag ok count = true ↔ ok = true ∧ count = true := by
  cases asyncFlag
  · change (ok && count) = true ↔ _
    rw [Bool.and_eq_true]
  · change checkQueue (result ok) .success count = true ↔ _
    rw [queue_iff]
    cases ok
    · constructor
      · rintro ⟨⟨g,bad⟩,_⟩
        cases bad
      · rintro ⟨bad,_⟩
        cases bad
    · exact ⟨fun passed => ⟨rfl,passed.2⟩,fun passed => ⟨⟨true,rfl⟩,passed.2⟩⟩

def counter (before : Nat) (ok : Bool) := if ok then before+1 else before

def deliver (p : Program) (xs : List V) : Bool :=
  let ok := checked xs p.method.checks
  report p.method.kind.asynchronous ok (decide (counter p.initial ok = p.after))

theorem deliver_iff {p : Program} {xs : List V} :
    deliver p xs = true ↔ Checked xs p.method.checks ∧ p.initial + 1 = p.after := by
  rw [deliver,report_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨ok,count⟩
    rw [ok] at count
    exact ⟨checked_iff.mp ok,count⟩
  · rintro ⟨observed,count⟩
    have ok := checked_iff.mpr observed
    rw [ok]
    exact ⟨rfl,count⟩

def drive (p : Program) (xs : List V) : Bool :=
  (enter (start p.method.kind xs) p.next).any fun pair => deliver p pair.1

theorem drive_iff {p : Program} {xs : List V} :
    drive p xs = true ↔ Enters xs p.method.kind p.next xs ∧ Checked xs p.method.checks ∧
      p.initial + 1 = p.after := by
  constructor
  · intro ok
    rw [drive] at ok
    cases step : enter (start p.method.kind xs) p.next with
    | none => rw [step] at ok; cases ok
    | some pair =>
      obtain ⟨ys,stage⟩ := pair
      have closed : stage = .completed := by
        cases kind : p.method.kind <;> cases request : p.next <;>
          rw [kind,request] at step <;> cases step <;> rfl
      cases closed
      have entered := enter_iff.mp step
      cases entered.forwarded
      rw [step,Option.any_some] at ok
      exact ⟨entered,deliver_iff.mp ok⟩
  · rintro ⟨entered,facts⟩
    rw [drive,enter_iff.mpr entered,Option.any_some]
    exact deliver_iff.mpr facts

end JsProof.Test262.ArgumentCalls
