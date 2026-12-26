import Test262ClassParse
import Test262ClassInit
import Test262ClassGenerator
import Test262Assert

/- Every observation is made in the state returned by the preceding
   statement. The TypeError arm checks the completion of a synchronous
   callback. Undefined evaluator results cannot discharge any assertion. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes
open Values Objects

inductive Observation where
  | created
  | called
  | assertion (kind : Option Bool) (x y : Datum)
  | expectedTypeError (c : Objects.Completion Unit)
  deriving Repr

inductive Passed : Observation → Prop
  | created : Passed .created
  | called : Passed .called
  | assertion {k x y} : Harness.Returns k x y → Passed (.assertion k x y)
  | thrown : Passed (.expectedTypeError .typeError)

def Observation.accepts : Observation → Bool
  | .created | .called | .expectedTypeError .typeError => true
  | .assertion k x y => Harness.accepts k x y
  | .expectedTypeError _ => false

theorem Observation.accepts_iff (o : Observation) : o.accepts = true ↔ Passed o := by
  cases o with
  | created => exact ⟨fun _ => .created,fun _ => rfl⟩
  | called => exact ⟨fun _ => .called,fun _ => rfl⟩
  | assertion k x y =>
    rw [accepts,Harness.accepts_iff]
    exact ⟨.assertion,fun h => by cases h; assumption⟩
  | expectedTypeError c =>
    cases c with
    | typeError => exact ⟨fun _ => .thrown,fun _ => rfl⟩
    | normal | throwValue => constructor <;> intro h <;> cases h

def Attempt.run (f : Apply) (h : Store) : Attempt → Option Initialized
  | .construct cls => do return (← Classes.construct f h cls).map (fun _ => ())
  | .invoke i => do return (← Classes.invoke f h i).map (fun _ => ())
  | .resume it => do return (← Generators.resume f h it).map (fun _ => ())

def ownCheck (h : Store) (target : String) (prototype : Bool) (key : Text) : Option Bool := do
  let id ← if prototype then (lookup target h.extra.classes).map Installed.proto else bound h target
  let obj ← h.node id
  return (obj.own (.string key)).isSome

def observe (f : Apply) (h : Store) : Statement → Option (Observation × Store)
  | .make name cls => do
    let (.normal id,next) ← Classes.construct f h cls | none
    return (.created,{next with extra := {next.extra with locals := (name,id)::next.extra.locals}})
  | .iterator name i => do
    let next ← Generators.bindName h name i
    return (.created,next)
  | .next source => do
    let (.normal _,next) ← Generators.resume f h source | none
    return (.called,next)
  | .sameNext source part expected => do
    let (.normal r,next) ← Generators.resume f h source | none
    return (.assertion (some true) (r.project part) expected,next)
  | .effect i => do
    let (.normal _,next) ← Classes.invoke f h i | none
    return (.called,next)
  | .captured expected => some (.assertion (some true) h.extra.cell expected,h)
  | .same i expected => do
    let (.normal v,next) ← Classes.invoke f h i | none
    return (.assertion (some true) v expected,next)
  | .own target prototype key expected => do
    let present ← ownCheck h target prototype key
    return (.assertion none (.flag (present == expected)) .undef,h)
  | .throws test => do
    let (completion,next) ← test.run f h
    return (.expectedTypeError completion,next)
  | .throwsHarness test => do
    let (completion,next) ← test.run f h
    return (.assertion none (.flag (isHarnessError next completion)) .undef,next)

inductive Completes (f : Apply) : Store → List Statement → Store → Prop
  | done {h} : Completes f h [] h
  | step {h s o next rest final} :
    observe f h s = some (o,next) → Passed o → Completes f next rest final →
    Completes f h (s::rest) final

def steps (f : Apply) (h : Store) : List Statement → Option Store
  | [] => some h
  | s::ss => do
    let (o,next) ← observe f h s
    guard o.accepts
    steps f next ss

theorem steps_iff (f : Apply) (h : Store) (ss : List Statement) (final : Store) :
    steps f h ss = some final ↔ Completes f h ss final := by
  induction ss generalizing h with
  | nil =>
    constructor
    · intro eq
      cases Option.some.inj eq
      exact .done
    · intro done
      cases done
      rfl
  | cons s ss ih =>
    constructor
    · intro done
      cases observed : observe f h s with
      | none => simp only [steps,observed] at done; cases done
      | some pair =>
        obtain ⟨o,next⟩ := pair
        cases accepted : o.accepts with
        | false =>
          simp only [steps,observed,Option.bind_eq_bind,Option.bind_some,accepted] at done
          cases done
        | true =>
          refine .step observed ((Observation.accepts_iff o).mp accepted) ((ih next).mp ?_)
          simp only [steps,observed,Option.bind_eq_bind,Option.bind_some,accepted] at done
          exact done
    · intro done
      cases done with
      | step observed accepted tail =>
        have ok := (Observation.accepts_iff _).mpr accepted
        simp only [steps,observed,Option.bind_eq_bind,Option.bind_some,ok]
        exact (ih _).mpr tail

theorem rejected_unsupported (f : Apply) (h : Store) (t : Attempt) (ss : List Statement)
    (unsupported : t.run f h = none) (final : Store) :
    ¬Completes f h (.throws t::ss) final := by
  intro done
  cases done with
  | step observed _ _ =>
    simp only [observe,unsupported] at observed
    cases observed

theorem thrown_required (f : Apply) (h : Store) (t : Attempt) (ss : List Statement)
    (final : Store) (done : Completes f h (.throws t::ss) final) :
    ∃ next, t.run f h = some (.typeError,next) ∧ Completes f next ss final := by
  cases done with
  | step observed accepted rest =>
    cases ht : t.run f h with
    | none => simp only [observe,ht] at observed; cases observed
    | some pair =>
      obtain ⟨c,next⟩ := pair
      simp only [observe,ht,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at observed
      obtain ⟨rfl,rfl⟩ := observed
      cases accepted
      exact ⟨_,rfl,rest⟩

def Program.run (p : Program) (fuel : Nat) : Option Store := do
  let (.normal _,h) ← declarations (applyCode fuel) empty p.classes | none
  steps (applyCode fuel) h p.statements

def Program.success (p : Program) (fuel : Nat) : Prop :=
  ∃ h final, declarations (applyCode fuel) empty p.classes = some (.normal (),h) ∧
    Completes (applyCode fuel) h p.statements final

theorem Program.run_iff (p : Program) (fuel : Nat) :
    (p.run fuel).isSome = true ↔ p.success fuel := by
  constructor
  · intro ok
    cases init : declarations (applyCode fuel) empty p.classes with
    | none => simp only [run,init] at ok; cases ok
    | some pair =>
      obtain ⟨c,h⟩ := pair
      cases c with
      | typeError | throwValue => simp only [run,init] at ok; cases ok
      | normal u =>
        cases u
        simp only [run,init,Option.bind_eq_bind,Option.bind_some] at ok
        cases tail : steps (applyCode fuel) h p.statements with
        | none => rw [tail] at ok; cases ok
        | some final => exact ⟨h,final,init,(steps_iff _ _ _ _).mp tail⟩
  · rintro ⟨h,final,init,done⟩
    simp only [run,init,Option.bind_eq_bind,Option.bind_some,(steps_iff _ _ _ _).mpr done]
    rfl

def Program.check (p : Program) := (p.run 12).isSome

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.statements ≠ [] ∧ ∃ fuel, p.success fuel

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (nonempty : p.statements ≠ []) (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,parsed,nonempty,12,(p.run_iff _).mp ok⟩

end JsProof.Test262.Classes
