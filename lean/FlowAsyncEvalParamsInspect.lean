import FlowAsyncEvalParamsActivate
import Test262AsyncEvalParamsJobs

/-! Build the probes without evaluating them. A synchronous failure runs
them immediately, whereas a rejected promise runs them inside the catch
reaction. Neither path visits the second probe when the first fails. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncEvalParamsComposition
open Flow.Linear (Code effect fetch)
open AsyncEvalParams (Global Store Attempt Route Observation)

structure Probes where
  order : AsyncEvalParams.Order
  expected : Option AsyncEvalParams.Constructor
  before : Global
  after : Global

def Probes.matches (p : Probes) : Bool :=
  match p.expected with
  | some ctor => ctor == .syntax
  | none => false

def Probes.stable (p : Probes) : Bool :=
  AsyncEvalParams.same (AsyncEvalParams.property p.after) (AsyncEvalParams.property p.before)

def Probes.description (p : Probes) : Attempt := AsyncEvalParams.examine p.order p.matches p.stable

variable {W A : Type}

def inspect (p : Probes) (k : Attempt → Code W A) : Code W A :=
  match p.order with
  | .exceptionFirst => .read fun _ =>
    if p.matches then .read fun _ => k ⟨[.matches,.property],p.stable⟩
    else k ⟨[.matches],false⟩
  | .propertyFirst => .read fun _ =>
    if p.stable then .read fun _ => k ⟨[.property,.matches],p.matches⟩
    else k ⟨[.property],false⟩

theorem inspect_eq (p : Probes) (k : Attempt → Code W A) (s : W) :
    effect (inspect p k) s = effect (k p.description) s := by
  unfold inspect Probes.description
  cases p.order <;> rw [effect,AsyncEvalParams.examine]
  · cases p.matches <;> rfl
  · cases p.stable <;> rfl

inductive Channel where
  | immediate (probes : Probes)
  | later (rejected : Bool) (probes : Probes)

def Channel.route : Channel → Route
  | .immediate p => .immediate p.description
  | .later b p => .later b p.description

def schedule (p : Source) (old : Global) (out : Output) : Option Channel :=
  match p.client,out.completion with
  | .immediate,.thrown =>
    some (.immediate ⟨.exceptionFirst,some p.expected,old,out.state.global⟩)
  | .immediate,.suspended =>
    some (.immediate ⟨.exceptionFirst,none,old,out.state.global⟩)
  | .rejection order,.promise rejected =>
    some (.later rejected ⟨order,some p.expected,old,out.state.global⟩)
  | _,_ => none

theorem schedule_eq (p : Source) (old : Global) (out : Output) :
    (schedule p old out).map Channel.route = p.observe old out := by
  unfold schedule AsyncEvalParams.Program.observe
  cases p.client <;> cases out.completion <;> rfl

def activation (p : Source) (old : Global) : Code Store Channel :=
  (execute p.target).bind fun completion => .read fun s =>
    fetch (schedule p old ⟨s,completion⟩) .done

def Activated (p : Source) (old : Global) (c : Channel) (s : Store) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (activation p old) ⟨old,[],[]⟩)
    (Flow.VM.start (.done c) s)

theorem activated_iff {p : Source} {old : Global} {c : Channel} {s : Store} :
    Activated p old c s ↔ ∃ out, p.target.run old = some out ∧
      schedule p old out = some c ∧ s = out.state := by
  rw [Activated,Flow.Linear.trace_iff,activation,Flow.Linear.sequence,execute_eq]
  cases p.target.run old with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad
  | some out =>
    change effect (.read fun t => fetch (schedule p old ⟨t,out.completion⟩) .done) out.state = _ ↔ _
    rw [effect,Flow.Linear.lookup]
    constructor
    · intro hit
      refine ⟨out,rfl,?_⟩
      cases eq : schedule p old out with
      | none => rw [eq] at hit; cases hit
      | some => rw [eq] at hit; cases hit; exact ⟨rfl,rfl⟩
    · rintro ⟨_,eq,hit,rfl⟩
      cases eq
      rw [hit]; rfl

end JsProof.Test262.AsyncEvalParamsComposition
