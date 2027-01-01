import FlowClassDeclare
import FlowClassGenerator
import Test262Class

/-!
An attempt keeps its completion and heap until an assertion consumes
them. A normal-only statement refuses an abrupt completion, whereas
assert.throws inspects it without undoing the attempted call.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ClassFlow
open Values Objects
open Flow (Plan Runs)
open Flow.Effect (Implements)

variable {α : Type}

def attempt (n : Nat) : Attempt → Operation Unit
  | .construct cls => transform (make n cls) (Outcome.map (fun _ => ()))
  | .invoke i => transform (call n i) (Outcome.map (fun _ => ()))
  | .resume it => transform (resume n it) (Outcome.map (fun _ => ()))

theorem attempt_iff (n : Nat) (test : Attempt) :
    Implements machine (attempt n test) (fun h => test.run (applyCode n) h) := by
  intro h a t
  cases test with
  | construct cls =>
    rw [attempt,transformed (make_iff n cls) _]
    exact map_result _ _ _
  | invoke i =>
    rw [attempt,transformed (call_iff n i) _]
    exact map_result _ _ _
  | resume it =>
    rw [attempt,transformed (resume_iff n it) _]
    exact map_result _ _ _

def success (x : Operation α) (f : α → Store → Observation × Store) : ProgramStep Observation :=
  Flow.ObjectEffect.normal x (fun a => .read fun h => .write (f a h).2 (.done (f a h).1))

theorem success_iff {x : Operation α} {op : Flow.ObjectEffect.Operation Memory α}
    (ok : Implements machine x op) (f : α → Store → Observation × Store) :
    Implements machine (success x f) (fun h => do
      let (.normal a,t) ← op h | none
      return f a t) := by
  intro h out t
  dsimp only [success]
  rw [Flow.ObjectEffect.normal_iff]
  constructor
  · rintro ⟨a,u,head,tail⟩
    rw [ok.mp head]
    rw [Runs.read_iff,Runs.write_iff,Runs.done_iff] at tail
    exact congrArg some (pair_iff.mpr tail)
  · cases eq : op h with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨c,u⟩ := pair
      cases c with
      | throwValue | typeError => intro bad; cases bad
      | normal a =>
        intro found
        refine ⟨a,u,ok.mpr eq,?_⟩
        rw [Runs.read_iff,Runs.write_iff,Runs.done_iff]
        exact pair_iff.mp (Option.some.inj (show some (f a u) = _ from found))

def remember (name : String) (id : ObjectId) (h : Store) : Store :=
  {h with extra := {h.extra with iterators := (name,id)::h.extra.iterators}}

def observeStep (n : Nat) : Statement → ProgramStep Observation
  | .make name cls => success (make n cls) fun i t =>
      (.created,{t with extra := {t.extra with locals := (name,i)::t.extra.locals}})
  | .iterator name i => transform (generator i) (fun p => (.created,remember name p.1 p.2))
  | .next source => success (resume n source) fun _ t => (.called,t)
  | .sameNext src part expected => success (resume n src) fun r t =>
      (.assertion (some true) (r.project part) expected,t)
  | .effect i => success (call n i) fun _ t => (.called,t)
  | .captured expected => .read fun h => .done (.assertion (some true) h.extra.cell expected)
  | .same i expected => success (call n i) fun v t => (.assertion (some true) v expected,t)
  | .own target proto key expected => fetch (fun h => ownCheck h target proto key) fun present =>
      .done (.assertion none (.flag (present == expected)) .undef)
  | .throws test => transform (attempt n test) (fun p => (.expectedTypeError p.1,p.2))
  | .throwsHarness test => transform (attempt n test)
      (fun p => (.assertion none (.flag (isHarnessError p.2 p.1)) .undef,p.2))

theorem observation_iff (n : Nat) (stmt : Statement) :
    Implements machine (observeStep n stmt) (fun h => observe (applyCode n) h stmt) := by
  cases stmt with
  | make name cls =>
    intro h out t
    dsimp only [observeStep,observe]
    rw [success_iff (make_iff n cls) _]
    dsimp only
    rcases construct (applyCode n) h cls with _|⟨_|_|_,_⟩ <;> rfl
  | next src | sameNext src _ _ =>
    intro h out t
    dsimp only [observeStep,observe]
    rw [success_iff (resume_iff n src) _]
    dsimp only
    rcases Generators.resume (applyCode n) h src with _|⟨_|_|_,_⟩ <;> rfl
  | effect i | same i _ =>
    intro h out t
    dsimp only [observeStep,observe]
    rw [success_iff (call_iff n i) _]
    dsimp only
    rcases invoke (applyCode n) h i with _|⟨_|_|_,_⟩ <;> rfl
  | iterator name i =>
    intro h out t
    rw [observeStep,transformed (generator_iff i) _]
    dsimp only [observe,Generators.bindName]
    cases Generators.start h i <;> rfl
  | captured expected =>
    intro h out t
    rw [observeStep,Runs.read_iff]
    exact Implements.done _
  | own target proto key expected =>
    intro h out t
    dsimp only [observeStep,fetch,observe]
    rw [Runs.read_iff]
    cases ownCheck h target proto key with
    | none => exact Implements.blocked _
    | some v => exact Implements.done _
  | throws test | throwsHarness test =>
    intro h out t
    rw [observeStep,transformed (attempt_iff n test) _]
    dsimp only [observe]
    cases test.run (applyCode n) h <;> rfl

def standard (n : Nat) (stmt : Statement) : ProgramStep Unit :=
  (observeStep n stmt).bind (fun o => Flow.ObjectEffect.require o.accepts)

theorem standard_iff {n : Nat} {stmt : Statement} {h t : Store} :
    Runs machine (standard n stmt) h () t ↔
      ∃ o, observe (applyCode n) h stmt = some (o,t) ∧ Passed o := by
  rw [standard,Runs.bind_iff]
  constructor
  · rintro ⟨o,u,run,ok⟩
    obtain ⟨accept,rfl⟩ := Flow.ObjectEffect.require_iff.mp ok
    exact ⟨o,(observation_iff n stmt).mp run,o.accepts_iff.mp accept⟩
  · rintro ⟨o,run,passed⟩
    exact ⟨o,t,(observation_iff n stmt).mpr run,
      Flow.ObjectEffect.require_iff.mpr ⟨o.accepts_iff.mpr passed,rfl⟩⟩

end JsProof.Test262.Classes.ClassFlow
