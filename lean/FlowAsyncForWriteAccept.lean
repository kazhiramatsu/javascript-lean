import FlowAsyncForWriteRun

/-! The observer must match the actual completion. Independently read
    the original promise and check its result. Next require the final
    generator state, queue and host report in the shared component. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncForWriteComposition
open AsyncForWrite (World Job Exit)
open Destructuring (State)
open Flow (Runs)

variable {m : System} {strict helpers : Bool} {p : AsyncForWrite.Program}
  {s t : World} {jobs : List Job}

def insist (b : Bool) (next : Code Unit) : Code Unit :=
  if b then next else .blocked "unexpected async assignment result"

theorem insist_iff {b : Bool} {next : Code Unit} :
    Runs m (insist b next) s () t ↔ b = true ∧ Runs m next s () t := by
  cases b with
  | true => exact ⟨fun r => ⟨rfl,r⟩,And.right⟩
  | false =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad

def response (form : AsyncGen.Form) (r : Exit) (next : Code Unit) : Code Unit :=
  .read fun w =>
    match w.core.tasks.lookup 0 with
    | some (.settled result) => insist (AsyncForBinding.delivered form w.core r result) next
    | _ => .blocked "expected a settled entry promise"

theorem response_iff {form : AsyncGen.Form} {r : Exit} {next : Code Unit} :
    Runs m (response form r next) s () t ↔
      s.response form r = true ∧ Runs m next s () t := by
  rw [response,Runs.read_iff,AsyncForWrite.World.response]
  cases s.core.tasks.lookup 0 with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad
  | some promise =>
    cases promise with
    | pending =>
      constructor
      · intro bad; cases bad
      · rintro ⟨bad,_⟩; cases bad
    | settled => exact insist_iff

theorem Installed.terminal (fit : Installed m) (q : AsyncGen.Program) :
    Runs m ((core q).lift id AsyncGenComposition.terminal) s () t ↔
      AsyncGen.Accepted s.core ∧ s = t := by
  constructor
  · intro ran
    obtain ⟨⟨⟩,w,test,_,rfl⟩ := ((fit.async q).iff id).mp ran
    obtain ⟨ok,rfl⟩ := AsyncGenComposition.terminal_iff.mp test
    exact ⟨ok,rfl⟩
  · rintro ⟨ok,rfl⟩
    exact (fit.async q).forward id (AsyncGenComposition.terminal_iff.mpr ⟨ok,rfl⟩) rfl

def validate (p : AsyncForWrite.Program) : Code Unit :=
  .read fun w =>
    match w.stage with
    | .observed r d _ =>
      insist (p.observer.listener.matches d r) <|
        response p.form r <|
          (core (AsyncForWrite.protocol p w.start.value)).lift id AsyncGenComposition.terminal
    | _ => .blocked "expected callback observation"

theorem Installed.validate (fit : Installed m) :
    Runs m (validate p) s () t ↔ AsyncForWrite.Accepted p s ∧ s = t := by
  rw [AsyncForWriteComposition.validate,Runs.read_iff,AsyncForWrite.Accepted,
    AsyncForWrite.World.valid]
  cases s.stage with
  | observed =>
    rw [insist_iff,response_iff,fit.terminal,Bool.and_eq_true,and_assoc,and_assoc]
  | _ =>
    constructor
    · intro bad; cases bad
    · rintro ⟨⟨bad,_⟩,_⟩; cases bad

def compile (strict helpers : Bool) (p : AsyncForWrite.Program) : Code (List Job) :=
  (program strict helpers p).bind fun history => (validate p).bind fun _ => .done history

def Execution (strict helpers : Bool) (p : AsyncForWrite.Program)
    (jobs : List Job) (t : World) : Prop :=
  Flow.VM.Trace (expansion strict helpers p) (Flow.VM.start (compile strict helpers p) initial)
    (Flow.VM.start (.done jobs) t)

theorem execution_iff : Execution strict helpers p jobs t ↔
    Evaluates strict helpers p jobs t ∧ AsyncForWrite.Accepted p t := by
  rw [Execution,Flow.VM.execution_iff,compile,Runs.bind_iff,Evaluates,Flow.VM.execution_iff]
  constructor
  · rintro ⟨history,s,run,tail⟩
    obtain ⟨_,_,ok,done⟩ := Runs.bind_iff.mp tail
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
    obtain ⟨valid,rfl⟩ := (installed _ _ _).validate.mp ok
    exact ⟨run,valid⟩
  · rintro ⟨run,valid⟩
    exact ⟨_,_,run,Runs.bind_iff.mpr
      ⟨(),t,(installed _ _ _).validate.mpr ⟨valid,rfl⟩,.done⟩⟩

end JsProof.Test262.AsyncForWriteComposition
