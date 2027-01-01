import FlowModuleLocals
import Test262DynamicOptionAdopt

/-!
An awaited argument suspends before creation of the import promise.
Explicitly pop the await, assimilation, forwarding and notification
jobs. Both host publication orders preserve the full resolver state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 8192
namespace JsProof.Test262.DynamicOptionComposition.Load
open DynamicOption.Load
open Flow.Linear (Code effect fetch insist machine expansion)
open ModuleDynamic (returned)
open ModuleImportSpace (namespaceValue result)

open ModuleLocals (commit record)
open PromiseMethod (Job World)

def fresh : World := {nextObject := 1}

def pop : Code World Job := .action Adopt.pop "missing promise job"

def allocate := record World.allocate

def launch : Code World Unit :=
  allocate.bind fun _ => allocate.bind fun _ =>
    (commit fun s : World => s.attempt ⟨1,1⟩ returned).bind fun _ =>
    (commit fun s : World => s.listen 1 0 Adopt.resume).bind fun _ =>
    allocate.bind fun _ => (commit fun s : World => s.listen 0 2 Adopt.use).bind fun _ =>
    allocate.bind fun _ => commit fun s : World => s.listen 2 3 Adopt.notify

def unwind : Code World Unit :=
  launch.bind fun _ =>
    pop.bind fun
      | (.restore outer _,r) =>
          insist (decide (r = returned)) <| allocate.bind fun _ =>
            commit fun s : World => s.attempt outer (.fulfilled (.promise 4))
      | _ => .blocked "await reaction expected"

def subscribe : Code World Unit :=
  pop.bind fun
    | (.assimilate id v method,_) => commit fun s => PromiseMethod.assimilate s id v method
    | _ => .blocked "assimilation expected"

def adopted (early : Bool) : Code World Unit :=
  unwind.bind fun _ =>
    (if early then (commit Adopt.publish).bind fun _ => subscribe
     else subscribe.bind fun _ => commit Adopt.publish).bind fun _ =>
      pop.bind fun
        | (.forward target ignored,r) => commit fun s => PromiseMethod.forward s target ignored r
        | _ => .blocked "forwarding expected"

def complete (passed : Bool) : Code World Async.Outcome :=
  pop.bind fun
    | (.reaction user _,v) =>
      insist (decide (v = namespaceValue)) <|
        (commit fun s : World => s.attempt user (result passed)).bind fun _ =>
          pop.bind fun
            | (.reaction done _,r) =>
              (commit fun s : World => s.attempt done returned).bind fun _ => .done r
            | _ => .blocked "terminal reaction expected"
    | _ => .blocked "user reaction expected"

theorem launch_eq : effect launch fresh = Adopt.launch.map (Prod.mk ()) := rfl

theorem suspended :
    ∃ s, Flow.Runs machine launch fresh () s ∧ s.tasks.fresh = 4 ∧
      s.tasks.queue = [(Adopt.resume,returned)] ∧ s.tasks.lookup 4 = none := by
  obtain ⟨s,h,count,jobs,_,_,absent⟩ := Adopt.suspended
  exact ⟨s,Flow.Linear.runs_iff.mpr (by rw [launch_eq,h]; rfl),count,jobs,absent⟩

theorem unwind_eq : effect unwind fresh = Adopt.unwind.map (Prod.mk ()) := rfl

theorem adopted_eq (early : Bool) :
    effect (adopted early) fresh = (Adopt.ready early).map (Prod.mk ()) := by
  cases early <;> rfl

def Adopted (early passed : Bool) (s : World) (answer : Async.Outcome) (t : World) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (adopted early) fresh) (Flow.VM.start (.done ()) s) ∧
  Flow.VM.Trace expansion (Flow.VM.start (complete passed) s) (Flow.VM.start (.done answer) t)

theorem adopted_iff {early passed : Bool} {s t : World} {answer : Async.Outcome} :
    Adopted early passed s answer t ↔
      Adopt.ready early = some s ∧ Adopt.after s passed = some (answer,t) := by
  rw [Adopted,Flow.Linear.trace_iff,Flow.Linear.trace_iff]
  have ready : effect (adopted early) fresh = some ((),s) ↔ Adopt.ready early = some s :=
    Flow.Linear.runs_iff.symm.trans (ModuleLocals.exact_step (adopted_eq early))
  have done (h : Adopt.ready early = some s) : effect (complete passed) s = Adopt.after s passed := by
    cases early <;> cases h <;> cases passed <;> rfl
  constructor
  · rintro ⟨run,rest⟩
    exact ⟨ready.mp run,(done (ready.mp run)).symm.trans rest⟩
  · rintro ⟨run,rest⟩
    exact ⟨ready.mpr run,(done run).trans rest⟩

end JsProof.Test262.DynamicOptionComposition.Load
