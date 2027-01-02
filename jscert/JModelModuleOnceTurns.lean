import JModelModuleLogic
import JModelModuleStep
import FlowLinear
import Test262DynamicOnce

/-!
The first element job may run before publication of the second
namespace. Distinguish that case from settling both promises first.
The intermediate aggregate and all engine states are explicit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.OnceTurns

attribute [local congr] ModuleLogic.witness ModuleLogic.transition
open Test262 Test262.DynamicOnce
open ModuleImportSpace (namespaceValue)
open Flow (Runs)
open Flow.Linear (machine)

variable {observe reverse together : Bool} {b : Batch}

def Step {S : Type} (f : S → Option S) (s t : S) :=
  Runs machine (ModuleStep.changeState f) (s,()) () (t,())

theorem step_iff {S} {f : S → Option S} {s t} : Step f s t ↔ f s = some t := by
  rw [Step,ModuleStep.step,and_iff_left rfl]

def Settle (id : Nat) (e u : Engine) :=
  Step (fun e => e.settle id namespaceValue) e u

def Between (id : Nat) (together : Bool) (e : Engine) (b : Batch) :=
  if together then ∃ u, Settle id e u ∧ Step collect ⟨u,{},[]⟩ b
  else ∃ a u, Step collect ⟨e,{},[]⟩ a ∧ Settle id a.e u ∧ {a with e := u} = b

def nextBatch (id : Nat) (together : Bool) (e : Engine) : Option Batch :=
    if together then do
      let u ← e.settle id namespaceValue
      collect ⟨u,{},[]⟩
    else do
      let a ← collect ⟨e,{},[]⟩
      let u ← a.e.settle id namespaceValue
      pure {a with e := u}

theorem between_iff {id : Nat} {e : Engine} : Between id together e b ↔
    nextBatch id together e = some b := by
  simp only [nextBatch,Between,Settle,step_iff]
  split
  · exact Objects.Assign.bind_some_iff.symm
  · constructor
    · rintro ⟨a,u,h,settled,rfl⟩
      exact Objects.Assign.bind_some_iff.mpr ⟨_,h,Objects.Assign.bind_some_iff.mpr ⟨_,settled,rfl⟩⟩
    · intro h
      obtain ⟨a,h,q⟩ := Objects.Assign.bind_some_iff.mp h
      obtain ⟨u,settled,eq⟩ := Objects.Assign.bind_some_iff.mp q
      exact ⟨a,u,h,settled,Option.some.inj eq⟩

def Paired (observe reverse together : Bool) (b : Batch) :=
  ∃ e u a, DynamicOnce.start observe = some e ∧
    Settle (if reverse then 1 else 0) e u ∧ Between (if reverse then 0 else 1) together u a ∧
    Step collect a b

theorem paired_iff : Paired observe reverse together b ↔ paired observe reverse together = some b := by
  have same : paired observe reverse together = (DynamicOnce.start observe >>= fun e =>
      e.settle (if reverse then 1 else 0) namespaceValue >>= fun u =>
      nextBatch (if reverse then 0 else 1) together u >>= collect) := by
    cases together <;> simp only [paired,nextBatch,Bool.false_eq_true,ite_true,ite_false,ModuleLogic.assoc]
  rw [Paired,same]
  constructor
  · rintro ⟨e,u,a,init,one,h,done⟩
    exact Objects.Assign.bind_some_iff.mpr ⟨_,init,Objects.Assign.bind_some_iff.mpr
      ⟨u,step_iff.mp one,Objects.Assign.bind_some_iff.mpr ⟨a,between_iff.mp h,step_iff.mp done⟩⟩⟩
  · intro h
    obtain ⟨e,init,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨u,one,h⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨a,k,done⟩ := Objects.Assign.bind_some_iff.mp h
    exact ⟨e,u,a,init,step_iff.mpr one,between_iff.mpr k,step_iff.mpr done⟩

theorem slots (h : Paired observe reverse together b) : Joined observe reverse b := by
  obtain ⟨a,ok,j⟩ := joined observe reverse together
  cases Option.some.inj ((paired_iff.mp h).symm.trans ok)
  exact j

end JsProof.JSCert.Registered.OnceTurns
