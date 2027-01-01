import FlowClassBindingsCall
import Test262ClassBindingsInvoke

/-! Read the call target before dispatch. A prototype method selection
    certifies both ordinary data property reads in the projected heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassBindings.BindingFlow
open Values Objects
open Flow (Runs)
open Flow.Effect (Implements)

variable {s t : State} {target : Path}

def select : Path → Task Closure
  | .binding x =>
    (outside x).bind fun
    | .closure f => .done f
    | _ => .blocked "binding is not callable"
  | .member x k =>
    (outside x).bind fun
    | .constructor => read fun s => Defaults.lookup k s.methods
    | _ => .blocked "expected the class holder"

theorem select_iff (target : Path) : Reads machine (select target) (fun s => target.resolve s) := by
  intro s f t
  cases target with
  | binding x =>
    dsimp only [select,Path.resolve]
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨v,_,read,last⟩
      obtain ⟨ok,rfl⟩ := (read_iff _).mp read
      rw [ok]
      cases v <;> cases last
      exact ⟨rfl,rfl⟩
    · rintro ⟨ok,rfl⟩
      obtain ⟨v,got,last⟩ := Defaults.splitBind ok
      cases v <;> cases last
      exact ⟨_,_,(read_iff _).mpr ⟨got,rfl⟩,.done⟩
  | member x k =>
    dsimp only [select,Path.resolve]
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨v,_,read,last⟩
      obtain ⟨ok,rfl⟩ := (read_iff _).mp read
      rw [ok]
      cases v with
      | constructor => exact (read_iff _).mp last
      | _ => cases last
    · rintro ⟨ok,rfl⟩
      obtain ⟨v,got,last⟩ := Defaults.splitBind ok
      cases v with
      | constructor =>
        exact ⟨_,_,(read_iff _).mpr ⟨got,rfl⟩,(read_iff _).mpr ⟨last,rfl⟩⟩
      | _ => cases last

theorem resolved {f} (ok : Evaluates (select target) s f t) :
    Selected s target f ∧ s = t := by
  obtain ⟨got,rfl⟩ := (select_iff _).mp (Flow.VM.execution_iff.mp ok)
  exact ⟨selected got,rfl⟩

def call (target : Path) : Task Answer := (select target).bind invoke

theorem call_path_iff (target : Path) :
    Implements machine (call target) (fun s => target.invoke s) := by
  intro s a t
  dsimp only [call,Path.invoke]
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,found,ran⟩
    obtain ⟨got,rfl⟩ := (select_iff _).mp found
    dsimp only at got
    rw [got]
    exact (invoke_iff _).mp ran
  · intro ok
    obtain ⟨_,got,done⟩ := Defaults.splitBind ok
    exact ⟨_,_,(select_iff _).mpr ⟨got,rfl⟩,(invoke_iff _).mpr done⟩

theorem origin (ok : Evaluates (call target) s .typeError t) :
    ∃ x v, Selected s target ⟨.inside,.write x v⟩ ∧
      s.inner = some x ∧ s.ready = true ∧ t = s :=
  invoked_error ((call_path_iff target).mp (Flow.VM.execution_iff.mp ok))

end JsProof.Test262.ClassBindings.BindingFlow
