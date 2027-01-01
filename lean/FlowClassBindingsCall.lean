import FlowClassBindingsState

/-! Every closure call dispatches an independent read or write through
    the captured scope. A rejected mutation preserves the entire state. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassBindings.BindingFlow
open Values Objects
open Flow (Runs)
open Flow.Effect (Implements)

def expand (f : Closure) : Task Answer :=
  match f.action with
  | .read name => get f.scope name
  | .write name v => set f.scope name (.scalar v)

abbrev machine := Flow.plain expand

def invoke (f : Closure) : Task Answer := .request f .done

variable {s t : State}

theorem expand_iff (f : Closure) : Implements machine (expand f) f.invoke := by
  intro s answer t
  rw [expand,Closure.invoke]
  cases f.action with
  | write => exact set_iff _ _ _
  | read name =>
    constructor
    · intro run
      obtain ⟨ok,rfl⟩ := (get_iff _ _).mp run
      dsimp only at ok ⊢
      rw [ok]
      rfl
    · intro ok
      obtain ⟨_,got,eq⟩ := Defaults.splitBind ok
      cases eq
      exact (get_iff _ _).mpr ⟨got,rfl⟩

theorem invoke_iff (f : Closure) : Implements machine (invoke f) f.invoke := by
  intro s answer t
  rw [invoke,Runs.request_iff]
  constructor
  · rintro ⟨_,_,_,run,last⟩
    cases last
    exact (expand_iff f).mp run
  · exact fun ok => ⟨trivial,_,_,(expand_iff f).mpr ok,.done⟩

def Evaluates {α : Type} (p : Task α) (s : State) (a : α) (t : State) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start p s) (Flow.VM.start (.done a) t)

theorem call_iff {f : Closure} {a} :
    Evaluates (invoke f) s a t ↔ f.invoke s = some (a,t) :=
  Flow.VM.execution_iff.trans (invoke_iff f)

theorem uninitialized (s : State) (name : String) (v : V) :
    let u := s.fresh (some name)
    Evaluates (get .inside name) u .referenceError u ∧
    Evaluates (set .inside name v) u .referenceError u := by
  obtain ⟨a,b⟩ := temporal_dead_zone s name v
  exact ⟨Flow.VM.execution_iff.mpr ((get_iff _ _).mpr ⟨a,rfl⟩),
    Flow.VM.execution_iff.mpr ((set_iff _ _ _).mpr b)⟩

theorem separate {x old} (inner : s.inner = some x) (ready : s.ready = true)
    (outer : s.outside x = some old) (v : Datum) :
    let u := s.put x (.scalar v)
    Evaluates (invoke ⟨.outside,.write x v⟩) s (.value (.scalar .undef)) u ∧
    Evaluates (invoke ⟨.outside,.read x⟩) u (.value (.scalar v)) u ∧
    Evaluates (invoke ⟨.inside,.read x⟩) u (.value .constructor) u ∧
    Evaluates (invoke ⟨.inside,.write x v⟩) u .typeError u := by
  obtain ⟨a,b,c,e⟩ := independent inner ready outer v
  exact ⟨call_iff.mpr a,call_iff.mpr b,call_iff.mpr c,call_iff.mpr e⟩

end JsProof.Test262.ClassBindings.BindingFlow
