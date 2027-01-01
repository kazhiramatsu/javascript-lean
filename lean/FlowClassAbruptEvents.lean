import FlowClassAbruptMachine

/-! Sequential composition enters the continuation only on normal
    completion. A thrown result keeps its heap and full event prefix. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.KeyAbruptFlow
open Values Objects KeyAbrupt
open Flow (Runs)
open Flow.Effect (Implements)

variable {s t : Store} {out : Reply} {op : Step} {f : Meaning}

def record (earlier : List Event) (op : Step) : Step :=
  op.bind fun v => .done {v with events := earlier ++ v.events}

theorem record_iff (earlier : List Event) (ran : Models op f) :
    Models (record earlier op) (fun h => do
      let result ← f h
      return result.record earlier) := by
  intro s v t
  dsimp only [record]
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    cases last
    rw [ran.mp first]; rfl
  · intro ok
    obtain ⟨o,first,last⟩ := splitBind ok
    refine ⟨_,_,ran.at first,?_⟩
    cases v
    cases last
    exact .done

def follow (op : Step) (k : JSVal → Step) : Step :=
  op.bind fun v =>
  match v.status with
  | .error _ => .done v
  | .ok x => record v.events (k x)

theorem follow_iff {k : JSVal → Step} {g : JSVal → Meaning}
    (ran : Models op f) (tail : ∀ x, Models (k x) (g x)) :
    Models (follow op k) (fun h => do
      let result ← f h
      result.continue g) := by
  intro w result u
  dsimp only [follow]
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨⟨status,events⟩,t,first,rest⟩
    rw [ran.mp first]
    cases status with
    | error => cases rest; rfl
    | ok x => exact (record_iff events (tail x)).mp rest
  · intro ok
    obtain ⟨o,first,last⟩ := splitBind ok
    refine ⟨_,_,ran.at first,?_⟩
    obtain ⟨status,t,events⟩ := o
    cases status with
    | error =>
      cases result
      cases last
      exact .done
    | ok x => exact (record_iff events (tail x)).mpr last

theorem skipped {fault : Fault} {events : List Event}
    (raised : Runs machine op s ⟨.error fault,events⟩ t) (k : JSVal → Step) :
    Runs machine (follow op k) s ⟨.error fault,events⟩ t :=
  Runs.bind_iff.mpr ⟨_,_,raised,.done⟩

def fetch {α β : Type} (get : Store → Option α) (k : α → Task β) : Task β :=
  .read fun h =>
  match get h with
  | some x => k x
  | none => .blocked "unsupported computed name"

theorem fetch_iff {α : Type} {get : Store → Option α} {k : α → Step} {g : α → Meaning}
    (tail : ∀ x, Models (k x) (g x)) :
    Models (fetch get k) (fun h => (get h).bind fun x => g x h) := by
  intro h v t
  dsimp only [fetch]
  rw [Runs.read_iff]
  cases get h with
  | some x => exact tail x
  | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩

def call (scope : Scope) (fn receiver : JSVal) (args : List JSVal) : Step :=
  match scope.callable fn with
  | none => typeError
  | some code => record [.invoke fn receiver args] (invoke code receiver)

theorem call_iff (scope : Scope) (fn receiver : JSVal) (args : List JSVal) :
    Models (call scope fn receiver args) (fun h => KeyAbrupt.call scope h fn receiver args) := by
  intro h out u
  dsimp only [call,KeyAbrupt.call]
  cases scope.callable fn with
  | none => exact failed
  | some code => exact record_iff _ (invoke_iff code receiver)

end JsProof.Test262.Classes.KeyAbruptFlow
