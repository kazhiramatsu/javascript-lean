import Test262ClassBindingsEnvironment
import FlowEffect

/-! Class lexical reads and writes distinguish the mutable outer binding
    and the immutable inner binding, including its temporal dead zone. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassBindings.BindingFlow
open Values Objects
open Flow (Runs)
open Flow.Effect (Implements)

abbrev Task := Flow.Plan State Closure Answer

variable {α β : Type} {s t : State} {x : α}
  {sys : Flow.System State Closure Answer}

def update (f : State → State) : Task Unit := .read fun s => .write (f s) (.done ())

theorem update_iff {f : State → State} : Runs sys (update f) s () t ↔ f s = t := by
  rw [update,Runs.read_iff,Runs.write_iff,Runs.done_iff,and_iff_right rfl]

theorem update_bind {f : State → State} {k : Unit → Task α} :
    Runs sys ((update f).bind k) s x t ↔ Runs sys (k ()) (f s) x t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,a,b⟩
    cases update_iff.mp a
    exact b
  · exact fun ran => ⟨(),_,update_iff.mpr rfl,ran⟩

def Reads (sys : Flow.System State Closure Answer) (p : Task α) (f : State → Option α) : Prop :=
  ∀ {s x t}, Runs sys p s x t ↔ f s = some x ∧ s = t

def read (f : State → Option α) : Task α := .read fun s =>
  match f s with
  | some v => .done v
  | none => .blocked "unavailable class binding"

theorem read_iff (f : State → Option α) : Reads sys (read f) f := by
  intro s x t
  rw [read,Runs.read_iff]
  cases f s with
  | none => exact ⟨fun bad => (by cases bad),fun ⟨bad,_⟩ => by cases bad⟩
  | some => rw [Runs.done_iff,Option.some.injEq]

theorem pure_read (v : α) : Reads sys (.done v) (fun _ => some v) := by
  intro s x t
  rw [Runs.done_iff,Option.some.injEq]

theorem Reads.bind {p : Task α} {f : State → Option α} {k : α → Task β}
    {g : State → α → Option β} (one : Reads sys p f)
    (next : ∀ a, Reads sys (k a) (fun s => g s a)) :
    Reads sys (p.bind k) (fun s => (f s).bind (g s)) := by
  intro s y t
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,rest⟩
    obtain ⟨ok,rfl⟩ := one.mp first
    obtain ⟨got,rfl⟩ := (next _).mp rest
    exact ⟨by dsimp only; rw [ok]; exact got,rfl⟩
  · rintro ⟨run,rfl⟩
    obtain ⟨_,ok,got⟩ := Defaults.splitBind run
    exact ⟨_,_,one.mpr ⟨ok,rfl⟩,(next _).mpr ⟨got,rfl⟩⟩

def outside (name : String) : Task V := read fun s => s.outside name

def assign (name : String) (v : V) : Task Unit :=
  (outside name).bind fun _ => update fun s => s.put name v

theorem assign_iff {name v} : Runs sys (assign name v) s () t ↔ s.bind name v = some t := by
  rw [assign,Runs.bind_iff,State.bind]
  constructor
  · rintro ⟨_,_,one,last⟩
    obtain ⟨ok,rfl⟩ := (read_iff _).mp one
    cases update_iff.mp last
    rw [ok]
    rfl
  · intro ok
    obtain ⟨_,got,last⟩ := Defaults.splitBind ok
    cases last
    exact ⟨_,_,(read_iff _).mpr ⟨got,rfl⟩,update_iff.mpr rfl⟩

def get (scope : Scope) (name : String) : Task Answer := .read fun s =>
  if s.captured scope name then
    .done (if s.ready then .value .constructor else .referenceError)
  else (outside name).bind fun v => .done (.value v)

theorem get_iff (scope name) : Reads sys (get scope name) (fun s => s.get scope name) := by
  intro s a t
  dsimp only [get,State.get]
  rw [Runs.read_iff]
  split
  · exact pure_read _
  · exact Reads.bind (read_iff (fun s => s.outside name))
      (g := fun _ v => some (Answer.value v)) (k := fun v => .done (Answer.value v))
      (fun v => pure_read _)

def set (scope : Scope) (name : String) (value : V) : Task Answer := .read fun s =>
  if s.captured scope name then .done (if s.ready then .typeError else .referenceError)
  else (assign name value).bind fun _ => .done (.value (.scalar .undef))

theorem set_iff (scope name v) :
    Implements sys (set scope name v) (fun s => s.set scope name v) := by
  intro s ans t
  dsimp only [set,State.set]
  rw [Runs.read_iff]
  split
  · exact Implements.done _
  · rw [Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,_,one,last⟩
      cases last
      rw [assign_iff.mp one]
      rfl
    · intro ok
      obtain ⟨_,did,last⟩ := Defaults.splitBind ok
      cases last
      exact ⟨(),_,assign_iff.mpr did,.done⟩

end JsProof.Test262.ClassBindings.BindingFlow
