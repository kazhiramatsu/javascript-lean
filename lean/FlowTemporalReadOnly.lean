import FlowSeries

/-!
Compositional rules for plans which read from a store before one
final update. An unsupported operation yields no terminating trace.
A represented abrupt answer is still a value in a read-only plan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPlans
open Flow (Runs)

abbrev Code (W A : Type) := Flow.Plan W Empty Unit A
abbrev Machine (W : Type) := Flow.System W Empty Unit
abbrev expansion {W : Type} : Flow.Expansion W Empty Unit := Empty.elim
abbrev system {W : Type} : Machine W := Flow.plain expansion

variable {W A B : Type} {sys : Machine W} {s t : W} {a : A}
  {f : Code W A} {g : W → Option A}

def Trace (f : Code W A) (s : W) (a : A) (t : W) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start f s) (Flow.VM.start (.done a) t)

theorem trace_iff : Trace f s a t ↔ Runs system f s a t := Flow.VM.execution_iff

def Observes (sys : Machine W) (f : Code W A) (g : W → Option A) : Prop :=
  ∀ {s a t}, Runs sys f s a t ↔ g s = some a ∧ s = t

def Updates (sys : Machine W) (f : Code W Unit) (g : W → Option W) : Prop :=
  ∀ {s t}, Runs sys f s () t ↔ g s = some t

def read (g : W → Option A) (message : String) : Code W A :=
  .read fun s =>
    match g s with
    | none => .blocked message
    | some a => .done a

def write (g : W → W) : Code W Unit := .read fun s => .write (g s) (.done ())

theorem reading (g : W → Option A) (message : String) :
    Observes sys (read g message) g := by
  intro s a t
  rw [read,Runs.read_iff]
  cases g s with
  | none => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩
  | some value =>
    rw [Runs.done_iff]
    exact and_congr ⟨congrArg some,Option.some.inj⟩ Iff.rfl

theorem writing (g : W → W) : Updates sys (write g) (fun s => some (g s)) := by
  intro s t
  rw [write,Runs.read_iff,Runs.write_iff,Runs.done_iff,and_iff_right rfl]
  exact ⟨congrArg some,Option.some.inj⟩

theorem unchanged (value : A) : Observes sys (.done value) (fun _ => some value) := by
  intro s a t
  rw [Runs.done_iff]
  exact and_congr ⟨congrArg some,Option.some.inj⟩ Iff.rfl

theorem unavailable (message : String) :
    Observes sys (.blocked message : Code W A) (fun _ => none) :=
  fun {_ _ _} => ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩

theorem stopped (message : String) : Updates sys (.blocked message) (fun _ => none) := by
  intro s t
  constructor <;> intro bad <;> cases bad

theorem observe_bind {next : A → Code W B} {more : A → W → Option B}
    (first : Observes sys f g) (rest : ∀ a, Observes sys (next a) (more a)) :
    Observes sys (f.bind next) (fun s => (g s).bind (fun a => more a s)) := by
  intro s b t
  rw [Runs.bind_iff]
  dsimp only
  constructor
  · rintro ⟨a,_,one,two⟩
    obtain ⟨hit,rfl⟩ := first.mp one
    rw [hit,Option.bind_some]
    exact (rest a).mp two
  · cases hit : g s with
    | none => rintro ⟨bad,_⟩; cases bad
    | some a => exact fun run => ⟨a,_,first.mpr ⟨hit,rfl⟩,(rest a).mpr run⟩

theorem update_bind {next : A → Code W Unit} {more : A → W → Option W}
    (first : Observes sys f g) (rest : ∀ a, Updates sys (next a) (more a)) :
    Updates sys (f.bind next) (fun s => (g s).bind (fun a => more a s)) := by
  intro s t
  rw [Runs.bind_iff]
  dsimp only
  constructor
  · rintro ⟨a,_,one,two⟩
    obtain ⟨hit,rfl⟩ := first.mp one
    rw [hit,Option.bind_some]
    exact (rest a).mp two
  · cases hit : g s with
    | none => intro bad; cases bad
    | some a => exact fun run => ⟨a,_,first.mpr ⟨hit,rfl⟩,(rest a).mpr run⟩

theorem observes_congr {g' : W → Option A} (observed : Observes sys f g)
    (same : ∀ s, g s = g' s) : Observes sys f g' := by
  intro s a t
  rw [← same s]
  exact observed

theorem updates_congr {h h' : W → Option W} {code : Code W Unit}
    (updated : Updates sys code h) (same : ∀ s, h s = h' s) : Updates sys code h' := by
  intro s t
  rw [← same s]
  exact updated

end JsProof.Test262.TemporalPlans
