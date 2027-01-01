import FlowAsyncPromiseResolveEntry

/-!
An assertion exit still has a receipt and an inspectable heap. Only an
actual ready result supplies a queue configuration to the job runner.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseResolveComposition
open AsyncPromiseResolve
open PromiseMethod (World Job Pair Call)
open PromiseMethodComposition (Small)
open PromiseNative (returned changed)
open Flow.Linear (Code effect expansion store fetch insist)


def beginEntry (h : Hooks) : Entry → Small Phase
  | .named xs => .read fun s =>
    (PromiseMethodComposition.start (.construct xs)).bind fun id =>
      (watch id doneWatch).bind fun info => .done (.inr ⟨s.fresh,info,h,none⟩)
  | .assigned name timing expected o =>
    (PromiseMethodComposition.statement (.reserve name)).bind fun _ =>
      match timing with
      | .immediate call b => immediate h name o expected call b
      | .deferred save custom prior saved x => deferred h name o expected save custom prior saved x

theorem beginEntry_eq (h : Hooks) (e : Entry) (s : World) :
    effect (beginEntry h e) s = (enter s h e).map view := by
  cases e with
  | named xs =>
    rw [beginEntry,effect,Flow.Linear.sequence,PromiseNative.head_eq,enter]
    cases PromiseMethod.start s (.construct xs) with
    | none => rfl
    | some a =>
      obtain ⟨id,t⟩ := a
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.sequence,watch_eq]
      cases register t id doneWatch <;> rfl
  | assigned name timing expected o =>
    unfold beginEntry enter
    dsimp only
    rw [Flow.Linear.resume,changed (PromiseMethodComposition.statement_exact ..)]
    cases PromiseMethod.execute s (.reserve name) with
    | none => rfl
    | some t =>
      cases timing with
      | immediate => exact immediate_eq ..
      | deferred => exact deferred_eq ..

def setup (p : File) : Small Phase :=
  (PromiseMethodComposition.scriptCode p.setup).bind fun _ =>
    (installHooks p.species).bind fun hooks => beginEntry hooks p.entry

theorem setup_eq (p : File) :
    effect (setup p) {} = p.launch.map view := by
  rw [setup,Flow.Linear.resume,changed (PromiseMethodComposition.script_exact ..),File.launch]
  cases PromiseMethod.scriptRun {} p.setup with
  | none => rfl
  | some s =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.sequence,install_eq]
    cases prepare s p.species with
    | none => rfl
    | some a => exact beginEntry_eq a.1 p.entry a.2

def ready (p : File) : Small Context :=
  (setup p).bind fun phase =>
    match phase with
    | .inr cfg => .done cfg
    | .inl _ => .blocked "assertion failed before draining jobs"

theorem ready_iff {p : File} {c : Context} {s : World} :
    effect (ready p) {} = some (c,s) ↔ p.launch = some (.ready ⟨c,s⟩) := by
  rw [ready,Flow.Linear.sequence,setup_eq]
  cases p.launch with
  | none => constructor <;> intro h <;> cases h
  | some x =>
    cases x with
    | ready x => cases x; constructor <;> intro h <;> cases h <;> rfl
    | assertion => constructor <;> intro h <;> cases h

theorem assertion_iff {p : File} {r : Receipt} {s : World} :
    Flow.VM.Trace expansion (Flow.VM.start (setup p) {}) (Flow.VM.start (.done (.inl r)) s) ↔
      p.launch = some (.assertion r s) := by
  rw [Flow.Linear.trace_iff,setup_eq]
  constructor
  · cases p.launch with
    | none => exact fun h => nomatch h
    | some x => cases x <;> intro h <;> cases h; rfl
  · intro h; rw [h]; rfl

theorem assertion_stops {p : File} {r : Receipt} {s : World}
    (stopped : Flow.VM.Trace expansion (Flow.VM.start (setup p) {})
      (Flow.VM.start (.done (.inl r)) s)) :
    effect (ready p) {} = none := by
  rw [ready,Flow.Linear.sequence,Flow.Linear.trace_iff.mp stopped]
  rfl

end JsProof.Test262.AsyncPromiseResolveComposition
