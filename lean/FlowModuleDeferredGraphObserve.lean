import FlowModuleDeferredGraphRead
import FlowSeries

/-!
Root instructions consume and preserve the current world, including
captured namespaces. Comparisons are made at their source positions.
Clearing the event log does not reset module state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDeferredGraphComposition
open ModuleDeferredGraph (World Task Edge Parent Promises Reaction awaited ended quiet)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

open ModuleDeferredGraph (Step Context equalLog)

def command (p : Graph) : Step → Code Context Unit
  | .length n => .read fun s =>
    fetch s.world.events fun xs => insist (xs.length == n) (.done ())
  | .compare xs => .read fun s =>
    fetch s.world.events fun es => insist (equalLog es xs) (.done ())
  | .clear => .read fun s =>
    .write {s with world := {s.world with events := some []}} (.done ())
  | .enter x k => (read p x k).bind fun _ => .done ()
  | .capture name x k => (read p x k).bind fun
    | .deferred m => .read fun s => .write {s with captured := (name,m)::s.captured} (.done ())
    | .scalar _ => .blocked "expected namespace"
  | .value x k v => (read p x k).bind fun
    | .scalar actual => insist (Harness.same actual v) (.done ())
    | .deferred _ => .blocked "expected primitive"
  | .tag x v => .read fun s =>
    fetch (ModuleDeferredGraph.owner p s x) fun _ =>
      fetch (ModuleDeferred.ordinary .tag) fun d =>
        insist (decide (d.value = ModuleLive.V.scalar (.text v))) (.done ())

theorem command_eq (p a s) :
    effect (command p a) s = (ModuleDeferredGraph.apply p s a).map (Prod.mk ()) := by
  cases a with
  | length n =>
    rw [command,effect,ModuleDeferredGraph.apply]
    cases s.world.events with
    | none => rfl
    | some xs =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind]
      cases xs.length == n <;> rfl
  | compare xs =>
    rw [command,effect,ModuleDeferredGraph.apply]
    cases s.world.events with
    | none => rfl
    | some es =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind]
      cases equalLog es xs <;> rfl
  | clear => rfl
  | enter =>
    rw [command,Flow.Linear.sequence,read_eq,ModuleDeferredGraph.apply]
    rcases ModuleDeferredGraph.read _ _ _ _ with _|⟨_,_⟩ <;> rfl
  | capture =>
    rw [command,Flow.Linear.sequence,read_eq,ModuleDeferredGraph.apply]
    rcases ModuleDeferredGraph.read _ _ _ _ with _|⟨_,_|_⟩ <;> rfl
  | value _ _ v =>
    rw [command,Flow.Linear.sequence,read_eq,ModuleDeferredGraph.apply]
    rcases ModuleDeferredGraph.read _ _ _ _ with _|⟨_,⟨actual⟩|_⟩
    · rfl
    · dsimp only [Prod.swap,Option.map,Option.bind_eq_bind,Option.bind]
      cases Harness.same actual v <;> rfl
    · rfl
  | tag x v =>
    rw [command,effect,ModuleDeferredGraph.apply]
    cases ModuleDeferredGraph.owner _ _ _ with
    | none => rfl
    | some =>
      dsimp only [ModuleDeferred.ordinary,fetch,Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.test]
      cases decide (ModuleLive.string "Deferred Module" = ModuleLive.V.scalar (.text v)) <;> rfl

abbrev observations (p : Graph) := Flow.Series.compile (command p)

variable {p : Graph} {s t : Context} {steps tail : List Step}

theorem command_iff {a : Step} :
    Runs machine (command p a) s () t ↔ ModuleDeferredGraph.apply p s a = some t := by
  rw [Flow.Linear.runs_iff,command_eq]
  cases ModuleDeferredGraph.apply _ _ _ <;> constructor <;> intro h <;> cases h <;> rfl

theorem observations_iff :
    Runs machine (observations p steps) s () t ↔ ModuleDeferredGraph.Follows p s steps t := by
  induction steps generalizing s with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; exact .done
  | cons a rest ih =>
    rw [observations,Flow.Series.compile,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,_,first,tail⟩
      exact .cons (command_iff.mp first) (ih.mp tail)
    · intro h
      cases h with
      | cons first tail => exact ⟨(),_,command_iff.mpr first,ih.mpr tail⟩

theorem append :
    Runs machine (observations p (steps ++ tail)) s () t ↔
      ∃ mid, Runs machine (observations p steps) s () mid ∧
        Runs machine (observations p tail) mid () t := Flow.Series.append

theorem compared {xs} (h : Runs machine (command p (.compare xs)) s () t) :
    s.world.events = some xs ∧ t = s := ModuleDeferredGraph.compared (command_iff.mp h)

end JsProof.Test262.ModuleDeferredGraphComposition
