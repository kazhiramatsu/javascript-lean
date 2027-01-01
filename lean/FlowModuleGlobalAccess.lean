import FlowModuleLocals
import Test262ModuleGlobalRun

/-!
A helper returns the saved realm object, while a bare call requires the
host's string compilation permission. Captures and registered callbacks
write to module slots. Only explicit property writes modify the global
object, even when a global and a lexical binding share a spelling.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleGlobalComposition
open ModuleGlobal (World Host Action Receiver Source)
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

abbrev Code := Flow.Linear.Code World

def locals : Flow.Linear.Projection ModuleLive.Env World :=
  Flow.Linear.projection World.locals (fun s t => {s with locals := t})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def bindValue (key : ModuleLive.Location) (value : ModuleLive.V) : Code Unit :=
  locals.lift id (ModuleLiveComposition.discard (ModuleLiveComposition.assign key value))

def acquire (h : Host) (via : Source) : Code Unit :=
  .read fun _ => fetch (ModuleGlobal.acquire h via) fun
    | .globalObject => record fun s => {s with helpers := s.helpers + ModuleGlobal.count via}
    | _ => .blocked "expected global object"

def access (h : Host) (owner : String) : Receiver → Code Unit
  | .direct via => acquire h via
  | .alias x =>
    (ModuleLocals.read locals ⟨owner,x⟩).bind fun
      | .value .globalObject => .done ()
      | _ => .blocked "expected global object alias"

def invoke (key : String) : Code Unit :=
  (query fun s => ModuleGlobal.find key s.props).bind fun
    | .update binding d => bindValue binding (.scalar d)
    | .data _ => .blocked "unknown callback"

theorem bindValue_eq (key : ModuleLive.Location) (v : ModuleLive.V) (s : World) :
    effect (bindValue key v) s =
      (ModuleLive.normal (ModuleLive.setValue s.locals key v)).map (fun t => ((),{s with locals := t})) := by
  rw [bindValue,Flow.Linear.lift_eq,ModuleLiveComposition.discard_eq,
    ModuleLiveComposition.assign_eq]
  change (Option.map _ (Option.map _ (ModuleLive.normal (ModuleLive.setValue s.locals key v)))) = _
  cases ModuleLive.normal (ModuleLive.setValue s.locals key v) <;> rfl

theorem access_eq (h : Host) (owner : String) (receiver : Receiver) (s : World) :
    effect (access h owner receiver) s = (ModuleGlobal.access h owner s receiver).map (Prod.mk ()) := by
  cases receiver with
  | direct via =>
    rw [access,acquire,effect,ModuleGlobal.access]
    rcases ModuleGlobal.acquire h via with _|(_|_|_|_) <;> rfl
  | alias x =>
    rw [access,Flow.Linear.sequence,ModuleLocals.read_eq,ModuleGlobal.access]
    change (Option.map _ (ModuleLive.get s.locals ⟨owner,x⟩) >>= _) = _
    cases ModuleLive.get s.locals ⟨owner,x⟩ with
    | none => rfl
    | some r => cases r with
      | raised => rfl
      | value v => cases v <;> rfl

theorem invoke_eq (key : String) (s : World) :
    effect (invoke key) s = (ModuleGlobal.invoke s key).map (Prod.mk ()) := by
  rw [invoke,after_query,ModuleGlobal.invoke]
  rcases ModuleGlobal.find key s.props with _|⟨_⟩|⟨binding,d⟩
  · rfl
  · rfl
  · change effect (bindValue binding (.scalar d)) s = _
    rw [bindValue_eq]
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases ModuleLive.normal (ModuleLive.setValue s.locals binding (.scalar d)) <;> rfl

theorem access_frame {h : Host} {owner : String} {base : Receiver} {s t : World}
    (ok : Runs machine (access h owner base) s () t) :
    t.locals = s.locals ∧ t.props = s.props ∧ t.helpers = s.helpers +
      (match base with | .direct via => ModuleGlobal.count via | .alias _ => 0) := by
  rw [ModuleLocals.exact_step (access_eq h owner base s)] at ok
  cases base with
  | direct via =>
    rw [ModuleGlobal.access] at ok
    obtain ⟨obj,_,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    cases obj <;> cases rest
    exact ⟨rfl,rfl,rfl⟩
  | alias x =>
    rw [ModuleGlobal.access] at ok
    obtain ⟨out,_,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    cases out with
    | raised => cases rest
    | value v =>
      cases v <;> cases rest
      exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.ModuleGlobalComposition
