import FlowLinearComponent
import FlowModuleLiveTrace

/-!
Extend a module world with private observations. Core instructions,
binding initialization and reads are lifted through a lawful projection.
Only the surrounding program can change the other world fields.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleLocals
open ModuleLive (Env V Location Cmd)
open Flow.Linear (Code Projection effect fetch insist machine)
open Flow (Runs)

variable {W A B : Type}

def query (f : W → Option A) : Code W A :=
  .read fun s => fetch (f s) fun a => .done a

def commit (f : W → Option W) : Code W Unit :=
  .read fun s => fetch (f s) fun t => .write t (.done ())

def record (f : W → W) : Code W Unit :=
  .read fun s => .write (f s) (.done ())

theorem query_eq (f : W → Option A) (s : W) :
    effect (query f) s = (f s).map (fun a => (a,s)) := by
  rw [query,effect]
  cases f s <;> rfl

theorem commit_eq (f : W → Option W) (s : W) :
    effect (commit f) s = (f s).map (Prod.mk ()) := by
  rw [commit,effect]
  cases f s <;> rfl

theorem record_eq (f : W → W) (s : W) :
    effect (record f) s = some ((),f s) := rfl

theorem after_query (f : W → Option A) (k : A → Code W B) (s : W) :
    effect ((query f).bind k) s = (f s >>= fun a => effect (k a) s) := by
  rw [Flow.Linear.sequence,query_eq]
  cases f s <;> rfl

theorem exact_step {c : Code W Unit} {s t : W} {value : Option W}
    (eq : effect c s = value.map (Prod.mk ())) :
    Runs machine c s () t ↔ value = some t := by
  rw [Flow.Linear.runs_iff,eq]
  cases value with
  | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  | some u => constructor <;> intro h <;> cases h <;> rfl

variable (l : Projection Env W)

def core (db : Modules.Table) (owner : String) (c : Cmd) : Code W Unit :=
  l.lift id (ModuleLiveComposition.command db owner c)

def initializeSlot (key : Location) (v : V) : Code W Unit :=
  l.lift id (ModuleLiveComposition.initializeSlot key v)

def read (key : Location) : Code W ModuleLive.Completion :=
  l.lift id (ModuleLiveComposition.read key)

theorem core_eq (db : Modules.Table) (owner : String) (c : Cmd) (s : W) :
    effect (core l db owner c) s =
      (ModuleLive.step db owner (l.view s) c).map (fun t => ((),l.put s t)) := by
  rw [core,Flow.Linear.lift_eq,ModuleLiveComposition.command_eq]
  cases ModuleLive.step db owner (l.view s) c <;> rfl

theorem initialize_eq (key : Location) (v : V) (s : W) :
    effect (initializeSlot l key v) s =
      (ModuleLive.initializeValue (l.view s) key v).map (fun t => ((),l.put s t)) := by
  rw [initializeSlot,Flow.Linear.lift_eq,ModuleLiveComposition.initialize_eq]
  cases ModuleLive.initializeValue (l.view s) key v <;> rfl

theorem read_eq (key : Location) (s : W) :
    effect (read l key) s =
      (ModuleLive.get (l.view s) key).map (fun v => (v,s)) := by
  rw [read,Flow.Linear.lift_eq,ModuleLiveComposition.read_eq]
  cases ModuleLive.get (l.view s) key with
  | none => rfl
  | some c =>
    change some (c,l.put s (l.view s)) = _
    rw [l.put_read]
    rfl

theorem frame {db : Modules.Table} {owner : String} {c : Cmd} {s t : W}
    (run : Runs machine (core l db owner c) s () t) :
    ModuleLive.step db owner (l.view s) c = some (l.view t) ∧ l.put s (l.view t) = t := by
  obtain ⟨small,kept⟩ := (Flow.Linear.lift_iff l).mp run
  exact ⟨ModuleLiveComposition.command_iff.mp small,kept⟩

end JsProof.Test262.ModuleLocals
