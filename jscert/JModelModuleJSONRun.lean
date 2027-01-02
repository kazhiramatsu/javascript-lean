import JModelModuleJSONEffects
import Test262ModuleJSONExecution

/-!
Assert each prerequisite before continuing. The last action is exposed
separately so that a failing observation in a control has to occur at
the actual final statement. Imported save operations run in program order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModuleJSONRun
open Test262 Test262.ModuleJSON
open Flow (Plan System)
open ModuleJSONEffects (applyOne apply_iff)

variable {Q R : Type} {sys : System World Q R} {s t : World} {c : ModuleJSON.Scope}
  {a : ModuleJSON.Action} {b : Bool} {xs : List ModuleJSON.Action}
  {g : ModuleJSON.Graph} {ps : List ModuleJSON.Program}

def requireTrue (c : ModuleJSON.Scope) (a : ModuleJSON.Action) : Plan World Q R Unit :=
  (applyOne c a).bind fun ok => if ok then .done () else .blocked "failed prerequisite"

theorem require_iff :
    Flow.Runs sys (requireTrue c a) s () t ↔ ModuleJSON.action c s a = some (true,t) := by
  rw [requireTrue,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_|_,u,run,check⟩
    · cases check
    · cases check; exact apply_iff.mp run
  · intro h; exact ⟨true,t,apply_iff.mpr h,.done⟩

def statements (c : ModuleJSON.Scope) := Flow.Series.compile (requireTrue (Q:=Q) (R:=R) c)

theorem statements_iff :
    Flow.Runs sys (statements c xs) s () t ↔ ModuleJSON.Runs c s xs t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro h; cases Flow.Series.empty.mp h; exact .nil
    · intro h; cases h; exact .done
  | cons a xs ih =>
    rw [statements,Flow.Series.cons]
    constructor
    · rintro ⟨u,head,rest⟩; exact .cons (require_iff.mp head) (ih.mp rest)
    · intro h
      cases h with
      | cons head rest => exact ⟨_,require_iff.mpr head,ih.mpr rest⟩

def dependency (g : ModuleJSON.Graph) (p : ModuleJSON.Program) : Plan World Q R Unit :=
  statements ⟨g,p,none⟩ p.steps

theorem imports_iff :
    Flow.Runs sys (Flow.Series.compile (dependency g) ps) s () t ↔ Imports g s ps t := by
  induction ps generalizing s with
  | nil =>
    constructor
    · intro h; cases Flow.Series.empty.mp h; exact .nil
    · intro h; cases h; exact .done
  | cons p ps ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,head,rest⟩; exact .cons (statements_iff.mp head) (ih.mp rest)
    · intro h
      cases h with
      | cons head rest => exact ⟨_,statements_iff.mpr head,ih.mpr rest⟩

def observe (c : ModuleJSON.Scope) (a : ModuleJSON.Action) : Plan World Q R Bool :=
  if a.observation then applyOne c a else .blocked "expected final assertion"

theorem observation_iff : Flow.Runs sys (observe c a) s b t ↔
    a.observation = true ∧ ModuleJSON.action c s a = some (b,t) := by
  rw [observe]
  split
  next h => rw [and_iff_right h,apply_iff]
  next h =>
    constructor
    · intro k; cases k
    · intro k; exact False.elim (h k.1)

def finish (c : ModuleJSON.Scope) (xs : List ModuleJSON.Action) (a : ModuleJSON.Action) :
    Plan World Q R Bool := (statements c xs).bind fun _ => observe c a

theorem finish_iff : Flow.Runs sys (finish c xs a) s b t ↔
    ∃ u, ModuleJSON.Runs c s xs u ∧ a.observation = true ∧
      ModuleJSON.action c u a = some (b,t) := by
  rw [finish,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,u,prior,last⟩; exact ⟨u,statements_iff.mp prior,observation_iff.mp last⟩
  · rintro ⟨u,prior,last⟩; exact ⟨(),u,statements_iff.mpr prior,observation_iff.mpr last⟩

end JsProof.JSCert.Registered.ModuleJSONRun
