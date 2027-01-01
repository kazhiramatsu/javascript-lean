import FlowModuleLiveFile
import FlowLinearIsolate

/-!
Isolated dynamic imports run the same declaration and module-body
programs as static imports. The table can also contain synthetic rows,
so the declaration and execution equations make no table assumptions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleLiveComposition
open ModuleLive (Graph Env database)
open Flow.Linear (effect machine fetch expansion)

theorem instantiate_eq (db : Modules.Table) (g : Graph) :
    effect (instantiate db g) [] = (ModuleLive.instantiate db g).map (Prod.mk ()) :=
  Flow.Linear.saved_eq [] fun _ => Flow.VM.execution_iff.symm.trans instantiate_iff

theorem compile_eq (db : Modules.Table) (g : Graph) (s : Env) :
    effect (compile db g) s = (ModuleLive.run db s g).map (Prod.mk ()) :=
  Flow.Linear.saved_eq s fun _ => Flow.Series.execute
    (run := fun q u => ModuleLive.execute db u q) unit_iff

def linkedProgram (g : Graph) (entry : String) : Code Unit :=
  .read fun _ => fetch (Modules.link (database g) entry) fun
    | .ready => (instantiate (database g) g).bind fun _ =>
      .read fun _ => fetch (ModuleLive.plan g entry) fun sorted => compile (database g) sorted
    | _ => .blocked "link failure"

theorem linked_eq (g : Graph) (entry : String) :
    effect (linkedProgram g entry) [] = (ModuleLive.complete g entry).map (Prod.mk ()) := by
  rw [linkedProgram,effect,ModuleLive.complete]
  dsimp only
  rcases Modules.link (database g) entry with _|result
  · rfl
  · cases result with
    | invalid | missing | ambiguous => rfl
    | ready =>
      change effect ((instantiate _ g).bind _) [] = ((ModuleLive.instantiate _ g >>= _) : Option Env).map _
      rw [Flow.Linear.sequence,instantiate_eq]
      rcases ModuleLive.instantiate (database g) g with _|s
      · rfl
      · dsimp only [Option.map,Bind.bind,Option.bind]
        rw [effect]
        rcases ModuleLive.plan g entry with _|sorted
        · rfl
        · exact compile_eq _ sorted s

theorem linked_trace {g : Graph} {entry : String} {last : Env} :
    Flow.VM.Trace expansion (Flow.VM.start (linkedProgram g entry) [])
      (Flow.VM.start (.done ()) last) ↔ ModuleLive.complete g entry = some last := by
  rw [Flow.Linear.trace_iff,linked_eq]
  cases ModuleLive.complete g entry with
  | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  | some _ => constructor <;> intro h <;> cases h <;> rfl

end JsProof.Test262.ModuleLiveComposition
