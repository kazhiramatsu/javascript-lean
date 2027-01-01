import FlowLinearIsolate
import FlowModuleNamespaceFile
import Test262ModuleImportSpace

/-!
The caller's language mode governs reference assignment and delete.
Operations such as Reflect.set keep their ordinary Boolean completion.
Both direct operations still evaluate the receiver before the key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleSpaceComposition
open ModuleImportSpace (Engine Reaction Report Request Goal Evidence observer)
open ModuleNamespace (Action Term Assertion World)
open ModuleLocals (query after_query query_eq record)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def reference (r : Request) (p : ModuleNamespace.Path) (key : ModuleNamespace.KeyExpr)
    (use : World → String → ModuleNamespace.Key → ModuleNamespace.Observed) : Code World ModuleNamespaceComposition.Result :=
  (query fun s => ModuleNamespace.target r.db s r.owner p).bind fun m =>
    (query fun s => ModuleNamespace.keyValue s r.owner key).bind fun k => query fun s => use s m k

def operand (r : Request) : Term → Code World ModuleNamespaceComposition.Result
  | .apply (.set true d) p key =>
    reference r p key fun _ m k => ModuleImportSpace.assignment m k d (ModuleImportSpace.strict r.goal)
  | .apply (.delete true) p key =>
    reference r p key fun s m k =>
      ModuleNamespace.access r.db s m k (.delete (ModuleImportSpace.strict r.goal))
  | other => ModuleNamespaceComposition.evaluate r.db r.owner other

theorem reference_eq (r p key use s) : effect (reference r p key use) s =
    (do let m ← ModuleNamespace.target r.db s r.owner p
        use s m (← ModuleNamespace.keyValue s r.owner key)).map (fun x => (x,s)) := by
  rw [reference,after_query]
  cases ModuleNamespace.target r.db s r.owner p with
  | none => rfl
  | some m =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [after_query]
    cases ModuleNamespace.keyValue s r.owner key with
    | none => rfl
    | some k => exact query_eq (fun s => use s m k) s

theorem operand_eq (r x s) : effect (operand r x) s =
    (ModuleImportSpace.operand r.db r.owner (ModuleImportSpace.strict r.goal) s x).map
      (fun v => (v,s)) := by
  have fallback := ModuleNamespaceComposition.evaluate_eq r.db r.owner x s
  cases x with
  | apply op p key =>
    cases op with
    | set strict value =>
      cases strict
      · exact fallback
      · rw [operand,reference_eq,ModuleImportSpace.operand]
    | delete strict =>
      cases strict
      · exact fallback
      · rw [operand,reference_eq,ModuleImportSpace.operand]
    | _ => exact fallback
  | _ => exact fallback

variable {r : Request} {s : World} {p : ModuleNamespace.Path} {k : ModuleNamespace.KeyExpr}
  {owner : String} {key : ModuleNamespace.Key}

theorem assignment (d : Values.Datum)
    (base : ModuleNamespace.target r.db s r.owner p = some owner)
    (name : ModuleNamespace.keyValue s r.owner k = some key) :
    Runs machine (operand r (.apply (.set true d) p k)) s
      (if ModuleImportSpace.strict r.goal then .error .typeError else .ok (.plain (.scalar d))) s := by
  rw [Flow.Linear.runs_iff,operand_eq,ModuleImportSpace.operand,base]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [name]
  cases ModuleImportSpace.strict r.goal <;> rfl

theorem reflectSet (d : Values.Datum)
    (base : ModuleNamespace.target r.db s r.owner p = some owner)
    (name : ModuleNamespace.keyValue s r.owner k = some key) :
    Runs machine (operand r (.apply (.set false d) p k)) s (.ok (.plain (.scalar (.flag false)))) s := by
  rw [Flow.Linear.runs_iff,operand_eq]
  change (ModuleNamespace.evaluate r.db s r.owner (.apply (.set false d) p k)).map _ = _
  rw [ModuleNamespace.evaluate,base]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [name]
  rfl

end JsProof.Test262.ModuleSpaceComposition
