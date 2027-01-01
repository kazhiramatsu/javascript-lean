import FlowModuleLocals
import Test262ModuleNamespaceEval

/-!
Namespace expressions are read-only in this fragment. Keep target and
property-key evaluation in source order and retain thrown completions
as values for the assertion that observes them.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleNamespaceComposition
open ModuleNamespace (World Item Term Action Assertion)
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

abbrev Code := Flow.Linear.Code World
abbrev Result := ModuleNamespace.Outcome Item

def locals : Flow.Linear.Projection ModuleLive.Env World :=
  Flow.Linear.projection World.locals (fun s t => {s with locals := t})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def via (db : Modules.Table) (owner : String) (p : ModuleNamespace.Path)
    (k : String → World → ModuleNamespace.Observed) : Code Result :=
  (query fun s => ModuleNamespace.target db s owner p).bind fun m => query (k m)

def evaluate (db : Modules.Table) (owner : String) : Term → Code Result
  | .apply op p key =>
    (query fun s => ModuleNamespace.target db s owner p).bind fun m =>
      (query fun s => ModuleNamespace.keyValue s owner key).bind fun k =>
        query fun s => ModuleNamespace.access db s m k op
  | .proto op p => via db owner p fun m s => ModuleNamespace.proto s owner m op
  | .list op p => via db owner p fun m s =>
      ModuleNamespace.chain (ModuleNamespace.keys db s.locals m op) fun xs =>
        ModuleNamespace.yes (.keys xs)
  | .freeze p => via db owner p fun m s =>
      ModuleNamespace.plain (ModuleNamespace.freeze db s.locals m)
  | .frozen p negated => via db owner p fun m s =>
      ModuleNamespace.chain (ModuleNamespace.isFrozen db s.locals m) fun b =>
        ModuleNamespace.flag (if negated then !b else b)
  | .enumerate p => via db owner p fun m s =>
      ModuleNamespace.chain (ModuleNamespace.first db s.locals m) fun enters =>
        if enters then ModuleNamespace.abrupt .test else ModuleNamespace.yes (.plain ModuleLive.undef)
  | .literal d => .done (.ok (.plain (.scalar d)))
  | .object => .done (.ok .object)
  | .symbol => .done (.ok .symbol)
  | .typeOfSetPrototype => .done (.ok (.plain (ModuleLive.string "function")))
  | .localName x => query fun s => ModuleNamespace.localValue s owner x
  | .get x k => query fun s => ModuleNamespace.property db s owner x k
  | t@(.typeOfMember ..) | t@(.lengthTest ..) | t@(.tagTest ..) =>
    query fun s => ModuleNamespace.evaluate db s owner t

theorem via_eq (db : Modules.Table) (owner : String) (p : ModuleNamespace.Path)
    (k : String → World → ModuleNamespace.Observed) (s : World) :
    effect (via db owner p k) s =
      (ModuleNamespace.target db s owner p >>= fun m => k m s).map (fun v => (v,s)) := by
  rw [via,after_query]
  cases ModuleNamespace.target db s owner p with
  | none => rfl
  | some m => exact query_eq (k m) s

theorem evaluate_eq (db : Modules.Table) (owner : String) (x : Term) (s : World) :
    effect (evaluate db owner x) s =
      (ModuleNamespace.evaluate db s owner x).map (fun v => (v,s)) := by
  cases x with
  | apply op p key =>
    rw [evaluate,after_query,ModuleNamespace.evaluate]
    cases ModuleNamespace.target db s owner p with
    | none => rfl
    | some m =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [after_query]
      cases ModuleNamespace.keyValue s owner key with
      | none => rfl
      | some k => exact query_eq (fun s => ModuleNamespace.access db s m k op) s
  | proto | list | freeze | frozen | enumerate =>
    rw [evaluate,via_eq,ModuleNamespace.evaluate]
  | localName | get | typeOfMember | lengthTest | tagTest =>
    rw [evaluate,query_eq] <;> rfl
  | _ => rfl

def verdict (db : Modules.Table) (owner : String) : Assertion → Code Bool
  | .same equal l r =>
    (evaluate db owner l).bind fun
      | .error _ => .blocked "abrupt left operand"
      | .ok left =>
        (evaluate db owner r).bind fun
          | .error _ => .blocked "abrupt right operand"
          | .ok right => fetch (ModuleNamespace.compare left right) fun same => .done (same == equal)
  | .throws expected x =>
    (evaluate db owner x).bind fun
      | .error actual => .done (expected == actual)
      | .ok _ => .done false

theorem verdict_eq (db : Modules.Table) (owner : String) (a : Assertion) (s : World) :
    effect (verdict db owner a) s =
      (ModuleNamespace.verdict db s owner a).map (fun v => (v,s)) := by
  cases a with
  | same equal l r =>
    rw [verdict,Flow.Linear.sequence,evaluate_eq,ModuleNamespace.verdict]
    cases ModuleNamespace.evaluate db s owner l with
    | none => rfl
    | some x =>
      cases x with
      | error => rfl
      | ok left =>
        dsimp only [Option.bind_eq_bind,Option.bind,Option.map]
        rw [Flow.Linear.sequence,evaluate_eq]
        cases ModuleNamespace.evaluate db s owner r with
        | none => rfl
        | some y =>
          cases y with
          | error => rfl
          | ok right =>
            dsimp only [Option.bind_eq_bind,Option.bind,Option.map]
            cases ModuleNamespace.compare left right <;> rfl
  | throws expected x =>
    rw [verdict,Flow.Linear.sequence,evaluate_eq,ModuleNamespace.verdict]
    rcases ModuleNamespace.evaluate db s owner x with _|(_|_) <;> rfl

end JsProof.Test262.ModuleNamespaceComposition
