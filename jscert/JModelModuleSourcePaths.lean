import JModelModuleGoalRead
import JModelModuleSourceThrows
import FlowDynamicSourcePhase

/-!
Only the forwarding path binds a static source import. Its evaluator
is available on immutable source values. If the source is absent both
paths stop with no change to the supplied host state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SourcePaths
open Test262 Test262.ModuleSourceIndirect
open Test262.Runtime (Tokens)
open DynamicSource (Host Response)
open ModuleSourceBinding (bindImport location)
open Flow (Runs System)
open Flow.Linear (machine effect fetch)
open Objects.Assign (bind_some_iff)
variable {W Q R σ : Type} {sys : System W Q R} {s : W} {root leaf : Modules.File}
  {m : Modules.Record} {api : Host σ} {dep : Import} {source : Option Objects.ObjectId}
  {h t : σ} {reply : Response} {p : ModuleSourceIndirect.Program} {strict : Bool}

def body (ts : Tokens) :=
  match Modules.violation ts with
  | none => Modules.parse ts
  | some _ => none

theorem leaf_iff : Runs sys (GoalRead.readAs Modules.tokenizeModule body leaf.source) s m s ↔
    Modules.javascript leaf.source = some (.valid m) := by
  rw [GoalRead.read_iff,and_iff_left rfl,Modules.javascript]
  cases Modules.tokenizeModule leaf.source with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some ts =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,body]
    cases Modules.violation ts with
    | some _ => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
    | none =>
      cases Modules.parse ts with
      | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
      | some _ => exact ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩

theorem script_iff :
    Runs sys (GoalRead.readAs (Runtime.tokenize strict) Read.script root.source) s p s ↔
      Read.Reads strict root.source p := by
  rw [GoalRead.script_iff]
  constructor
  · rintro ⟨ts,raw,scanned,read⟩
    exact ⟨⟨rfl,.source,.one .ordinary,.value⟩,ts,scanned,raw,read⟩
  · rintro ⟨_,ts,scanned,raw,read⟩
    exact ⟨ts,raw,scanned,read⟩

def through (api : Host σ) (dep : Import) (m : Modules.Record) (source : Option Objects.ObjectId) :
    Flow.Linear.Code σ Response :=
  fetch (bindImport (fun _ => source) dep.path (location dep.path) (.named dep.alias)) fun
    | .syntaxError => .done (.reject .noSource)
    | .immutable _ => .action (api.evaluate m) "evaluation failed"
    | .namespaceObject _ => .blocked "expected a named source import"

theorem through_iff : Runs machine (through api dep m source) h reply t ↔
    staticImport api h dep m source = some (reply,t) := by
  rw [Flow.Linear.runs_iff,through,Flow.Linear.lookup,staticImport]
  cases bindImport (fun _ => source) dep.path (location dep.path) (.named dep.alias) with
  | none => rfl
  | some c =>
    cases c with
    | immutable _ =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [Flow.Linear.action]
    | _ => rfl

theorem absent (api : Host σ) (s : σ) (dep : Import) (m : Modules.Record) :
    Runs machine (DynamicSourceComposition.resume api ⟨m,none⟩ .source) s (.reject .noSource) s ∧
    Runs machine (through api dep m none) s (.reject .noSource) s := by
  refine ⟨DynamicSourceComposition.missing_source _ _ _,?_⟩
  rw [through,ModuleSourceBinding.absent (host:=dep.path) (load:=fun _ => none) rfl]
  exact .done

end JsProof.JSCert.Registered.SourcePaths
