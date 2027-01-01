import FlowModuleLiveLoader
import FlowModuleLocals
import Test262DynamicArgumentLoad

/-!
A request runs in an isolated dependency environment. Linking,
instantiating bindings, executing the module, excluding thenables
and testing namespace properties are separate operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicArgumentComposition
open DynamicArgument
open ModuleLocals (query commit record query_eq commit_eq after_query)
open Flow.Linear (Code effect fetch insist machine expansion isolate)
open Flow (Runs)

variable {W : Type}

def dependency (caller : String) (f : Modules.File) : Code W Namespace :=
  .read fun _ => insist ((host caller f).valid f.name) <|
    fetch (ModuleLive.Parse.one f) fun src =>
      insist (decide (src.name = f.name) && src.code.all (passive f.name)) <|
        (isolate [] (ModuleLiveComposition.linkedProgram [src] f.name)).bind fun result =>
          insist (decide (ModuleLive.lookup (ModuleLive.database [src]) f.name "then" =
            some .absent)) (.done ⟨src,result.2⟩)

theorem dependency_eq (caller : String) (f : Modules.File) (s : W) :
    effect (dependency caller f) s = (load caller f).map (fun m => (m,s)) := by
  rw [dependency,effect,load]
  cases (host caller f).valid f.name with
  | false => rfl
  | true =>
    rcases ModuleLive.Parse.one f with _|src
    · rfl
    · dsimp only [fetch,insist,Bind.bind,Option.bind,guard,ite_true,pure,Pure.pure]
      cases decide (src.name = f.name) && src.code.all (passive f.name) with
      | false => rfl
      | true =>
        change effect ((isolate _ _).bind _) s = _
        rw [Flow.Linear.sequence,Flow.Linear.isolate_eq,ModuleLiveComposition.linked_eq]
        rcases ModuleLive.complete [src] f.name with _|slots
        · rfl
        · dsimp only [Option.map,Bind.bind,Option.bind]
          cases decide (ModuleLive.lookup (ModuleLive.database [src]) f.name "then" =
            some .absent) <;> rfl

theorem linked {caller : String} {f : Modules.File} {s t : W} {m : Namespace}
    (run : Runs machine (dependency caller f) s m t) :
    s = t ∧ ModuleLiveComposition.Evaluated [m.src] f.name m.slots ∧
      ModuleLive.lookup m.db f.name "then" = some .absent := by
  rw [Flow.Linear.runs_iff,dependency_eq] at run
  rcases eq : load caller f with _|ns
  · rw [eq] at run; cases run
  · rw [eq] at run
    cases run
    have ok := loaded eq
    exact ⟨rfl,ModuleLiveComposition.evaluated_iff.mpr ⟨ok.linked,ok.evaluated⟩,ok.noThen⟩

def read (ns : Namespace) (c : Claim) : Code ModuleLive.Env Unit :=
  (ModuleLiveComposition.member ns.db c.key (.space ns.src.name)).bind fun
    | .value (.scalar d) => insist (Harness.same d c.expected) (.done ())
    | _ => .blocked "expected a scalar export"

theorem read_eq (ns : Namespace) (c : Claim) :
    effect (read ns c) ns.slots =
      if c.agrees ns then some ((),ns.slots) else none := by
  rw [read,Flow.Linear.sequence,ModuleLiveComposition.member_eq,Claim.agrees,Namespace.read]
  rcases ModuleLive.member ns.db ns.slots c.key (.space ns.src.name) with _|reply
  · rfl
  · cases reply with
    | raised => rfl
    | value v =>
      cases v with
      | scalar d =>
        dsimp only [Option.map,Bind.bind,Option.bind]
        have eq (b : Bool) : effect (insist b (.done ())) ns.slots =
            if b then some ((),ns.slots) else none := by cases b <;> rfl
        exact eq _
      | _ => rfl

theorem observed {ns : Namespace} {c : Claim} {t : ModuleLive.Env}
    (run : Runs machine (read ns c) ns.slots () t) :
    t = ns.slots ∧ ns.read c.key = some (.value (.scalar c.expected)) := by
  rw [Flow.Linear.runs_iff,read_eq] at run
  cases eq : c.agrees ns <;> rw [eq] at run
  · cases run
  · cases run; exact ⟨rfl,Claim.observed eq⟩

end JsProof.Test262.DynamicArgumentComposition
