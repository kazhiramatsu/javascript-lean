import Test262ModuleImportSpaceScope

/-!
Every successful read ties the caller's goal, every token and every
dependency to the graph consumed by the evaluator. The source owner is
distinct from all reachable imported modules.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleImportSpace
open Values

open Objects
open ModuleTree (allowed)
open ModuleNamespace

def Reads (goal : Goal) (files : List Modules.File) (r : Request) : Prop :=
  ∃ root deps ts, files = root :: deps ∧ Modules.fileFormat root.name = some .javascript ∧
    Scan.Scanned goal.annexB true (bytes root.source) ts ∧ Read.program ts = some r.program ∧
    Read.isolated r.program = true ∧ Modules.distinct (root.name :: deps.map Modules.File.name) = true ∧
    ModuleNamespace.Parse.graph deps = some r.deps ∧ r.deps.all Read.passive = true ∧
    r.owner = root.name ∧ r.goal = goal

theorem parsed {goal files r} (ok : Read.graph goal files = some r) : Reads goal files r := by
  cases files with
  | nil => cases ok
  | cons root deps =>
    rw [Read.graph] at ok
    obtain ⟨_,format,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨ts,scanned,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨p,body,ok⟩ := Assign.bind_some_iff.mp ok
    unfold Read.resolve at ok
    obtain ⟨_,scope,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,apart,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨children,graph,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,only,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact ⟨root,deps,ts,rfl,of_decide_eq_true (allowed format),Scan.sound scanned,body,
      allowed scope,allowed apart,graph,allowed only,rfl,rfl⟩

theorem no_then {r : Request} (ok : r.noThen = true) :
    has r.db r.program.specifier (.name "then") = some false :=
  eq_of_beq ok

theorem strict_module : strict .module = true := rfl

theorem script_mode (b : Bool) : strict (.script b) = b := rfl

end JsProof.Test262.ModuleImportSpace
