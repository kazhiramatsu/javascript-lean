import Test262LiveRead
import Test262LiveEval
import Test262LiveSchedule
import ObjectAssignPlan

/-!
From the input files to a successful, fully checked execution of all
reachable module bodies. No order, environment, or external proof result
is supplied by the Node.js runner.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleLive

def run (db : Modules.Table) (s : Env) (units : Graph) : Option Env :=
  units.foldlM (fun before src => execute db src before) s

inductive Steps (db : Modules.Table) (owner : String) : Env → Code → Env → Prop where
  | done : Steps db owner s [] s
  | next : step db owner s c = some mid → Steps db owner mid tail last →
      Steps db owner s (c :: tail) last

inductive Runs (db : Modules.Table) : Env → Graph → Env → Prop where
  | done : Runs db s [] s
  | next : Steps db src.name s src.code mid → Runs db mid rest last →
      Runs db s (src :: rest) last

theorem steps {db owner s last} {code : Code}
    (ok : code.foldlM (step db owner) s = some last) : Steps db owner s code last := by
  induction code generalizing s with
  | nil => cases ok; exact .done
  | cons c tail ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,head,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .next head (ih rest)

theorem runs {db s units last} (ok : run db s units = some last) :
    Runs db s units last := by
  unfold run at ok
  induction units generalizing s with
  | nil => cases ok; exact .done
  | cons src tail ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,head,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .next (steps head) (ih rest)

theorem Steps.result {db owner s code last} (h : Steps db owner s code last) :
    code.foldlM (step db owner) s = some last := by
  induction h with
  | done => rfl
  | next first _ ih =>
    rw [List.foldlM_cons,first]
    exact ih

theorem Runs.result {db s graph last} (h : Runs db s graph last) :
    run db s graph = some last := by
  unfold run
  induction h with
  | done => rfl
  | next first _ ih =>
    rw [List.foldlM_cons]
    exact Objects.Assign.bind_some_iff.mpr ⟨_,first.result,ih⟩

theorem Runs.unique {db s graph x y} (a : Runs db s graph x) (b : Runs db s graph y) :
    x = y := Option.some.inj (a.result.symm.trans b.result)

-- Distinct execution sites and full reachability are checked even if
-- an extra supplied file is well-formed and has an empty body.
def exactOrder (graph sorted : Graph) : Bool :=
  let names := sorted.map UnitSource.name
  Modules.distinct names && graph.all (fun u => names.contains u.name) &&
    graph.length == sorted.length

def plan (graph : Graph) (entry : String) : Option Graph :=
  match order graph entry with
  | none => none
  | some sorted => if exactOrder graph sorted then some sorted else none

def complete (graph : Graph) (entry : String) : Option Env := do
  let db := database graph
  let .ready ← Modules.link db entry | none
  let start ← instantiate db graph
  let sorted ← plan graph entry
  run db start sorted

def replay (files : List Modules.File) : Option Env := do
  let entry :: _ := files | none
  let graph ← Parse.graph files
  complete graph entry.name

def check (files : List Modules.File) : Bool := (replay files).isSome

def Pass (files : List Modules.File) : Prop :=
  ∃ entry rest graph start sorted last, files = entry :: rest ∧
    Parse.graph files = some graph ∧
    Modules.Links (database graph) entry.name .ready ∧
    instantiate (database graph) graph = some start ∧
    Orders graph [] [.visit entry.name] sorted ∧
    exactOrder graph sorted = true ∧
    Runs (database graph) start sorted last

theorem plan_ok {g entry sorted} (ok : plan g entry = some sorted) :
    Orders g [] [.visit entry] sorted ∧ exactOrder g sorted = true := by
  unfold plan at ok
  cases ahead : order g entry with
  | none => rw [ahead] at ok; cases ok
  | some value =>
    rw [ahead] at ok
    change (if exactOrder g value then some value else none) = _ at ok
    cases all : exactOrder g value with
    | false => rw [all] at ok; cases ok
    | true =>
      rw [ite_eq_left all] at ok
      cases ok
      exact ⟨schedule_sound ahead,all⟩

theorem sound {files} (ok : check files = true) : Pass files := by
  unfold check at ok
  cases files with
  | nil => cases ok
  | cons entry rest =>
    cases result : replay (entry :: rest) with
    | none => rw [result] at ok; cases ok
    | some last =>
      unfold replay at result
      obtain ⟨g,parsed,completed⟩ := Objects.Assign.bind_some_iff.mp result
      unfold complete at completed
      dsimp only at completed
      cases linked : Modules.link (database g) entry.name with
      | none => rw [linked] at completed; cases completed
      | some status =>
        rw [linked] at completed
        cases status with
        | invalid | missing | ambiguous => cases completed
        | ready =>
          change (instantiate (database g) g >>= _) = _ at completed
          obtain ⟨start,initialized,next⟩ := Objects.Assign.bind_some_iff.mp completed
          obtain ⟨sorted,built,ran⟩ := Objects.Assign.bind_some_iff.mp next
          exact ⟨entry,rest,g,start,sorted,last,rfl,parsed,Modules.link_sound linked,
            initialized,(plan_ok built).1,(plan_ok built).2,runs ran⟩

end JsProof.Test262.ModuleLive
