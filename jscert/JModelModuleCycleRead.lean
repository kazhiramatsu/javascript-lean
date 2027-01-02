import JModelModuleGoalRead
import Test262DynamicCycle

/-!
Both entry paths are attested by the script. Read each static request
in order with the Module goal. Reads are relational scans of arbitrary
successful fuel, matching the original five-file source judgment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CycleRead
open Test262 Test262.DynamicCycle
open Flow (Runs System)
open Modules (File)
open Test262.Runtime (Tokens)
variable {W Q R : Type} {sys : System W Q R} {s : W} {strict : Bool}
  {caller : File} {fs : Files} {v : Vertex} {msg : Values.Text} {p : DynamicCycle.Program}

theorem reads_iff {vs : List Vertex} {ts u : Tokens} :
    Reads fs vs ts u ↔ imports fs vs ts = some u := by
  refine ⟨?_,edges⟩
  intro h
  induction h with
  | nil => rfl
  | cons read _ ih =>
    rw [imports]
    exact Objects.Assign.bind_some_iff.mpr ⟨_,read,ih⟩

def body (fs : Files) (v : Vertex) (ts : Tokens) :=
  imports fs (plan.get v).requests ts >>= rest (plan.get v).action

def FileRead (sys : System W Q R) (s : W) (fs : Files) (v : Vertex) (msg : Values.Text) :=
  Modules.fileFormat (fs.get v).name = some .javascript ∧
    ModuleRead.Read sys (body fs v) (fs.get v) s msg s

theorem file_iff : FileRead sys s fs v msg ↔ Source fs v msg := by
  rw [FileRead,ModuleRead.read_iff,and_iff_left rfl]
  constructor
  · rintro ⟨valid,ts,scan,ok⟩
    obtain ⟨tail,read,endOfFile⟩ := Objects.Assign.bind_some_iff.mp ok
    exact ⟨valid,ts,tail,scan,reads_iff.mpr read,endOfFile⟩
  · rintro ⟨valid,ts,tail,scan,read,endOfFile⟩
    exact ⟨valid,ts,scan,Objects.Assign.bind_some_iff.mpr ⟨_,reads_iff.mp read,endOfFile⟩⟩

def Ready (table : Modules.Table) (entry : String) :=
  ∃ root seen qs, Modules.fetch table entry = some root ∧
    Modules.Loads table [] [entry] (.ready seen) ∧ Modules.demands table seen = some qs ∧
    Modules.Checks table qs .ready

theorem ready_iff {table entry} : Ready table entry ↔ Modules.Links table entry .ready := by
  constructor
  · rintro ⟨_,_,_,root,loads,demands,checked⟩
    exact .validate root loads demands checked
  · intro h
    cases h with
    | validate root loads demands checked => exact ⟨_,_,_,root,loads,demands,checked⟩

def Graph (sys : System W Q R) (s : W) (caller : File) (fs : Files) (msg : Values.Text) :=
  Modules.distinct (caller.name :: vertices.map (nameAt fs)) = true ∧
  (∀ v, FileRead sys s fs v (if v = .b then msg else [])) ∧
  Ready (db fs) fs.entry.name ∧ Ready (db fs) fs.c.name

theorem graph_iff : Graph sys s caller fs msg ↔ Linked caller.name fs msg := by
  constructor
  · rintro ⟨names,read,start,later⟩
    exact ⟨names,fun v => file_iff.mp (read v),ready_iff.mp start,ready_iff.mp later⟩
  · intro g
    exact ⟨g.distinct,fun v => file_iff.mpr (g.modules v),ready_iff.mpr g.start,ready_iff.mpr g.later⟩

theorem parsed_iff : Runs sys (GoalRead.readAs (Runtime.tokenize strict) parse caller.source) s p s ↔
    Parsed strict caller.source p := by
  rw [GoalRead.read_iff,and_iff_left rfl]
  constructor
  · intro h
    apply both
    cases strict with
    | false => exact h
    | true => rw [Runtime.tokenize_strict] at h; exact h
  · exact fun h => h.reads

end JsProof.JSCert.Registered.CycleRead
