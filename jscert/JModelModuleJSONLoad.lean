import JModelModuleJSONRead
import FlowSeries

/-!
A JavaScript dependency only imports JSON and saves values to globals.
A data import threads its allocated heap and caches the value under the
actual filename. After loading the supplied list, reorder only script
execution to match the first occurrences in the root's request list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModuleJSONLoad
open Test262 Test262.ModuleJSON
open Flow (Plan Runs System)
open Modules (File)

variable {Q R : Type} {sys : System Loaded Q R} {f : File}
  {s t : Loaded} {mode : ModuleJSON.Mode} {fs : List File} {g : ModuleJSON.Graph}

def script (p : ModuleJSON.Program) (s : Loaded) : Option Loaded := do
  guard (p.thenCall.isNone && p.imports.all fun u => decide (u.fromModule.format = .json))
  guard (p.steps.all fun a => match a with | .save .. => true | _ => false)
  return {s with deps := s.deps ++ [p]}

def insert (f : File) (s : Loaded) : Option Loaded := do
  let (v,h) ← Data.parse s.heap f.source
  return {s with heap := h, cache := (f.name,v)::s.cache}

def change (update : Loaded → Option Loaded) : Plan Loaded Q R Unit :=
  .action (fun s => (update s).map (fun t => ((),t))) "invalid module dependency"

theorem change_iff {update} : Runs sys (change update) s () t ↔ update s = some t := by
  rw [change,Runs.action_iff]
  cases update s <;> simp

def accept (f : File) : Plan Loaded Q R Unit :=
  match Modules.fileFormat f.name with
  | none => .blocked "unknown module format"
  | some .json => change (insert f)
  | some .javascript => (ModuleJSONRead.source .plain f).bind fun p => change (script p)

theorem accept_iff : Runs sys (accept f) s () t ↔ s.add f = some t := by
  rw [accept,Loaded.add]
  cases fmt : Modules.fileFormat f.name with
  | none => constructor <;> intro h <;> cases h
  | some format =>
    cases format with
    | json => exact change_iff
    | javascript =>
      rw [Flow.Runs.bind_iff]
      change _ ↔ (Read.program .plain f >>= fun p => script p s) = some t
      constructor
      · rintro ⟨p,u,read,run⟩
        obtain ⟨parsed,rfl⟩ := ModuleJSONRead.source_iff.mp read
        exact Objects.Assign.bind_some_iff.mpr ⟨p,parsed,change_iff.mp run⟩
      · intro h
        obtain ⟨p,parsed,run⟩ := Objects.Assign.bind_some_iff.mp h
        exact ⟨p,s,ModuleJSONRead.source_iff.mpr ⟨parsed,rfl⟩,change_iff.mpr run⟩

theorem allocated {data : System GeneratorMeta.Store Q R}
    (format : Modules.fileFormat f.name = some .json) (h : Runs sys (accept f) s () t) :
    ∃ v, Runs data (ModuleJSONRead.data f.source) s.heap v t.heap ∧
      t.cache = (f.name,v)::s.cache ∧ cached f.name t.cache = some v := by
  obtain ⟨v,run,post⟩ := parsed_json format (accept_iff.mp h)
  exact ⟨v,Flow.Runs.action_iff.mpr run,post⟩

def dependencies (fs : List File) (p : ModuleJSON.Program) : Plan Loaded Q R Unit :=
  (Flow.Series.compile accept fs).bind fun _ => change (fun raw => raw.arrange p)

theorem dependencies_iff {p} : Runs sys (dependencies fs p) s () t ↔
    ∃ raw, Sources s fs raw ∧ raw.arrange p = some t := by
  rw [dependencies,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,raw,load,arrange⟩
    exact ⟨raw,sources_iff.mp ((Flow.Series.execute accept_iff).mp load),change_iff.mp arrange⟩
  · rintro ⟨raw,load,arrange⟩
    exact ⟨(),raw,(Flow.Series.execute accept_iff).mpr (sources_iff.mpr load),
      change_iff.mpr arrange⟩

def decodeFiles (sys : System Loaded Q R) (mode : ModuleJSON.Mode) (files : List File)
    (g : ModuleJSON.Graph) :=
  Modules.distinct (files.map File.name) = true ∧
  (∃ root fs, files = root :: fs ∧
    Runs sys (ModuleJSONRead.source mode root) {} g.root {} ∧
    Runs sys (dependencies fs g.root) {} () g.loaded) ∧
  g.root.thenCall.isSome = (mode == .asynchronous) ∧ g.closed = true

theorem files_iff : decodeFiles sys mode fs g ↔ Reads mode fs g := by
  constructor
  · rintro ⟨names,⟨f,files,rfl,h,rest⟩,callback,closed⟩
    obtain ⟨raw,loaded,arranged⟩ := dependencies_iff.mp rest
    exact ⟨names,⟨f,files,raw,rfl,(ModuleJSONRead.source_iff.mp h).1,loaded,arranged⟩,callback,closed⟩
  · intro h
    obtain ⟨f,files,raw,equal,head,loaded,arranged⟩ := h.allFiles
    exact ⟨h.uniqueNames,⟨f,files,equal,ModuleJSONRead.source_iff.mpr ⟨head,rfl⟩,
      dependencies_iff.mpr ⟨raw,loaded,arranged⟩⟩,h.callback,h.closed⟩

end JsProof.JSCert.Registered.ModuleJSONLoad
