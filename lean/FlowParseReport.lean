import FlowParseSite

/-!
Read a strict Flow module or link a closed list of modules. A successful
report counts all top-level functions, including private declarations.
It makes no claim about evaluation or a proof of the input program.
Only an unsuccessful read asks ParseSite to locate the first error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false

namespace JsProof.Flow.ParseReport

inductive Report where
  | parsed (files functions : Nat)
  | rejected (error : Diagnostic) (site : Option ParseSite.Site)

def Report.accepted : Report → Bool
  | .parsed .. => true
  | .rejected .. => false

def single (source : String) : Report :=
  match parse source with
  | .ok m => .parsed 1 m.length
  | .error d => .rejected d (ParseSite.single source)

def graph (files : List Graph.File) : Report :=
  match Graph.link files with
  | .ok img => .parsed files.length img.code.length
  | .error d => .rejected d (ParseSite.graph files)

variable {source : String} {files : List Graph.File} {n k : Nat}
  {d : Diagnostic} {site : Option ParseSite.Site} {s : ParseSite.Site}

theorem single_iff : single source = .parsed n k ↔
    ∃ m, parse source = .ok m ∧ n = 1 ∧ k = m.length := by
  unfold single
  cases parse source with
  | error _ => exact ⟨fun h => (by cases h), fun ⟨_,h,_⟩ => by cases h⟩
  | ok m =>
    constructor
    · intro h
      cases h
      exact ⟨m,rfl,rfl,rfl⟩
    · rintro ⟨_,h,rfl,rfl⟩
      cases h
      rfl

theorem graph_iff : graph files = .parsed n k ↔
    ∃ img, Graph.link files = .ok img ∧ n = files.length ∧ k = img.code.length := by
  unfold graph
  cases Graph.link files with
  | error _ => exact ⟨fun h => (by cases h), fun ⟨_,h,_⟩ => by cases h⟩
  | ok img =>
    constructor
    · intro h
      cases h
      exact ⟨img,rfl,rfl,rfl⟩
    · rintro ⟨_,h,rfl,rfl⟩
      cases h
      rfl

theorem accept_single_iff : (single source).accepted = true ↔
    ∃ m, parse source = .ok m := by
  unfold single
  cases parse source with
  | error _ => exact ⟨fun h => (by cases h), fun ⟨_,h⟩ => by cases h⟩
  | ok m => exact ⟨fun _ => ⟨m,rfl⟩,fun _ => rfl⟩

theorem accept_graph_iff : (graph files).accepted = true ↔
    ∃ img, Graph.link files = .ok img := by
  unfold graph
  cases Graph.link files with
  | error _ => exact ⟨fun h => (by cases h), fun ⟨_,h⟩ => by cases h⟩
  | ok img => exact ⟨fun _ => ⟨img,rfl⟩,fun _ => rfl⟩

theorem accept_linked_iff : (graph files).accepted = true ↔
    ∃ img, Graph.Linked files img := by
  rw [accept_graph_iff]
  exact ⟨fun ⟨img,h⟩ => ⟨img,Graph.link_exact.mp h⟩,
    fun ⟨img,h⟩ => ⟨img,Graph.link_exact.mpr h⟩⟩

theorem single_rejected : single source = .rejected d site ↔
    parse source = .error d ∧ ParseSite.single source = site := by
  unfold single
  cases parse source with
  | ok _ => exact ⟨fun h => (by cases h), fun ⟨h,_⟩ => by cases h⟩
  | error _ =>
    constructor
    · intro h
      cases h
      exact ⟨rfl,rfl⟩
    · rintro ⟨h,rfl⟩
      cases h
      rfl

theorem graph_rejected : graph files = .rejected d site ↔
    Graph.link files = .error d ∧ ParseSite.graph files = site := by
  unfold graph
  cases Graph.link files with
  | ok _ => exact ⟨fun h => (by cases h), fun ⟨h,_⟩ => by cases h⟩
  | error _ =>
    constructor
    · intro h
      cases h
      exact ⟨rfl,rfl⟩
    · rintro ⟨h,rfl⟩
      cases h
      rfl

theorem single_site (h : single source = .rejected d (some s)) :
    s.fileIndex = 0 ∧ ParseSite.Matches source d s := by
  obtain ⟨bad,found⟩ := single_rejected.mp h
  obtain ⟨index,_,same,info⟩ := ParseSite.single_error found
  cases Except.error.inj (bad.symm.trans same)
  exact ⟨index,info⟩

theorem graph_site (h : graph files = .rejected d (some s)) :
    ∃ f, Module.entryAt files s.fileIndex = some f ∧ Graph.read f = .error d ∧
      ParseSite.First files s.fileIndex f d ∧ ParseSite.Matches f.source d s := by
  obtain ⟨bad,found⟩ := graph_rejected.mp h
  obtain ⟨f,_,index,read,same,first,info⟩ := ParseSite.graph_error found
  cases Except.error.inj (bad.symm.trans same)
  exact ⟨f,index,read,first,info⟩

theorem single_without_offset (bad : parse source = .error d) (missing : d.offset = none) :
    single source = .rejected d none :=
  single_rejected.mpr ⟨bad,ParseSite.single_without_offset bad missing⟩

theorem graph_without_offset (bad : Graph.link files = .error d) (missing : d.offset = none) :
    graph files = .rejected d none :=
  graph_rejected.mpr ⟨bad,ParseSite.graph_without_offset bad missing⟩

theorem graph_link_error {us : Graph.Units} (read : Graph.readAll files = .ok us)
    (bad : Graph.link files = .error d) : graph files = .rejected d none :=
  graph_rejected.mpr ⟨bad,ParseSite.graph_parsed read⟩

-- Keep the wire format on a single ASCII line. UTF-16 code units allow
-- non-BMP characters to round-trip through JSON as surrogate pairs.
private def escapeUnit (acc : String) (u : Nat) : String :=
  acc ++ "\\u" ++ hexDigitRepr (u / 4096 % 16) ++ hexDigitRepr (u / 256 % 16) ++
    hexDigitRepr (u / 16 % 16) ++ hexDigitRepr (u % 16)

private def quoted (text : String) : String :=
  let step := fun (acc : String) (c : Char) =>
    if c = '"' then acc ++ "\\\""
    else if c = '\\' then acc ++ "\\\\"
    else if 32 ≤ c.toNat ∧ c.toNat ≤ 126 then acc.push c
    else (Values.Text.encode c.toNat).foldl escapeUnit acc
  (String.Internal.foldl step "\"" text).push '"'

private def location : Option ParseSite.Site → String
  | none => "null"
  | some s =>
    "{\"fileIndex\":" ++ toString s.fileIndex ++ ",\"code\":" ++ quoted s.code ++
      ",\"message\":" ++ quoted s.message ++ ",\"offset\":" ++ toString s.offset ++ "}"

/-- One JSON object. The caller supplies the terminating newline. -/
def render : Report → String
  | .parsed count functions =>
    "{\"status\":\"parsed\",\"files\":" ++ toString count ++
      ",\"functions\":" ++ toString functions ++ "}"
  | .rejected e pos =>
    "{\"status\":\"rejected\",\"code\":" ++ quoted e.code ++
      ",\"message\":" ++ quoted e.message ++ ",\"site\":" ++ location pos ++ "}"

end JsProof.Flow.ParseReport
