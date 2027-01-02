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


/- A scope check can reject a file without attributing the problem to a
token. Preserve ownership independently of the token theorems. The sole
additional marker is the end of an unterminated block, derived from the
same reader error as Reader.statements on the empty token suffix. -/
structure Owner where
  index : Nat
  eof : Option Nat
  deriving Repr

def OpenBlock (d : Diagnostic) : Prop :=
  d.code = "flow-syntax" ∧ d.message = "unterminated block" ∧ d.offset = none

def marker (source : String) (d : Diagnostic) : Option Nat :=
  if d.code = "flow-syntax" ∧ d.message = "unterminated block" ∧ d.offset = none
  then some source.utf8ByteSize else none

theorem marker_exact {i : Nat} : marker source d = some i ↔
    OpenBlock d ∧ i = source.utf8ByteSize ∧ ParseSite.Boundary source i := by
  unfold marker OpenBlock
  split
  · rename_i cond
    constructor
    · intro h
      cases h
      exact ⟨cond,rfl,.inl rfl⟩
    · rintro ⟨_,rfl,_⟩
      rfl
  · rename_i no
    exact ⟨fun h => (by cases h), fun h => (no h.1).elim⟩

theorem block_eof (bad : OpenBlock d) : marker source d = some source.utf8ByteSize :=
  marker_exact.mpr ⟨bad,rfl,.inl rfl⟩

private def firstOwner : List Graph.File → Option Owner
  | [] => none
  | f :: fs =>
    match Graph.read f with
    | .error err => some ⟨0,marker f.source err⟩
    | .ok _ => (firstOwner fs).map (fun h => { h with index := h.index + 1 })

variable {o : Owner}

private theorem first_exists (hit : firstOwner files = some o) :
    ∃ f err, ParseSite.First files o.index f err ∧ o.eof = marker f.source err := by
  induction files generalizing o with
  | nil => cases hit
  | cons f fs ih =>
    rw [firstOwner] at hit
    cases read : Graph.read f with
    | error err =>
      rw [read] at hit
      cases hit
      exact ⟨f,err,.here read,rfl⟩
    | ok u =>
      rw [read] at hit
      cases prev : firstOwner fs with
      | none => rw [prev] at hit; cases hit
      | some p =>
        rw [prev] at hit
        cases hit
        obtain ⟨bad,err,step,atEnd⟩ := ih prev
        exact ⟨bad,err,.next read step,atEnd⟩

private theorem owner_first {i : Nat} {f : Graph.File}
    (h : ParseSite.First files i f d) :
    firstOwner files = some ⟨i,marker f.source d⟩ := by
  induction h with
  | here bad => rw [firstOwner,bad]
  | next good _ ih => rw [firstOwner,good,ih]; rfl

def singleOwner (source : String) : Report → Option Owner
  | .rejected err none => some ⟨0,marker source err⟩
  | _ => none

def graphOwner (files : List Graph.File) : Report → Option Owner
  | .rejected _ none => firstOwner files
  | _ => none

theorem single_owner (hit : singleOwner source (single source) = some o) :
    ∃ err, parse source = .error err ∧ ParseSite.single source = none ∧
      o.index = 0 ∧ o.eof = marker source err := by
  cases result : single source with
  | parsed _ _ => rw [result] at hit; cases hit
  | rejected err pos =>
    rw [result] at hit
    cases pos with
    | some _ => cases hit
    | none =>
      cases hit
      obtain ⟨failed,empty⟩ := single_rejected.mp result
      exact ⟨err,failed,empty,rfl,rfl⟩

theorem graph_owner (hit : graphOwner files (graph files) = some o) :
    ∃ f err, Graph.link files = .error err ∧ ParseSite.graph files = none ∧
      Module.entryAt files o.index = some f ∧ Graph.read f = .error err ∧
      ParseSite.First files o.index f err ∧ o.eof = marker f.source err := by
  cases result : graph files with
  | parsed _ _ => rw [result] at hit; cases hit
  | rejected err pos =>
    rw [result] at hit
    cases pos with
    | some _ => cases hit
    | none =>
      obtain ⟨f,e,first,atEnd⟩ := first_exists hit
      exact ⟨f,e,first.link,(graph_rejected.mp result).2,first.position.1,
        first.position.2,first,atEnd⟩

theorem single_owner_complete (bad : parse source = .error d) (missing : d.offset = none) :
    singleOwner source (single source) = some ⟨0,marker source d⟩ := by
  rw [single_without_offset bad missing]
  rfl

theorem graph_owner_complete {i : Nat} {f : Graph.File}
    (bad : ParseSite.First files i f d) (missing : d.offset = none) :
    graphOwner files (graph files) = some ⟨i,marker f.source d⟩ := by
  rw [graph_without_offset bad.link missing]
  exact owner_first bad

theorem no_link_owner {us : Graph.Units} (ok : Graph.readAll files = .ok us) :
    graphOwner files (graph files) = none := by
  cases h : graphOwner files (graph files) with
  | none => rfl
  | some owner =>
    obtain ⟨_,_,_,_,_,_,first,_⟩ := graph_owner h
    have failed : ∀ {fs i f d}, ParseSite.First fs i f d → Graph.readAll fs = .error d := by
      intro fs i f d a
      induction a with
      | here bad => rw [Graph.readAll,bad]; rfl
      | next good _ ih => rw [Graph.readAll,good,ih]; rfl
    rw [failed first] at ok
    cases ok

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

private def fallback : Option Owner → String
  | none => "null"
  | some o =>
    "{\"fileIndex\":" ++ toString o.index ++ ",\"eof\":" ++
      (o.eof.map toString).getD "null" ++ "}"

/-- One JSON object. The caller supplies the terminating newline. -/
def render (owner : Option Owner) : Report → String
  | .parsed count functions =>
    "{\"status\":\"parsed\",\"files\":" ++ toString count ++
      ",\"functions\":" ++ toString functions ++ "}"
  | .rejected e pos =>
    "{\"status\":\"rejected\",\"code\":" ++ quoted e.code ++
      ",\"message\":" ++ quoted e.message ++ ",\"site\":" ++ location pos ++
      ",\"owner\":" ++ fallback owner ++ "}"

def emitSingle (source : String) : String :=
  let r := single source
  render (singleOwner source r) r

def emitGraph (files : List Graph.File) : String :=
  let r := graph files
  render (graphOwner files r) r

end JsProof.Flow.ParseReport
