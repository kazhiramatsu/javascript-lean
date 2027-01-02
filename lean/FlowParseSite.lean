import FlowLink

/-!
Presentation only. Reread the original source, never an elaborator error
string or a qualified function body. A position is usable only if the
same file's lexer reports the error there or produced a token there for
a syntax error. Missing offsets are not byte zero. A lexer error may
point just past the final byte, as for an unterminated block comment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.ParseSite

structure Site where
  fileIndex : Nat
  code : String
  message : String
  offset : Nat
  deriving Repr

/-- A byte at the start of a UTF-8 character or the explicit EOF position. -/
def Boundary (source : String) (i : Nat) : Prop :=
  i = source.utf8ByteSize ∨ ∃ b, Module.entryAt (bytes source) i = some b ∧
    (b.toNat < 128 ∨ 192 ≤ b.toNat)

private def boundary (source : String) (i : Nat) : Bool :=
  if i = source.utf8ByteSize then true
  else match Module.entryAt (bytes source) i with
    | none => false
    | some b => decide (b.toNat < 128 ∨ 192 ≤ b.toNat)

private def anchor (source : String) (d : Diagnostic) (i : Nat) : Bool :=
  match Reader.lex source with
  | .error e => decide (e.code = d.code ∧ e.message = d.message ∧ e.offset = some i)
  | .ok tokens => decide (d.code = "flow-syntax") && tokens.any (fun t => decide (t.pos = i))

private def locate (source : String) (d : Diagnostic) : Option Site :=
  match d.offset with
  | none => none
  | some i =>
    if decide (i ≤ source.utf8ByteSize) && boundary source i && anchor source d i then
      some ⟨0,d.code,d.message,i⟩
    else none

def single (source : String) : Option Site :=
  match parse source with
  | .error d => locate source d
  | .ok _ => none

/-- Graph.readAll stops at the first rejected file. Preserve that order
even if this file has no usable position. Link-only errors have no site. -/
def graph : List Graph.File → Option Site
  | [] => none
  | f :: files =>
    match Graph.read f with
    | .error d => locate f.source d
    | .ok _ => (graph files).map (fun s => {s with fileIndex := s.fileIndex + 1})

-- The current reader emits fixed printable ASCII diagnostics. Do not
-- interpolate arbitrary text from a hand-built Site into the receipt.
private def plain (s : String) : Bool :=
  (bytes s).all fun c => decide (32 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ c ≠ '"' ∧ c ≠ '\\')

def render : Option Site → String
  | none => "site null"
  | some s =>
    if plain s.code && plain s.message then
      "site {\"fileIndex\":" ++ toString s.fileIndex ++ ",\"code\":\"" ++ s.code ++
        "\",\"message\":\"" ++ s.message ++ "\",\"offset\":" ++ toString s.offset ++ "}"
    else "site null"

/-- Both kinds of location are grounded in the same, unmodified input.
A token is where the parser stopped, not necessarily the start of the
unsupported construct. No location is inferred for a semantic error. -/
inductive Origin (source : String) (d : Diagnostic) (i : Nat) : Prop where
  | lexical {e : Diagnostic} : Reader.lex source = .error e → e.code = d.code →
      e.message = d.message → e.offset = some i → Origin source d i
  | syntax {ts : Reader.Tokens} {t : Reader.Token} : Reader.lex source = .ok ts →
      d.code = "flow-syntax" → t ∈ ts → t.pos = i → Origin source d i

structure Matches (source : String) (d : Diagnostic) (s : Site) : Prop where
  code : d.code = s.code
  message : d.message = s.message
  offset : d.offset = some s.offset
  bounds : s.offset ≤ source.utf8ByteSize
  aligned : Boundary source s.offset
  origin : Origin source d s.offset

variable {source : String} {d : Diagnostic} {s : Site} {i : Nat}
  {files : List Graph.File} {file : Graph.File}

private theorem aligned (h : boundary source i = true) : Boundary source i := by
  unfold boundary at h
  split at h
  · exact Or.inl (by assumption)
  · cases first : Module.entryAt (bytes source) i with
    | none => rw [first] at h; cases h
    | some b =>
      rw [first] at h
      exact Or.inr ⟨b,first,of_decide_eq_true h⟩

private theorem token {ts : Reader.Tokens}
    (h : ts.any (fun t => decide (t.pos = i)) = true) : ∃ t ∈ ts, t.pos = i := by
  induction ts with
  | nil => cases h
  | cons t ts ih =>
    rw [List.any_cons,Bool.or_eq_true] at h
    cases h with
    | inl yes => exact ⟨t,.head _,of_decide_eq_true yes⟩
    | inr later =>
      obtain ⟨u,mem,pos⟩ := ih later
      exact ⟨u,.tail _ mem,pos⟩

private theorem anchored (h : anchor source d i = true) : Origin source d i := by
  unfold anchor at h
  cases lexed : Reader.lex source with
  | error e =>
    rw [lexed] at h
    obtain ⟨code,message,offset⟩ := of_decide_eq_true h
    exact .lexical lexed code message offset
  | ok ts =>
    rw [lexed] at h
    obtain ⟨syntaxCode,member⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨t,mem,pos⟩ := token member
    exact .syntax lexed (of_decide_eq_true syntaxCode) mem pos

private theorem located (hit : locate source d = some s) :
    s.fileIndex = 0 ∧ Matches source d s := by
  unfold locate at hit
  cases offset : d.offset with
  | none => rw [offset] at hit; cases hit
  | some i =>
    rw [offset] at hit
    dsimp only at hit
    split at hit
    · rename_i valid
      cases hit
      obtain ⟨bounds,here⟩ := Bool.and_eq_true_iff.mp valid
      obtain ⟨size,first⟩ := Bool.and_eq_true_iff.mp bounds
      exact ⟨rfl,rfl,rfl,offset,of_decide_eq_true size,aligned first,anchored here⟩
    · cases hit

theorem single_error (hit : single source = some s) :
    s.fileIndex = 0 ∧ ∃ d, parse source = .error d ∧ Matches source d s := by
  unfold single at hit
  cases result : parse source with
  | ok _ => rw [result] at hit; cases hit
  | error d =>
    rw [result] at hit
    obtain ⟨index,matchesSite⟩ := located hit
    exact ⟨index,d,rfl,matchesSite⟩

theorem single_success {m : Module} (ok : parse source = .ok m) : single source = none := by
  rw [single,ok]

inductive First : List Graph.File → Nat → Graph.File → Diagnostic → Prop where
  | here {f fs d} : Graph.read f = .error d → First (f :: fs) 0 f d
  | next {f fs u i bad d} : Graph.read f = .ok u → First fs i bad d →
      First (f :: fs) (i+1) bad d

theorem First.position (h : First files i file d) :
    Module.entryAt files i = some file ∧ Graph.read file = .error d := by
  induction h with
  | here bad => exact ⟨rfl,bad⟩
  | next _ _ ih => exact ih

theorem First.link (h : First files i file d) : Graph.link files = .error d := by
  have stopped : Graph.readAll files = .error d := by
    induction h with
    | here bad => rw [Graph.readAll,bad]; rfl
    | next good _ ih => rw [Graph.readAll,good,ih]; rfl
  rw [Graph.link,stopped]
  rfl

private theorem first (hit : graph files = some s) :
    ∃ f d, First files s.fileIndex f d ∧ Matches f.source d s := by
  induction files generalizing s with
  | nil => cases hit
  | cons f fs ih =>
    rw [graph] at hit
    cases read : Graph.read f with
    | error err =>
      rw [read] at hit
      obtain ⟨index,matchesSite⟩ := located hit
      exact ⟨f,err,index.symm ▸ First.here read,matchesSite⟩
    | ok u =>
      rw [read] at hit
      cases earlier : graph fs with
      | none => rw [earlier] at hit; cases hit
      | some site =>
        rw [earlier] at hit
        cases hit
        obtain ⟨bad,err,atFile,info⟩ := ih earlier
        exact ⟨bad,err,.next read atFile,
          info.code,info.message,info.offset,info.bounds,info.aligned,info.origin⟩

theorem graph_error (hit : graph files = some s) :
    ∃ f d, Module.entryAt files s.fileIndex = some f ∧ Graph.read f = .error d ∧
      Graph.link files = .error d ∧ First files s.fileIndex f d ∧ Matches f.source d s := by
  obtain ⟨f,err,atFile,info⟩ := first hit
  exact ⟨f,err,atFile.position.1,atFile.position.2,atFile.link,atFile,info⟩

theorem graph_success {img : Graph.Image} (ok : Graph.link files = .ok img) :
    graph files = none := by
  cases result : graph files with
  | none => rfl
  | some site =>
    obtain ⟨_,_,_,_,bad,_⟩ := graph_error result
    rw [ok] at bad
    cases bad

theorem single_without_offset (bad : parse source = .error d) (missing : d.offset = none) :
    single source = none := by
  rw [single,bad]
  change locate source d = none
  rw [locate,missing]

theorem graph_without_offset (bad : Graph.link files = .error d) (missing : d.offset = none) :
    graph files = none := by
  cases result : graph files with
  | none => rfl
  | some site =>
    obtain ⟨_,err,_,_,same,_,info⟩ := graph_error result
    cases Except.error.inj (bad.symm.trans same)
    have position := info.offset
    rw [missing] at position
    cases position

/-- Missing imports and duplicate file names can fail assembly after
all files parsed. They cannot be attributed to a parser token. -/
theorem graph_parsed {us : List Graph.UnitSource} (ok : Graph.readAll files = .ok us) :
    graph files = none := by
  have parsed := Graph.read_exact.mp ok
  clear ok
  induction parsed with
  | nil => rfl
  | cons read _ ih =>
    rw [graph,read,ih]
    rfl

end JsProof.Flow.ParseSite
