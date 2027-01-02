import FlowRefutation

/-!
Presentation only. A counterexample identifies an exported *entry*, not
necessarily a faulty statement. Use the checked entry and issue after
refutation. No proof, source binding or counterexample depends on this
projection. Positions are zero-based UTF-8 byte offsets in the original file.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.IssueSite
open Reader Conditions

structure Site where
  fileIndex : Nat
  name : String
  declarationOffset : Nat
  nameOffset : Nat
  returned : Option (Nat × Nat)
  deriving Repr

/-- Consume the rest of a braced region after its opening token. Quoted
braces, comments and escaped text are already handled by Reader.lex. -/
private def region : Nat → Tokens → Tokens → Option (Tokens × Tokens)
  | _, _, [] => none
  | depth, rev, t :: rest =>
    match t.kind with
    | .lc => region (depth+1) (t :: rev) rest
    | .rc =>
      match depth with
      | 0 => some (rev.reverse,rest)
      | n+1 => region n (t :: rev) rest
    | _ => region depth (t :: rev) rest

/-- Graph.read has already validated the import grammar. Consume only its
leading named imports, leaving the declaration tokens at their file offsets. -/
private def prelude : Nat → Tokens → Option Tokens
  | 0, _ => none
  | n+1, ⟨.word "import",_,_⟩ :: ⟨.lc,_,_⟩ :: rest => do
    let (_,⟨.word "from",_,_⟩ :: ⟨.str _,_,_⟩ :: tail) ← region 0 [] rest | none
    match tail with
    | ⟨.semi,_,_⟩ :: more => prelude n more
    | ⟨_,_,true⟩ :: _ => prelude n tail
    | _ => none
  | _+1, ts => some ts

private structure Header where
  keyword : Nat
  identifier : Nat
  body : Tokens

/-- Check every preceding declaration, including private ones. A function
expression inside a body cannot consume a top-level declaration number. -/
private def header (budget : Nat) : Module → Nat → Tokens → Option Header
  | [], _, _ | _, 0, _ => none
  | d :: ds, i+1, ts => do
    let (exported, tail) := match ts with
      | ⟨.word "export",_,_⟩ :: tail => (true,tail)
      | _ => (false,ts)
    let ⟨.word "function",p,_⟩ :: ⟨.word x,q,_⟩ :: ⟨.lp,_,_⟩ :: more := tail | none
    guard (d.exported == exported && d.name == x)
    let .ok (xs,⟨.lc,_,_⟩ :: inside) := parameters budget more | none
    guard (d.params == xs)
    let (body,rest) ← region 0 [] inside
    if i = 0 then some ⟨p,q,body⟩ else header budget ds i rest

/-- The next token's position could include trailing trivia. Measure the last
token from its spelling, never the decoded value of a number or string. -/
private def endOfToken (source : String) (t : Token) : Option Nat := do
  match t.kind with
  | .word x => some (t.pos + x.utf8ByteSize)
  | .privateId x => some (t.pos + 1 + x.utf8ByteSize)
  | .rp | .rb | .rc => some (t.pos + 1)
  | .update _ => some (t.pos + 2)
  | .numeric _ =>
    let c :: cs := (bytes source).drop t.pos | none
    some (t.pos + (Numeric.take c cs).1.length)
  | .str _ =>
    let q :: tail := (bytes source).drop t.pos | none
    let (_,rest) ← Values.Text.quoted q tail
    some (t.pos + 1 + (tail.length - rest.length))
  | _ => none

/-- Only annotate the single explicit expression of a postcondition entry.
A line terminator, even inside a comment, ends a bare return. A postcondition
may also constrain throws or the heap, so this is only a syntactic span. -/
private def returnTokens (source : String) (body : Tokens) : Option (Nat × Nat) := do
  let ⟨.word "return",_,_⟩ :: first :: more := body | none
  guard (!first.line)
  let last ← match (first :: more).reverse with
    | ⟨.semi,_,_⟩ :: tail => tail.head?
    | rev => rev.head?
  let stop ← endOfToken source last
  some (first.pos,stop)

private def span (source : String) (fn : Decl) (why : Issue) (body : Tokens) :
    Option (Nat × Nat) :=
  match why,fn.body,returnTokens source body with
  | .postcondition,[.ret _],some (a,b) =>
    if a < b ∧ b ≤ source.utf8ByteSize then some (a,b) else none
  | _,_,_ => none

/-- The token spelling is also checked against the supplied file bytes. -/
abbrev Spells (source : String) (offset : Nat) (word : String) : Prop :=
  ((bytes source).drop offset).take word.utf8ByteSize = bytes word

private def locate (source : String) (fileIndex : Nat) (m : Module) (id : Nat)
    (fn : Decl) (why : Issue) : Option Site := do
  let .ok ts := lex source | none
  let budget := ts.length + 1
  let h ← header budget m id (← prelude budget ts)
  if Spells source h.keyword "function" ∧ Spells source h.identifier fn.name then
    some ⟨fileIndex,fn.name,h.keyword,h.identifier,span source fn why h.body⟩
  else none

def single (source : String) (entry : Nat) (why : Issue) : Option Site := do
  let .ok m := parse source | none
  let fn ← Module.functionAt m entry
  if fn.exported then locate source 0 m entry fn why else none

/-- Graph.program concatenates the functions of the units in input order
and prefixes the linked bodies with installed bindings. Select the original
body for source spans, keeping the slot 1-based within each file. -/
private def route (slot index : Nat) : Graph.Units → Option (Nat × Nat)
  | [] => none
  | u :: us =>
    if slot ≤ u.functions.length then some (index,slot)
    else route (slot - u.functions.length) (index+1) us

def graph (files : List Graph.File) (entry : Nat) (why : Issue) : Option Site := do
  let .ok img := Graph.link files | none
  let target ← Module.functionAt img.code entry
  let (i,slot) ← route entry 0 img.units
  let u ← Module.entryAt img.units i
  let file ← Module.entryAt files i
  let fn ← Module.functionAt u.functions slot
  if target.exported ∧ fn.exported ∧ u.name = file.name ∧
      target.name = Graph.qualified file.name fn.name then
    locate file.source i u.functions slot fn why
  else none

/-- The display protocol emits only unsigned decimal numbers and an ASCII
identifier. Validate the identifier here too, even for hand-built Sites. -/
def render : Option Site → String
  | none => "site null"
  | some s =>
    match bytes s.name with
    | c :: cs =>
      if idStart c && cs.all idPart then
        let extra := match s.returned with
          | none => ""
          | some (a,b) => ",\"returnOffset\":" ++ toString a ++ ",\"returnEndOffset\":" ++ toString b
        "site {\"fileIndex\":" ++ toString s.fileIndex ++ ",\"name\":\"" ++ s.name ++
          "\",\"declarationOffset\":" ++ toString s.declarationOffset ++
          ",\"nameOffset\":" ++ toString s.nameOffset ++ extra ++ "}"
      else "site null"
    | [] => "site null"

/-- An entry name and two physical file anchors. The range identifies a
single lexical return expression, not the dynamic cause of the violation. -/
structure Matches (source : String) (fileIndex : Nat) (fn : Decl) (why : Issue)
    (s : Site) : Prop where
  file : s.fileIndex = fileIndex
  name : s.name = fn.name
  keyword : Spells source s.declarationOffset "function"
  identifier : Spells source s.nameOffset fn.name
  returned : ∀ a b, s.returned = some (a,b) → why = .postcondition ∧
    (∃ e, fn.body = [.ret e]) ∧ a < b ∧ b ≤ source.utf8ByteSize

private theorem step {α : Type} {x : Option α} {f : α → Option Site} {s : Site}
    (hit : x.bind f = some s) : ∃ v, x = some v ∧ f v = some s := by
  cases x with
  | none => cases hit
  | some v => exact ⟨v,rfl,hit⟩

variable {source : String} {fileIndex entry : Nat} {m : Module} {fn : Decl}
  {why : Issue} {s : Site} {files : List Graph.File} {img : Graph.Image}

private theorem located (hit : locate source fileIndex m entry fn why = some s) :
    Matches source fileIndex fn why s := by
  unfold locate at hit
  cases hx : lex source with
  | error _ => rw [hx] at hit; cases hit
  | ok ts =>
    rw [hx] at hit
    obtain ⟨_,_,hit⟩ := step hit
    obtain ⟨h,_,hit⟩ := step hit
    split at hit
    · rename_i anchors
      cases hit
      refine ⟨rfl,rfl,anchors.1,anchors.2,?_⟩
      intro a b spanOk
      change span source fn why h.body = some (a,b) at spanOk
      unfold span at spanOk
      split at spanOk
      · split at spanOk
        · cases spanOk
          exact ⟨rfl,⟨_,by assumption⟩,by assumption⟩
        · cases spanOk
      · cases spanOk
    · cases hit

theorem single_entry (binding : parse source = .ok m) (hit : single source entry why = some s) :
    ∃ fn, Module.functionAt m entry = some fn ∧ fn.exported = true ∧ Matches source 0 fn why s := by
  unfold single at hit
  rw [binding] at hit
  obtain ⟨d,h,hit⟩ := step hit
  split at hit
  · exact ⟨d,h,by assumption,located hit⟩
  · cases hit

private theorem source_read {us : Graph.Units} {f : Graph.File} {u : Graph.UnitSource}
    (input : Graph.Parsed files us) (file : Module.entryAt files fileIndex = some f)
    (unit : Module.entryAt us fileIndex = some u) : Graph.read f = .ok u := by
  induction input generalizing fileIndex with
  | nil => cases file
  | cons read _ ih =>
    cases fileIndex with
    | zero =>
      cases file
      cases unit
      exact read
    | succ i => exact ih (fileIndex := i) file unit

theorem graph_entry (binding : Graph.link files = .ok img) (hit : graph files entry why = some s) :
    ∃ target file u slot fn, Module.functionAt img.code entry = some target ∧ target.exported = true ∧
      Module.entryAt files s.fileIndex = some file ∧ Graph.read file = .ok u ∧
      Module.functionAt u.functions slot = some fn ∧ target.name = Graph.qualified file.name fn.name ∧
      fn.exported = true ∧ Matches file.source s.fileIndex fn why s := by
  unfold graph at hit
  rw [binding] at hit
  obtain ⟨target,h,hit⟩ := step hit
  obtain ⟨⟨i,slot⟩,_,hit⟩ := step hit
  obtain ⟨u,input,hit⟩ := step hit
  obtain ⟨file,f,hit⟩ := step hit
  obtain ⟨fn,localFn,hit⟩ := step hit
  split at hit
  · rename_i guard
    obtain ⟨exported,visible,_,name⟩ := guard
    have exactSite := located hit
    rw [exactSite.file]
    exact ⟨target,file,u,slot,fn,h,exported,f,source_read (Graph.link_exact.mp binding).parsed f input,
      localFn,name,visible,exactSite⟩
  · cases hit

end JsProof.Flow.IssueSite
