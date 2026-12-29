import Test262ModuleRead

/-! A module may fail to load because a dependency is syntactically
invalid. An unknown grammar is never treated as a failed parse. Each
invalid result identifies a violated necessary condition. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Modules
open JsProof.Test262.Runtime

inductive Site where
  | update (simpleTarget : Bool)
  | unlabeledBreak (hasTarget : Bool)
  | unary (hasOperand : Bool)
  | objectKey (quoted : Bool)
  | adjacentIdentifiers (lineTerminator : Bool)
  deriving Repr, DecidableEq

def Site.valid : Site → Bool
  | .update simple | .unlabeledBreak simple | .unary simple | .objectKey simple
  | .adjacentIdentifiers simple => simple

inductive Permitted : Site → Prop where
  | update : Permitted (.update true)
  | unlabeledBreak : Permitted (.unlabeledBreak true)
  | unary : Permitted (.unary true)
  | objectKey : Permitted (.objectKey true)
  | separated : Permitted (.adjacentIdentifiers true)

theorem Site.excluded {site : Site} (h : site.valid = false) : ¬ Permitted site := by
  intro ok
  cases ok <;> cases h

inductive Source where
  | valid (m : Record)
  | invalid (site : Site)
  deriving Repr, DecidableEq

-- A leading upper-case identifier is not a keyword or a declaration
-- introducer. Exclude the two binary operators spelled as words.
def juxtaposed (x y : String) : Bool :=
  match bytes x with
  | c :: _ => 'A' ≤ c && c ≤ 'Z' && fresh y && y != "in" && y != "instanceof"
  | [] => false

def violation : Tokens → Option Site
  | [⟨.number _, _⟩, ⟨.increment, false⟩, ⟨.semi, _⟩] => some (.update false)
  | [⟨.word "break", _⟩, ⟨.semi, _⟩] => some (.unlabeledBreak false)
  | ⟨.word x,_⟩ :: ⟨.word y,false⟩ :: tail =>
    if juxtaposed x y then some (.adjacentIdentifiers false)
    else match tail with
      | [⟨.bang,_⟩] => if fresh x && fresh y then some (.unary false) else none
      | _ => none
  | _ => none

def tokenizeModule (text : String) : Option Tokens :=
  let data := bytes text
  Lex.scan false (data.length + 1) true data

theorem tokenized {text ts} (h : tokenizeModule text = some ts) :
    Lex.Scanned false true (bytes text) ts := Lex.scan_sound h

def javascript (text : String) : Option Source := do
  let ts ← tokenizeModule text
  match violation ts with
  | some s => return .invalid s
  | none => return .valid (← parse ts)

namespace JSON

-- Only JSON whitespace can be skipped here. Closed objects containing
-- one simple member are sufficient for the admitted valid JSON modules.
private def trim (cs : List Char) := cs.dropWhile whitespace

private def key : List Char → Option (List Char)
  | [] => none
  | '"' :: rest => some rest
  | c :: cs => if idPart c then key cs else none

private def value (cs : List Char) : Bool :=
  match trim cs with
  | c :: rest =>
    if !digit c then false
    else
      let after := if c == '0' then rest else rest.dropWhile digit
      match trim after with
      | '}' :: more => (trim more).isEmpty
      | _ => false
  | _ => false

def synthetic : Record :=
  { exports := [⟨"default", .own "*default*"⟩], locals := ["*default*"] }

def read (text : String) : Option Source := do
  let '{' :: start := trim (bytes text) | none
  match trim start with
  | '"' :: cs =>
    let ':' :: rest := trim (← key cs) | none
    guard (value rest)
    return .valid synthetic
  | c :: _ =>
    guard (idStart c)
    return .invalid (.objectKey false)
  | _ => none

end JSON

def classify (f : File) : Option Source := do
  match ← fileFormat f.name with
  | .javascript => javascript f.source
  | .json => JSON.read f.source

def admitted : Source → Bool
  | .valid _ => true
  | .invalid s => !s.valid

abbrev Table := List (String × Source)

def assemble : List File → Option Table
  | [] => some []
  | f :: fs =>
    match classify f with
    | none => none
    | some parsed =>
      if admitted parsed then
        match assemble fs with
        | none => none
        | some rest => some ((f.name, parsed) :: rest)
      else none

def table (files : List File) : Option Table :=
  if distinct (files.map File.name) then assemble files else none

def findSource (name : String) : Table → Option Source
  | [] => none
  | (k, m) :: rest => if k = name then some m else findSource name rest

def fetch (db : Table) (name : String) : Option Record := do
  let .valid m ← findSource name db | none
  return m

-- A table lookup must come from an actual supplied, parsed source.
theorem assembled_source {files db name value} (h : assemble files = some db)
    (hit : findSource name db = some value) :
    ∃ f ∈ files, f.name = name ∧ classify f = some value ∧ admitted value = true := by
  induction files generalizing db with
  | nil => cases h; cases hit
  | cons f fs ih =>
    cases seen : classify f with
    | none => simp [assemble, seen] at h
    | some src =>
      by_cases valid : admitted src = true
      · cases rest : assemble fs with
        | none => simp [assemble, seen, rest] at h
        | some tail =>
          simp [assemble, seen, valid, rest] at h
          subst db
          rw [findSource] at hit
          split at hit
          · rename_i eq
            cases hit
            exact ⟨f, .head _, eq, seen, valid⟩
          · obtain ⟨other, mem, args⟩ := ih rest hit
            exact ⟨other, .tail _ mem, args⟩
      · simp [assemble, seen, valid] at h

theorem table_source {files db name value} (h : table files = some db)
    (hit : findSource name db = some value) :
    ∃ f ∈ files, f.name = name ∧ classify f = some value ∧ admitted value = true := by
  by_cases distinct : Modules.distinct (files.map File.name) = true
  · simp [table, distinct] at h
    exact assembled_source h hit
  · simp [table, distinct] at h

theorem invalid_dependency {files db name site} (h : table files = some db)
    (hit : findSource name db = some (.invalid site)) :
    (∃ f ∈ files, f.name = name ∧ classify f = some (.invalid site)) ∧ ¬ Permitted site := by
  obtain ⟨f, mem, eq, cls, valid⟩ := table_source h hit
  exact ⟨⟨f, mem, eq, cls⟩, Site.excluded (by simpa [admitted] using valid)⟩

end JsProof.Test262.Modules
