import TestNegativeModuleLex

/-!
A complete, bounded module-item grammar for local names and exports.
All declarations participate before any resolution check. A missing name
cannot be inferred from an incomplete prefix of a module. Explicit re-exports
do not look for a local binding. Attribute uniqueness is per WithClause.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.ModuleErrors

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩
local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

structure Summary where
  index : Index := {}
  checks : Facts := []
  deriving Repr

def Summary.merge (x y : Summary) : Summary :=
  ⟨x.index.merge y.index, x.checks ++ y.checks⟩

def Summary.facts (s : Summary) : Facts := s.checks ++ [.names s.index]

structure ExternalName where
  units : SymbolName
  ident : Option Names.Spelled
  deriving Repr

private def extName : Tokens → Option (ExternalName × Tokens)
  | .word w _ :: xs => some (⟨spelling w.text, some w⟩, xs)
  | .quoted s _ :: xs => some (⟨s, none⟩, xs)
  | _ => none

private def bound (w : Names.Spelled) := Observation.identifier ⟨.binding, w⟩

private def declaration (variables exported : Bool) (w : Names.Spelled) : Summary :=
  let name := spelling w.text
  let exports := if exported then [name] else []
  let index := if variables then Index.mk [] [name] exports [] else Index.mk [name] [] exports []
  ⟨index, [bound w]⟩

private def publishedDefault : Summary := {index := {exported := [spelling "default"]}}

/-- Boundary evidence is only used after a complete production which needs
    a semicolon. A following literal on the same line cannot start a new
    statement. Function and class declarations use their own ending. -/
private def ending (s : Summary) : Tokens → Option (Summary × Tokens)
  | [] => some (s, [])
  | .mark ';' :: more => some (s, more)
  | [.word w line, .mark ';'] => do
    guard (w.raw "null")
    some ({s with checks := .endModuleItem line :: s.checks}, [])
  | .word w true :: more => do
    guard (w.raw "var" || w.raw "const" || w.raw "let" || w.raw "class" ||
      w.raw "function" || w.raw "import" || w.raw "export")
    some (s, .word w true :: more)
  | _ => none

/-- Only a complete primary expression may be followed by an ASI boundary.
    In particular, await, new and unary operators still require an operand. -/
private def primaryName (w : Names.Spelled) : Bool :=
  w.raw "null" || w.raw "true" || w.raw "false" || w.raw "this" ||
    (!Names.reserved w.text && !Names.strictWord w.text && !(w.text == "await"))

private def variableList (variables exported : Bool) :
    Nat → Tokens → Option (Summary × Tokens)
  | 0, _ => none
  | n + 1, .word w _ :: more => do
    let tail := match more with
      | .mark '=' :: .word value _ :: xs => if primaryName value then xs else more
      | .mark '=' :: .digit :: xs
      | .mark '=' :: .quoted _ _ :: xs | .mark '=' :: .mark '{' :: .mark '}' :: xs => xs
      | xs => xs
    let s := declaration variables exported w
    match tail with
    | .mark ',' :: next =>
      let (others, last) ← variableList variables exported n next
      return (s.merge others, last)
    | _ => ending s tail
  | _, _ => none

private def simpleParameters : Tokens → Option Tokens
  | .mark '(' :: .mark ')' :: rest
  | .mark '(' :: .word _ _ :: .mark ')' :: rest
  | .mark '(' :: .word _ _ :: .mark ',' :: .word _ _ :: .mark ')' :: rest => some rest
  | _ => none

private def hoistable (exported defaulted : Bool) (ts : Tokens) :
    Option (Summary × Tokens) := do
  let raw : Tokens := match ts with
    | .word mod _ :: .word f false :: more =>
      if mod.raw "async" && f.raw "function" then .word f false :: more else ts
    | _ => ts
  let .word kw _ :: more := raw | none
  let fn := kw.raw "function"
  guard (fn || kw.raw "class")
  let after := if fn then skipStar more else more
  let (part, rest) ← match after with
    | .word name _ :: tail => some (declaration false (exported && !defaulted) name, tail)
    | _ => if defaulted then some ({}, after) else none
  let body ← if fn then simpleParameters rest else some rest
  let .mark '{' :: .mark '}' :: tail := body | none
  let s := if defaulted then publishedDefault.merge part else part
  match tail with
  | .mark '(' :: .mark ')' :: .mark ';' :: rest =>
    if fn && defaulted then some ({s with checks := .defaultForm .immediateCall :: s.checks}, rest)
    else none
  | _ => some (s, tail)

private def ordinary (exported : Bool) (ts : Tokens) : Option (Summary × Tokens) := do
  let .word kw _ :: more := ts | none
  if kw.raw "var" || kw.raw "const" || kw.raw "let" then
    variableList (kw.raw "var") exported 8 more
  else hoistable exported false ts

private def attributes : Nat → Tokens → Option (NameList × Tokens)
  | _, .mark '}' :: tail => some ([], tail)
  | 0, _ => none
  | n + 1, ts => do
    let (name, .mark ':' :: .quoted _ _ :: more) ← extName ts | none
    match more with
    | .mark ',' :: xs =>
      let (keys, rest) ← attributes n xs
      return (name.units :: keys, rest)
    | .mark '}' :: xs => some ([name.units], xs)
    | _ => none

private def fromEnd (s : Summary) (ts : Tokens) : Option (Summary × Tokens) :=
  match ts with
  | .word w _ :: .mark '{' :: xs => do
    guard (w.raw "with")
    let (keys, more) ← attributes 8 xs
    ending {s with checks := .attributeKeys keys :: s.checks} more
  | _ => ending s ts

private def fromClause (s : Summary) : Tokens → Option (Summary × Tokens)
  | .word w _ :: .quoted _ _ :: tail => do
    guard (w.text == "from")
    fromEnd {s with checks := .keyword w "from" :: s.checks} tail
  | _ => none

structure Specifier where
  left : ExternalName
  right : ExternalName
  syntaxChecks : Facts
  deriving Repr

private def specifier (ts : Tokens) : Option (Specifier × Tokens) := do
  let (a, rest) ← extName ts
  match rest with
  | .word kw _ :: tail => do
    guard (kw.text == "as")
    let (b, last) ← extName tail
    return (⟨a, b, [.keyword kw "as", .exportName a.units, .exportName b.units]⟩, last)
  | _ => some (⟨a, a, [.exportName a.units]⟩, rest)

private def braceList : Nat → Tokens → Option (List Specifier × Tokens)
  | _, .mark '}' :: xs => some ([], xs)
  | 0, _ => none
  | n + 1, ts => do
    let (item, rest) ← specifier ts
    match rest with
    | .mark ',' :: xs =>
      let (more, tail) ← braceList n xs
      return (item :: more, tail)
    | .mark '}' :: tail => some ([item], tail)
    | _ => none

private def importList : List Specifier → Option Summary
  | [] => some {}
  | spec :: others => do
    let some localName := spec.right.ident | none
    let s := declaration false false localName
    let next ← importList others
    return (Summary.mk s.index (spec.syntaxChecks ++ s.checks)).merge next

private def namedExport (external : Bool) (specs : List Specifier) : Summary :=
  let exports := specs.map fun spec => spec.right.units
  let reads := if external then [] else specs.map fun spec => spec.left.units
  let checks := specs.flatMap fun spec =>
    if external then spec.syntaxChecks else .localExport spec.left.ident.isSome :: spec.syntaxChecks
  ⟨⟨[], [], exports, reads⟩, checks⟩

private def exportedList (ts : Tokens) : Option (Summary × Tokens) := do
  let (specs, tail) ← braceList 8 ts
  match tail with
  | .word w line :: .quoted _ _ :: _ => do
    guard (!line || !w.escaped)
    fromClause (namedExport true specs) tail
  | _ => ending (namedExport false specs) tail

private def imports : Tokens → Option (Summary × Tokens)
  | .quoted _ _ :: tail => fromEnd {} tail
  | .word w _ :: more => fromClause (declaration false false w) more
  | .mark '{' :: xs => do
    let (specs, tail) ← braceList 8 xs
    fromClause (← importList specs) tail
  | .mark '*' :: .word kw _ :: .word w _ :: tail => do
    guard (kw.text == "as")
    let s := declaration false false w
    fromClause {s with checks := .keyword kw "as" :: s.checks} tail
  | _ => none

private def exportedStar (punctuator : Bool) (ts : Tokens) : Option (Summary × Tokens) :=
  match ts with
  | .word kw _ :: rest => do
    if kw.text == "as" then
      let (name, tail) ← extName rest
      fromClause ⟨{exported := [name.units]},
        [.exportStar punctuator, .keyword kw "as", .exportName name.units]⟩ tail
    else fromClause ⟨{}, [.exportStar punctuator]⟩ ts
  | _ => none

private def defaultExport (ts : Tokens) : Option (Summary × Tokens) :=
  match ts with
  | .word kw _ :: tail =>
    if kw.raw "var" || kw.raw "const" || kw.raw "let" then do
      let (s, more) ← ordinary false ts
      let kind := if kw.raw "var" then DefaultForm.variable else .lexical
      return ({s with checks := .defaultForm kind :: s.checks}, more)
    else if kw.raw "class" || kw.raw "function" || kw.raw "async" then hoistable true true ts
    else if !primaryName kw then none
    else match tail with
      | .mark ',' :: .word _ _ :: more =>
        ending {publishedDefault with checks := [.defaultForm .commaList]} more
      | _ => ending publishedDefault tail
  | .digit :: tail | .quoted _ _ :: tail => ending publishedDefault tail
  | _ => none

private def exports (ts : Tokens) : Option (Summary × Tokens) :=
  match ts with
  | .mark '*' :: tail => exportedStar true tail
  | .quoted _ _ :: tail => exportedStar false tail
  | .mark '{' :: xs => exportedList xs
  | .word w _ :: xs =>
    if w.text == "default" then do
      let (s, tail) ← defaultExport xs
      return ({s with checks := .keyword w "default" :: s.checks}, tail)
    else ordinary true ts
  | _ => none

private def item (ts : Tokens) : Option (Summary × Tokens) :=
  match ts with
  | [.word w _, .mark '(', .mark ')', .mark ';'] => do
    guard (w.raw "$DONOTEVALUATE")
    some ({}, [])
  | .word w _ :: xs =>
    if w.raw "import" then imports xs
    else if w.raw "export" then exports xs
    else ordinary false ts
  | .mark ';' :: tail => some ({}, tail)
  | _ => none

/-- The empty-list case is the sole successful terminator. Fuel exhaustion
    with leftover syntax always gives no opinion. -/
def items : Nat → Tokens → Option Summary
  | _, [] => some {}
  | 0, _ :: _ => none
  | n + 1, t :: ts => do
    let (part, rest) ← item (t :: ts)
    let others ← items n rest
    return part.merge others

inductive Complete : Tokens → Summary → Prop where
  | done : Complete [] {}
  | more : item ts = some (part, tail) → Complete tail rest → Complete ts (part.merge rest)

theorem items_complete {budget ts summary} (h : items budget ts = some summary) :
    Complete ts summary := by
  induction budget generalizing ts summary with
  | zero =>
    cases ts with
    | nil => cases h; exact .done
    | cons => cases h
  | succ n ih =>
    cases ts with
    | nil => cases h; exact .done
    | cons t ts =>
      rw [items] at h
      cases first : item (t :: ts) with
      | none => rw [first] at h; cases h
      | some pair =>
        obtain ⟨s, rest⟩ := pair
        rw [first] at h
        change (do return s.merge (← items n rest)) = some summary at h
        cases more : items n rest with
        | none => rw [more] at h; cases h
        | some others =>
          rw [more] at h
          cases h
          exact .more first (ih more)

end JsProof.Test262.Negative.ModuleErrors
