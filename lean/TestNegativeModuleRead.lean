import TestNegativeModuleItems

/-!
Module-only checks for context-sensitive syntax. ImportCall variants in the
source-phase and deferred-import drafts still require an argument. A using
binding in a for-of head follows the explicit-resource-management rules.
No resolution of external modules, loading, linking or execution occurs.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.ModuleErrors

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩
local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

private def keywordUse (actual : Names.Spelled) (expected : String) : Observation :=
  .keyword actual expected

private def startExpression : Tokens → Tokens
  | .digit :: .mark ',' :: rest => rest
  | ts => ts

private def ordinaryAwait (ts : Tokens) : Option Observation := do
  let .word fn _ :: rest := startExpression ts | none
  guard (fn.raw "function")
  match optionalName (skipStar rest) with
  | .mark '(' :: .mark ')' :: .mark '{' :: .word aw _ :: .mark ';' :: _ => do
    guard (aw.raw "await")
    some (.available .function (.awaitExpr false))
  | .mark '(' :: .mark ')' :: .mark '{' :: .word aw _ :: .digit :: .mark ';' :: _
  | .mark '(' :: .word _ _ :: .mark '=' :: .word aw _ :: .digit :: .mark ')' :: _ => do
    guard (aw.raw "await")
    some (.available .function (.awaitExpr true))
  | _ => none

private def asyncDefault : Tokens → Option Observation
  | .word exp _ :: .word dflt _ :: .word mod _ :: .word fn false :: _ => do
    guard (exp.raw "export" && dflt.raw "default" && mod.text == "async" && fn.raw "function")
    some (.keyword mod "async")
  | _ => none

/-- Computed keys use the surrounding Await parameter. The field initializer
    resets Await, including in a class returned by an async arrow. -/
private def arrowClass : Tokens → Option Observation
  | .word mod _ :: .mark '(' :: .mark ')' :: .arrow :: .word cls _ :: .mark '{' :: tail => do
    guard (mod.raw "async" && cls.raw "class")
    match tail with
    | .mark '[' :: .word aw _ :: .mark ']' :: _ => do
      guard (aw.raw "await")
      some (.available .asynchronous (.awaitExpr false))
    | .word _ _ :: .mark '=' :: .word aw _ :: rest => do
      guard (aw.raw "await")
      match rest with
      | .mark '}' :: _ | .mark ';' :: _ => some (.available .fieldInitializer (.awaitExpr false))
      | .digit :: _ => some (.available .fieldInitializer (.awaitExpr true))
      | _ => none
    | _ => none
  | _ => none

private def unwrapAsync : Tokens → Option Tokens
  | .word mod _ :: .word fn false :: rest => do
    guard (mod.raw "async" && fn.raw "function")
    let .mark '{' :: body ← group (optionalName (skipStar rest)) | none
    return body
  | _ => none

private def withoutParens : Tokens → Tokens
  | .mark '(' :: xs => xs
  | ts => ts

/-- ImportCall needs a module specifier, irrespective of whether the result
    is assigned. An ordinary call after a member access does not match. -/
private def emptyImport (ts : Tokens) : Option Observation :=
  match withoutParens ts with
  | .word imp _ :: .mark '(' :: .mark ')' :: _ => do
    guard (imp.raw "import")
    some (.importCall .normal 0)
  | .word imp _ :: .mark '.' :: .word phase _ :: .mark '(' :: .mark ')' :: _ => do
    guard (imp.raw "import")
    if phase.raw "defer" then some (.importCall .deferred 0)
    else if phase.raw "source" then some (.importCall .source 0)
    else none
  | _ => none

private def inFor (ts : Tokens) : Option Tokens := do
  let .word loop _ :: rest := (unwrapAsync ts).getD ts | none
  guard (loop.raw "for")
  let .mark '(' :: more := skipKeyword "await" rest | none
  return more

private def usingLoop (ts : Tokens) : Option Observation := do
  let .word aw _ :: .word useKw false :: .word binding false :: .word ofKw _ ::
    .mark '[' :: .mark ']' :: .mark ')' :: .mark '{' :: .word varKw _ ::
    .word declared _ :: .mark ';' :: _ ← inFor ts | none
  guard (aw.raw "await" && useKw.raw "using" && ofKw.raw "of" && varKw.raw "var")
  return .loopBinding binding.text declared.text

private def metaBase : Tokens → Option (Names.Spelled × Names.Spelled × Tokens)
  | .word imp _ :: .mark '.' :: .word property _ :: rest => do
    guard (imp.text == "import" && property.text == "meta")
    return (imp, property, rest)
  | _ => none

/-- Only the meta-property itself is observed. A further property selection
    such as import.meta.url is a writable member expression. -/
private def metaDirect (ts : Tokens) : Option Observation := do
  let (imp, name, tail) ← metaBase ts
  if imp.escaped then return keywordUse imp "import"
  if name.escaped then return keywordUse name "meta"
  match tail with
  | .mark '=' :: _ | .increment false :: _ => some (.target .importMeta)
  | _ => none

private def metaLoop (ts : Tokens) : Option Observation := do
  let (_, _, .word op _ :: _) ← metaBase (← inFor ts) | none
  guard (op.raw "in" || op.raw "of")
  return .target .importMeta

private def metaPattern : Tokens → Option Observation
  | .mark '[' :: xs => do
    let body := match xs with | .dots :: rest => rest | _ => xs
    let (_, _, .mark ']' :: .mark '=' :: _) ← metaBase body | none
    return .target .importMeta
  | .mark '(' :: .mark '{' :: .word _ _ :: .mark ':' :: xs
  | .mark '(' :: .mark '{' :: .dots :: xs => do
    let (_, _, .mark '}' :: .mark '=' :: _) ← metaBase xs | none
    return .target .importMeta
  | _ => none

private def className : Tokens → Option Observation
  | .word decl _ :: .word _ _ :: .mark '=' :: .word kw _ :: .word name _ ::
      .mark '{' :: _ => do
    guard (decl.raw "var" && kw.raw "class" && name.text == "await")
    return .identifier ⟨.binding, name⟩
  | _ => none

private def privateMember : Tokens → Option Observation
  | .word _ _ :: .mark '.' :: .mark '#' :: .word x _ :: _
  | .mark '(' :: .mark '(' :: .mark ')' :: .arrow :: .mark '{' :: .mark '}' ::
      .mark ')' :: .mark '(' :: .mark ')' :: .mark '.' :: .mark '#' :: .word x _ :: _
  | .mark '(' :: .mark '(' :: .mark ')' :: .arrow :: .word _ _ ::
      .mark ')' :: .mark '(' :: .mark ')' :: .mark '.' :: .mark '#' :: .word x _ :: _ =>
    some (.scope (.privateScope [⟨[], [x.text]⟩]))
  | .word decl _ :: .word _ _ :: .mark '=' :: .mark '{' :: .mark '}' :: .mark ';' ::
      .word _ _ :: .mark '.' :: .mark '#' :: .word x _ :: _ => do
    guard (decl.raw "var")
    return .scope (.privateScope [⟨[], [x.text]⟩])
  | _ => none

private def labels : Tokens → Option Observation
  | .word x _ :: .mark ':' :: .mark '{' :: .word y _ :: .mark ':' :: _ =>
    some (.scope (.distinct .labels x.text y.text))
  | .word test _ :: .mark '(' :: .word _ _ :: .mark ')' :: .mark '{' ::
      .word jump _ :: .word tgt false :: .mark ';' :: _ => do
    guard (test.raw "while" && (jump.raw "break" || jump.raw "continue"))
    return .scope (.jump tgt.text [])
  | .word w _ :: .mark ':' :: _ => some (.identifier ⟨.label, w⟩)
  | _ => none

private def topLevel : Tokens → Option Observation
  | [.htmlOpen] => some (.available .module .htmlOpen)
  | [.htmlClose] => some (.available .module .htmlClose)
  | [.mark '?'] | [.mark '?', .mark ';'] => some (.available .module .question)
  | [.digit, .increment false, .mark ';'] => some (.target .number)
  | [.word w _, .mark ';'] =>
    if w.raw "return" then some (.available .module .returning)
    else if w.raw "super" then some (.available .module .superKeyword)
    else if w.raw "await" then some (.available .module (.awaitExpr false))
    else if w.text == "yield" then some (.identifier ⟨.reference, w⟩)
    else none
  | [.word kw _, .mark '.', .word name _, .mark ';'] => do
    guard (kw.raw "new" && name.raw "target")
    some (.available .module .newTarget)
  | [.word kw _, .word name _, .mark ';'] => do
    guard (kw.raw "new" && name.text == "await")
    some (.identifier ⟨.reference, name⟩)
  | [.word name _, .digit, .mark ';'] => do
    guard (name.text == "await")
    some (.keyword name "await")
  | .mark '(' :: .word name _ :: .digit :: .mark ')' :: .mark '=' :: _ => do
    guard (name.raw "await")
    return .target (.grouped .awaited)
  | _ => none

def site (ts : Tokens) : Option Observation :=
  placement ts <|> ordinaryAwait ts <|> asyncDefault ts <|> arrowClass ts <|>
    emptyImport ts <|> usingLoop ts <|> metaDirect ts <|>
    metaPattern ts <|> metaLoop ts <|> privateMember ts <|> labels ts <|> topLevel ts <|> className ts

inductive Claim where
  | table (summary : Summary)
  | syntaxSite (fact : Observation)
  | classCore (claim : Classes.Claim)
  deriving Repr

def Claim.facts : Claim → Facts
  | .table summary => summary.facts
  | .syntaxSite fact => [fact]
  | .classCore claim => claim.facts.map Observation.classCondition

/-- Only a successful, complete item read can supply an index. Local
    observations have no access to a partial name table. -/
def focus (cs : List Char) (ts : Tokens) : Option Claim :=
  match items 20 ts with
  | some summary => some (.table summary)
  | none =>
    match site ts with
    | some observed => some (.syntaxSite observed)
    | none =>
      match Scopes.exterior cs with
      | some claim => some (.syntaxSite (.scope claim))
      | none => (Classes.recognize cs).map Claim.classCore

def recognize (cs : List Char) : Option Claim := do
  focus cs (← scan 160 cs)

theorem recognize_scanned {body claim} (h : recognize body = some claim) :
    ∃ ts, Scanned body ts ∧ focus body ts = some claim := by
  unfold recognize at h
  cases found : scan 160 body with
  | none => rw [found] at h; cases h
  | some ts =>
    rw [found] at h
    exact ⟨ts, scan_sound found, h⟩

theorem table_complete {body ts summary} (h : focus body ts = some (.table summary)) :
    Complete ts summary := by
  unfold focus at h
  cases first : items 20 ts with
  | some s =>
    rw [first] at h
    cases h
    exact items_complete first
  | none =>
    rw [first] at h
    cases seen : site ts with
    | some fact => rw [seen] at h; cases h
    | none =>
      rw [seen] at h
      cases fromScope : Scopes.exterior body with
      | some fact => rw [fromScope] at h; cases h
      | none =>
        rw [fromScope] at h
        cases fromClass : Classes.recognize body with
        | some fact => rw [fromClass] at h; cases h
        | none => rw [fromClass] at h; cases h

end JsProof.Test262.Negative.ModuleErrors
