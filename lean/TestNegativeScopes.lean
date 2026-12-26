import TestNegativeScopeRead

/-!
Local class-related source projections for Script. The parser always starts
at the first statement. A locally impossible construct is recognized only
once its last relevant token and the surrounding goal have been fixed.
No claims depend on the unparsed remainder of the script.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Scopes

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩
local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

private def methodHead (ts : Raw) : Option (Bool × Raw) := do
  let a := (keyword "static" ts).getD ts
  let b := (keyword "async" a).getD a
  let (gen, c) := match punct "*" b with
    | some rest => (true, rest)
    | _ => (false, b)
  let (_, d) ← ident ((punct "#" c).getD c)
  return (gen, ← bodyStart d)

private def auxiliary (ts : Raw) : Option Raw := do
  let (_, tail) ← ident ts
  punct ";" (← number (← punct "+=" tail))

/-- The ordinary function can occur directly as a nested declaration, at
    the start of a grouped expression or as an object spread operand. -/
private def innerFunction (ts : Raw) : Option Raw := do
  let xs := (auxiliary ts).getD ts
  let spread := (do punct "..." (← punct "{" (← keyword "return" xs)))
  let wrapped := spread.getD xs
  keyword "function" ((punct "(" wrapped).getD wrapped)

private def nested (ts : Raw) : Option Claim := do
  let after ← innerFunction ts
  let (name, tail) := match ident after with
    | some (w, more) => (some w, more)
    | none => (none, after)
  let code ← bodyStart tail
  if let some w := name then
    if (Names.violation true ⟨.binding, w⟩).isSome then
      return .identifier ⟨.binding, w⟩
  if let some v := keyword "var" code then
    let (x, more) ← ident v
    let _ ← punct ";" more
    return .identifier ⟨.binding, x⟩
  let (lhs, rhs) ← ident code
  let _ ← punct ";" (← number (← punct "=" rhs))
  return .identifier ⟨.write, lhs⟩

private def yieldPhrase (ts : Raw) : Option Claim := do
  let more ← keyword "yield" ts
  if let some tail := punct "*" more then
    let _ ← number tail
    return .yieldUse (.delegated (lineBreak more))
  if let some tail := punct "?" more then
    let _ ← punct ":" (← keyword "yield" tail)
    return .yieldUse .conditionalTest
  let tail ← punct "+" (← number more)
  let _ ← number (← keyword "yield" tail)
  return .yieldUse .additiveRight

private def method (cs : Raw) : Option Claim := do
  let (gen, body) ← methodHead (← firstElement cs)
  nested body <|> (if gen then yieldPhrase body else none)

private def quoted (cs : Raw) : Option Raw := do
  let q :: xs := Header.trim cs | none
  guard (q == '\'' || q == '"')
  let (.quoted _, rest) ← Classes.readToken q xs | none
  return rest

private def initialPrivate (cs : Raw) : Option Raw := do
  let (_, eq) ← privateName cs
  let xs ← punct "=" eq
  let tail ← number xs <|> (do
    let body ← bodyStart (← keyword "function" xs)
    let last ← punct ";" (← quoted (← keyword "return" body))
    punct "}" last)
  punct ";" tail

private def destructuring (xs : Raw) : Option Claim := do
  let (_, body) ← methodHead xs
  let after ← keyword "const" body <|> keyword "let" body <|> keyword "var" body
  let (name, tail) ← privateName (← punct "{" after)
  let _ ← punct ":" tail
  return .property .bindingKey (.privateName name)

private def superUse (xs : Raw) : Option Claim := do
  let (_, body) ← methodHead xs
  let base ← keyword "super" ((keyword "return" body).getD body)
  let (name, _) ← privateName (← punct "." base)
  return .property .superAccess (.privateName name)

private def innerSuper (xs : Raw) : Option Claim := do
  let (_, field) ← ident xs
  let heritage ← keyword "class" (← punct "=" field)
  let (_, tail) ← ident (← keyword "extends" heritage)
  superUse (← punct "{" tail)

private def keySite (cs : Raw) : Option Claim := do
  let body ← firstElement cs
  let xs := (initialPrivate body).getD body
  destructuring xs <|> innerSuper xs <|> superUse xs

private def arrowEquality (xs : Raw) : Option Claim := do
  let block ← punct "=>" (← emptyParams xs)
  let _ ← punct "==" (← emptyBody block)
  return .arrowEquality false

private def nextMethod (initialized : Bool) (after : Raw) : Option Claim := do
  let (cont, params) ← if let some start := punct "[" after then do
      let rest ← punct "]" (← number start)
      some (initialized, rest)
    else do
      let star := punct "*" after
      let (_, rest) ← ident (star.getD after)
      some (initialized && star.isSome, rest)
  let brace ← emptyParams params
  guard (!lineBreak brace)
  let _ ← punct "{" brace
  return .field (.implicit (lineBreak after) cont)

private def field (cs : Raw) : Option Claim := do
  let start ← firstElement cs
  let (name, after) ← ident start
  if name.raw "async" then
    let more ← keyword "function" after
    let (_, tail) ← ident more
    let _ ← punct "(" tail
    return .field (.implicit (lineBreak more) false)
  guard (!(name.raw "get" || name.raw "set" || name.raw "static"))
  if let some init := punct "=" after then
    if let some eq := arrowEquality init then return eq
    let tail ← number init <|> quoted init
    nextMethod true tail
  else nextMethod false after

def recognize (cs : Raw) : Option Claim :=
  duplicateClasses cs <|> exterior cs <|> heritage cs <|> staticBlock cs <|>
    method cs <|> keySite cs <|> field cs

def inspect (strict : Bool) (text : String) : Option Claim :=
  Header.inspect recognize strict text

def check (strict : Bool) (text : String) : Option Reason := do
  let claim ← inspect strict text
  if permitted strict claim then none else some (reason claim)

def rejects (strict : Bool) (text : String) : Bool := (check strict text).isSome

abbrev Isolated := Header.Isolated recognize

def SyntaxError (strict : Bool) (text : String) : Prop :=
  ∃ claim, Isolated strict text claim ∧ ¬ Permitted strict claim

theorem inspect_iff {strict text claim} :
    inspect strict text = some claim ↔ Isolated strict text claim := Header.inspect_iff

theorem explains {strict text why} (h : check strict text = some why) :
    ∃ claim, Isolated strict text claim ∧ permitted strict claim = false ∧ reason claim = why := by
  unfold check at h
  cases seen : inspect strict text with
  | none => rw [seen] at h; cases h
  | some claim =>
    rw [seen] at h
    change (if permitted strict claim then none else some (reason claim)) = some why at h
    cases ok : permitted strict claim with
    | true => rw [ok] at h; cases h
    | false =>
      rw [ok] at h
      cases h
      exact ⟨claim, inspect_iff.mp seen, ok, rfl⟩

theorem sound {strict text reason} (h : check strict text = some reason) :
    SyntaxError strict text := by
  obtain ⟨claim, iso, bad, _⟩ := explains h
  refine ⟨claim, iso, ?_⟩
  intro allowed
  rw [allowed.checked] at bad
  cases bad

theorem rejects_sound {strict text} (h : rejects strict text = true) :
    SyntaxError strict text := by
  unfold rejects at h
  cases found : check strict text with
  | none => rw [found] at h; cases h
  | some _ => exact sound found

theorem SyntaxError.excludes {strict text} (bad : SyntaxError strict text)
    (Script : Bool → String → Prop)
    (necessary : ∀ s t c, Script s t → Isolated s t c → Permitted s c) :
    ¬ Script strict text := by
  obtain ⟨claim, iso, bad⟩ := bad
  intro script
  exact bad (necessary strict text claim script iso)

theorem control {strict text claim} (seen : inspect strict text = some claim)
    (ok : Permitted strict claim) : ¬ SyntaxError strict text := by
  have recognized := inspect_iff.mp seen
  rintro ⟨_, isolated, invalid⟩
  cases recognized.unique isolated
  exact invalid ok

theorem SyntaxError.strict {text} (raw : SyntaxError false text) : SyntaxError true text := by
  obtain ⟨claim, iso, bad⟩ := raw
  exact ⟨claim, iso.strict, fun h => bad h.sloppy⟩

theorem both {text reason} (h : check false text = some reason) :
    SyntaxError false text ∧ SyntaxError true text := by
  have raw := sound h
  exact ⟨raw, raw.strict⟩

theorem rejects_both {text} (h : rejects false text = true) :
    SyntaxError false text ∧ SyntaxError true text := by
  have raw := rejects_sound h
  exact ⟨raw, raw.strict⟩


end JsProof.Test262.Negative.Scopes
